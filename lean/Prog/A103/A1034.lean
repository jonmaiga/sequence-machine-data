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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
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
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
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
# A103400: Semiprimes in A103380.

The programs for A103400, there is no canonical definition to state claims against.
-/

/-! ## A103400.P7743637210515901217

`A102363(eq[1, A308427(A102363(n))])`
-/

namespace A103400.P7743637210515901217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308427 (A102363 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A103400.P7743637210515901217

/-!
# A103402: Palindromes p such that pi(p) is a palindromic prime.

The programs for A103402, there is no canonical definition to state claims against.
-/

/-! ## A103402.P2906391174785398477

`∩[A048989(n+1), A103357(n+1)]`
-/

namespace A103402.P2906391174785398477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103357 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103402.P2906391174785398477

/-! ## A103402.P8864228129488306355

`A118248(A072878(n+1))+A053868(n+1)`
-/

namespace A103402.P8864228129488306355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118248 (A072878 (n + 1)).toNat + A053868 (n + 1)

end

end A103402.P8864228129488306355

/-!
# A103403: Palindromic primes q derived from palindromes p such that pi(p) = q.

The programs for A103403, there is no canonical definition to state claims against.
-/

/-! ## A103403.P10711482869053888542

`p?[A103358(n+1)]`
-/

namespace A103403.P10711482869053888542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103403.P10711482869053888542

/-! ## A103403.P1484020170972030490

`filter[A103358(n+2), A010051(#)]`
-/

namespace A103403.P1484020170972030490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103358 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A103403.P1484020170972030490

/-! ## A103403.P12855257180088983980

`filter[A103358(n+3), A380467(#)]`
-/

namespace A103403.P12855257180088983980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103358 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A103403.P12855257180088983980

/-! ## A103403.P1100178125646211739

`A000720(A103402(n+1))`
-/

namespace A103403.P1100178125646211739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A103402 (n + 1)).toNat

end

end A103403.P1100178125646211739

/-! ## A103403.P6926348056302151187

`p?[A000720(A103357(n+1))]`
-/

namespace A103403.P6926348056302151187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A103357 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103403.P6926348056302151187

/-!
# A103404: The 10^n-th palindromic prime.

The programs for A103404, there is no canonical definition to state claims against.
-/

/-! ## A103404.P17034803877544722588

`A002385(10^n)`
-/

namespace A103404.P17034803877544722588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (10 ^ n)

end

end A103404.P17034803877544722588

/-!
# A103405: The 2^n-th palindromic prime.

The programs for A103405, there is no canonical definition to state claims against.
-/

/-! ## A103405.P2122657451275741143

`A002385(2^n)`
-/

namespace A103405.P2122657451275741143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (2 ^ n)

end

end A103405.P2122657451275741143

/-! ## A103405.P6312208008422817741

`record[A002385(A001316(n))]`
-/

namespace A103405.P6312208008422817741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103405.P6312208008422817741

/-! ## A103405.P5046722651028622302

`record[A002385(A029930(n))]`
-/

namespace A103405.P5046722651028622302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (A029930 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103405.P5046722651028622302

/-! ## A103405.P8127265092251779610

`record[A002385(A048483(n))]`
-/

namespace A103405.P8127265092251779610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (A048483 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103405.P8127265092251779610

/-! ## A103405.P15534135590574313215

`record[A002385(A055248(n))]`
-/

namespace A103405.P15534135590574313215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (A055248 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103405.P15534135590574313215

/-!
# A103406: Triangle read by rows: n-th row = unsigned coefficients of the characteristic polynomials of an n X n matrix with 2's on the diagonal and 1's elsewhere.

The programs for A103406, the canonical program `A103406.P3088349541120257464` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103406 has offset 0).

The definition of A103406 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103406.P3088349541120257464

`(col(n)+1)*A007318(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103406

/-- `(col(n)+1)*A007318(C(row(n)+1, 2)+col(n))` -/
def P3088349541120257464.Spec : Prop :=
  ∀ n, P3088349541120257464.a n = A103406 n

theorem P3088349541120257464.correct : P3088349541120257464.Spec := by
  intro n
  simp only [A103406]

end A103406

/-! ## A103406.P7570772669546509264

`(1+col(n))*C(row(n), col(n))`
-/

namespace A103406.P7570772669546509264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triCol n) * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A103406.P7570772669546509264

namespace A103406

/-- `(1+col(n))*C(row(n), col(n))` -/
def P7570772669546509264.Spec : Prop :=
  ∀ n, (P7570772669546509264.a n : ℤ) = A103406 n

end A103406

/-! ## A103406.P12651692173077090832

`2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A103406.P12651692173077090832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - 2 * SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A103406.P12651692173077090832

namespace A103406

/-- `2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P12651692173077090832.Spec : Prop :=
  ∀ n, P12651692173077090832.a n = A103406 n

end A103406

/-! ## A103406.P3114812409850590719

`A127954(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A103406.P3114812409850590719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A127954 (n + 1) + SequenceMachineLib.triUp a n

end

end A103406.P3114812409850590719

namespace A103406

/-- `A127954(n+1)+T(n-1,k)` -/
def P3114812409850590719.Spec : Prop :=
  ∀ n, P3114812409850590719.a n = A103406 n

end A103406

/-! ## A103406.P4105207508861629988

`(1+col(n))*A007318(n)`
-/

namespace A103406.P4105207508861629988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triCol n : ℤ) * A007318 n

end

end A103406.P4105207508861629988

namespace A103406

/-- `(1+col(n))*A007318(n)` -/
def P4105207508861629988.Spec : Prop :=
  ∀ n, P4105207508861629988.a n = A103406 n

end A103406

/-! ## A103406.P11456321485660826866

`A097805(n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A103406.P11456321485660826866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097805 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A103406.P11456321485660826866

namespace A103406

/-- `A097805(n)+T(n-1,k)+T(n-1,k-1)` -/
def P11456321485660826866.Spec : Prop :=
  ∀ n, P11456321485660826866.a n = A103406 n

end A103406

/-! ## A103406.P3816317808419722375

`A128710(n)-A007318(n)`
-/

namespace A103406.P3816317808419722375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128710 n - A007318 n

end

end A103406.P3816317808419722375

namespace A103406

/-- `A128710(n)-A007318(n)` -/
def P3816317808419722375.Spec : Prop :=
  ∀ n, P3816317808419722375.a n = A103406 n

end A103406

/-! ## A103406.P3146608683515220642

`gcd(A073423(n), A135852(n))`
-/

namespace A103406.P3146608683515220642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073423 n) (A135852 n)

end

end A103406.P3146608683515220642

namespace A103406

/-- `gcd(A073423(n), A135852(n))` -/
def P3146608683515220642.Spec : Prop :=
  ∀ n, (P3146608683515220642.a n : ℤ) = A103406 n

end A103406

/-! ## A103406.P398282463731104660

`A127952(n)+A097805(n+1)`
-/

namespace A103406.P398282463731104660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127952 n + A097805 (n + 1)

end

end A103406.P398282463731104660

namespace A103406

/-- `A127952(n)+A097805(n+1)` -/
def P398282463731104660.Spec : Prop :=
  ∀ n, P398282463731104660.a n = A103406 n

end A103406

/-! ## A103406.P8650287318051284507

`A216973(n)+A128065(n+1)`
-/

namespace A103406.P8650287318051284507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216973 n + A128065 (n + 1)

end

end A103406.P8650287318051284507

namespace A103406

/-- `A216973(n)+A128065(n+1)` -/
def P8650287318051284507.Spec : Prop :=
  ∀ n, P8650287318051284507.a n = A103406 n

end A103406

/-! ## A103406.P3336790348480100729

`A003506(n+1)-A216973(n)`
-/

namespace A103406.P3336790348480100729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003506 (n + 1) - A216973 n

end

end A103406.P3336790348480100729

namespace A103406

/-- `A003506(n+1)-A216973(n)` -/
def P3336790348480100729.Spec : Prop :=
  ∀ n, P3336790348480100729.a n = A103406 n

end A103406

/-! ## A103406.P6599304241706345565

`A002260(n+1)*A007318(n)`
-/

namespace A103406.P6599304241706345565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A007318 n

end

end A103406.P6599304241706345565

namespace A103406

/-- `A002260(n+1)*A007318(n)` -/
def P6599304241706345565.Spec : Prop :=
  ∀ n, P6599304241706345565.a n = A103406 n

end A103406

/-! ## A103406.P86665783204831853

`(A002262(n)+1)*A007318(n)`
-/

namespace A103406.P86665783204831853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A007318 n

end

end A103406.P86665783204831853

namespace A103406

/-- `(A002262(n)+1)*A007318(n)` -/
def P86665783204831853.Spec : Prop :=
  ∀ n, P86665783204831853.a n = A103406 n

end A103406

/-! ## A103406.P9457467203106532707

`A130595(n)*A140756(n+1)`
-/

namespace A103406.P9457467203106532707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n * A140756 (n + 1)

end

end A103406.P9457467203106532707

namespace A103406

/-- `A130595(n)*A140756(n+1)` -/
def P9457467203106532707.Spec : Prop :=
  ∀ n, P9457467203106532707.a n = A103406 n

end A103406

/-! ## A103406.P14596543155667940401

`A125092(n)/A002260(n+1)`
-/

namespace A103406.P14596543155667940401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125092 n : ℚ) / (A002260 (n + 1) : ℚ)

end

end A103406.P14596543155667940401

namespace A103406

/-- `A125092(n)/A002260(n+1)` -/
def P14596543155667940401.Spec : Prop :=
  ∀ n, P14596543155667940401.a n = (A103406 n : ℚ)

end A103406

/-! ## A103406.P8575777604153102716

`A141611(n)/A004736(n+1)`
-/

namespace A103406.P8575777604153102716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141611 n : ℚ) / (A004736 (n + 1) : ℚ)

end

end A103406.P8575777604153102716

namespace A103406

/-- `A141611(n)/A004736(n+1)` -/
def P8575777604153102716.Spec : Prop :=
  ∀ n, P8575777604153102716.a n = (A103406 n : ℚ)

end A103406

/-! ## A103406.P5728068908374423795

`abs(A002260(n+1)*A108086(n))`
-/

namespace A103406.P5728068908374423795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A002260 (n + 1) * A108086 n|

end

end A103406.P5728068908374423795

namespace A103406

/-- `abs(A002260(n+1)*A108086(n))` -/
def P5728068908374423795.Spec : Prop :=
  ∀ n, P5728068908374423795.a n = A103406 n

end A103406

/-! ## A103406.P6179535476674929724

`abs((A002262(n)+1)*A108086(n))`
-/

namespace A103406.P6179535476674929724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A002262 n + 1) * A108086 n|

end

end A103406.P6179535476674929724

namespace A103406

/-- `abs((A002262(n)+1)*A108086(n))` -/
def P6179535476674929724.Spec : Prop :=
  ∀ n, P6179535476674929724.a n = A103406 n

end A103406

/-! ## A103406.P18166847371713953712

`abs(A002260(n+1)*A130595(n))`
-/

namespace A103406.P18166847371713953712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A002260 (n + 1) * A130595 n|

end

end A103406.P18166847371713953712

namespace A103406

/-- `abs(A002260(n+1)*A130595(n))` -/
def P18166847371713953712.Spec : Prop :=
  ∀ n, P18166847371713953712.a n = A103406 n

end A103406

/-! ## A103406.P18273443155783092743

`abs((A002262(n)+1)*A130595(n))`
-/

namespace A103406.P18273443155783092743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A002262 n + 1) * A130595 n|

end

end A103406.P18273443155783092743

namespace A103406

/-- `abs((A002262(n)+1)*A130595(n))` -/
def P18273443155783092743.Spec : Prop :=
  ∀ n, P18273443155783092743.a n = A103406 n

end A103406

/-!
# A103407: Triangle of absolute values of the coefficients (in descending powers) of the characteristic polynomials of n X n matrices with 3's on the main diagonal and 1's elsewhere.

The programs for A103407, there is no canonical definition to state claims against.
-/

/-! ## A103407.P5746752492265140307

`(col(n)/2+1)*A013609(n)`
-/

namespace A103407.P5746752492265140307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triCol n : ℚ) / 2 + 1) * (A013609 n : ℚ)

end

end A103407.P5746752492265140307

/-! ## A103407.P671887994764296353

`A001792(col(n))*A007318(n)`
-/

namespace A103407.P671887994764296353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (SequenceMachineLib.triCol n) * A007318 n

end

end A103407.P671887994764296353

/-! ## A103407.P347057297773236467

`A059268(n)/2*A128710(n)`
-/

namespace A103407.P347057297773236467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059268 n : ℚ) / 2 * (A128710 n : ℚ)

end

end A103407.P347057297773236467

/-! ## A103407.P5532366727361748790

`(A002262(n)+2)*A013609(n)/2`
-/

namespace A103407.P5532366727361748790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n + 2 : ℚ) * ((A013609 n : ℚ) / 2)

end

end A103407.P5532366727361748790

/-! ## A103407.P8034884361944454765

`A001792(A002262(n))*A007318(n)`
-/

namespace A103407.P8034884361944454765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (A002262 n).toNat * A007318 n

end

end A103407.P8034884361944454765

/-! ## A103407.P9324068409150571373

`A007318(n)*A006520(A059268(n))`
-/

namespace A103407.P9324068409150571373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A006520 (A059268 n).toNat

end

end A103407.P9324068409150571373

/-! ## A103407.P3091469862821106805

`A304529(A059268(n)*A128710(n))`
-/

namespace A103407.P3091469862821106805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (A059268 n * A128710 n).toNat

end

end A103407.P3091469862821106805

/-! ## A103407.P3238015449060414386

`abs(A001792(A002262(n))*A130595(n))`
-/

namespace A103407.P3238015449060414386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001792 (A002262 n).toNat * A130595 n|

end

end A103407.P3238015449060414386

/-! ## A103407.P891460756426641695

`sqrt(A008459(n))*A001792(A002262(n))`
-/

namespace A103407.P891460756426641695
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A001792 (A002262 n).toNat : ℝ)

end

end A103407.P891460756426641695

/-! ## A103407.P9956462113239103568

`sqrt(A008459(n))*A006520(A059268(n))`
-/

namespace A103407.P9956462113239103568
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A006520 (A059268 n).toNat : ℝ)

end

end A103407.P9956462113239103568

/-!
# A103410: Number of products of distinct elements in generation n, starting with two elements.

The programs for A103410, there is no canonical definition to state claims against.
-/

/-! ## A103410.P7554469950122557430

`Δ[2+C(a(n-1), 2)]` with `a(0)=0`
-/

namespace A103410.P7554469950122557430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 + Nat.choose (f1 (n - 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103410.P7554469950122557430

/-! ## A103410.P1706221679660499572

`Δ[A108225(n)]`
-/

namespace A103410.P1706221679660499572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103410.P1706221679660499572

/-! ## A103410.P8193971121727386522

`floor(A002658(n)+acot(n))`
-/

namespace A103410.P8193971121727386522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002658 n : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A103410.P8193971121727386522

/-! ## A103410.P8222637572579563426

`A002658(abs(1-n)+1)`
-/

namespace A103410.P8222637572579563426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002658 (|1 - (n : ℤ)| + 1).toNat

end

end A103410.P8222637572579563426

/-! ## A103410.P8542245457485431784

`A002658(n)+A000007(n)`
-/

namespace A103410.P8542245457485431784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002658 n + A000007 n

end

end A103410.P8542245457485431784

/-!
# A103411: Consider smallest m such that m^2 = x_1^2 + ... + x_n^2 with 0 < x_1 < ... < x_n. Sequence gives greatest value of x_n.

The programs for A103411, there is no canonical definition to state claims against.
-/

/-! ## A103411.P2517052456976878510

`A103412(n+1)+A008618(A005135(n))`
-/

namespace A103411.P2517052456976878510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103412 (n + 1) + A008618 (A005135 n).toNat

end

end A103411.P2517052456976878510

/-! ## A103411.P2722038646498056990

`or(val(A063804(n+3), 5), A103412(n+1))`
-/

namespace A103411.P2722038646498056990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.valuation (A063804 (n + 3)).toNat 5 : ℤ) (A103412 (n + 1))

end

end A103411.P2722038646498056990

/-! ## A103411.P5277760911460755058

`or(A018937(n+1)%A063804(n+3), A103412(n+1))`
-/

namespace A103411.P5277760911460755058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A018937 (n + 1)) (A063804 (n + 3))) (A103412 (n + 1))

end

end A103411.P5277760911460755058

/-! ## A103411.P5883935304758393181

`or(A103412(n+1)%A063804(n+3), A103413(n+1))`
-/

namespace A103411.P5883935304758393181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A103412 (n + 1)) (A063804 (n + 3))) (A103413 (n + 1))

end

end A103411.P5883935304758393181

/-! ## A103411.P7725064953501419587

`A103412(n+1)+A064911(A067199(n+1))`
-/

namespace A103411.P7725064953501419587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103412 (n + 1) + A064911 (A067199 (n + 1)).toNat

end

end A103411.P7725064953501419587

/-!
# A103412: Consider smallest m such that m^2 = x_1^2 + ... + x_n^2 with 0 < x_1 < ... < x_n. Sequence gives value of x_n for lexicographically least {x_1,...,x_n}.

The programs for A103412, there is no canonical definition to state claims against.
-/

/-! ## A103412.P11053422348338610299

`A103411(n+1)-A008618(A005135(n))`
-/

namespace A103412.P11053422348338610299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103411 (n + 1) - A008618 (A005135 n).toNat

end

end A103412.P11053422348338610299

/-! ## A103412.P11193349044836896175

`A103411(n+1)-A064911(A067199(n+1))`
-/

namespace A103412.P11193349044836896175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103411 (n + 1) - A064911 (A067199 (n + 1)).toNat

end

end A103412.P11193349044836896175

/-! ## A103412.P17438833012548781038

`A103411(n+1)-val(A103414(5*n+3), 5)`
-/

namespace A103412.P17438833012548781038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103411 (n + 1) - (SequenceMachineLib.valuation (A103414 (5 * n + 3)).toNat 5 : ℤ)

end

end A103412.P17438833012548781038

/-! ## A103412.P903588898625239802

`A103411(n+1)-A014094(A229312(3*n+1))`
-/

namespace A103412.P903588898625239802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103411 (n + 1) - A014094 (A229312 (3 * n + 1)).toNat

end

end A103412.P903588898625239802

/-! ## A103412.P16213345297999483725

`A103411(n+1)-A003982(A075853(n))`
-/

namespace A103412.P16213345297999483725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103411 (n + 1) - A003982 (A075853 n).toNat

end

end A103412.P16213345297999483725

/-!
# A103413: Consider smallest m such that m^2 = x_1^2 + ... + x_n^2 with 0 < x_1 < ... < x_n. Sequence gives value of x_n for lexicographically greatest {x_1,...,x_n}.

The programs for A103413, there is no canonical definition to state claims against.
-/

/-! ## A103413.P14736107564206811721

`A113047(A338904(2*(n+2)))+A018937(n+1)`
-/

namespace A103413.P14736107564206811721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113047 (A338904 (2 * (n + 2))).toNat + A018937 (n + 1)

end

end A103413.P14736107564206811721

/-! ## A103413.P4675572511709556194

`A026729(A005135(n))+A018937(n+1)`
-/

namespace A103413.P4675572511709556194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 (A005135 n).toNat + A018937 (n + 1)

end

end A103413.P4675572511709556194

/-! ## A103413.P11279942740329536661

`or(A010057(A268346(n)), A018937(n+1))`
-/

namespace A103413.P11279942740329536661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010057 (A268346 n).toNat) (A018937 (n + 1))

end

end A103413.P11279942740329536661

/-! ## A103413.P136472814380751900

`or(A028242(n)%A005135(n), A018937(n+1))`
-/

namespace A103413.P136472814380751900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A028242 n) (A005135 n)) (A018937 (n + 1))

end

end A103413.P136472814380751900

/-! ## A103413.P6136831698369323162

`or(A057979(n)%A005135(n), A018937(n+1))`
-/

namespace A103413.P6136831698369323162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A057979 n) (A005135 n)) (A018937 (n + 1))

end

end A103413.P6136831698369323162

/-!
# A103414: Consider smallest m such that m^2 = x_1^2 + ... + x_n^2 with 0 < x_1 < ... < x_n. Sequence gives number of solutions {x_1,...,x_n}.

The programs for A103414, there is no canonical definition to state claims against.
-/

/-! ## A103414.P6150726406373428963

`runs[A089861(2*n)^A129501(xor(1, n)+1)]`
-/

namespace A103414.P6150726406373428963
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089861 (2 * n) : ℚ) ^ (A129501 (Nat.xor 1 n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A103414.P6150726406373428963

/-! ## A103414.P2545535212572960107

`A078316(A228351(n+1)+A062041(n+1))`
-/

namespace A103414.P2545535212572960107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078316 (A228351 (n + 1) + A062041 (n + 1)).toNat

end

end A103414.P2545535212572960107

/-! ## A103414.P17001274973892860220

`gcd(A281977(A222048(n)), A303389(n+3))`
-/

namespace A103414.P17001274973892860220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A281977 (A222048 n).toNat) (A303389 (n + 3))

end

end A103414.P17001274973892860220

/-! ## A103414.P13792535397763870483

`C(A006641(n+1), A102683(A342514(2*n)))`
-/

namespace A103414.P13792535397763870483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006641 (n + 1)).toNat (A102683 (A342514 (2 * n)).toNat).toNat

end

end A103414.P13792535397763870483

/-! ## A103414.P17121410604254374764

`gcd(A001222(n+5), A038722(A351153(3*n+1)))`
-/

namespace A103414.P17121410604254374764
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (n + 5)) (A038722 (A351153 (3 * n + 1)).toNat)

end

end A103414.P17121410604254374764

/-!
# A103416: a(n) = n - ceiling(sqrt(prime(n))).

The programs for A103416, the canonical program `A103416.P11972475855525546389` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103416 has offset 0).

The definition of A103416 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103416.P4489440838681032880

`floor(n+1-sqrt(p?[abs(2*n-3)]+1))`
-/

namespace A103416.P4489440838681032880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - 3|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) - Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 : ℝ)⌋

end

end A103416.P4489440838681032880

namespace A103416

/-- `floor(n+1-sqrt(p?[abs(2*n-3)]+1))` -/
def P4489440838681032880.Spec : Prop :=
  ∀ n, P4489440838681032880.a n = A103416 n

end A103416

/-! ## A103416.P3362013583988249873

`n+1-ceil(sqrt(p?[round(8*n/7)]+1))`
-/

namespace A103416.P3362013583988249873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 : ℝ)⌉

end

end A103416.P3362013583988249873

namespace A103416

/-- `n+1-ceil(sqrt(p?[round(8*n/7)]+1))` -/
def P3362013583988249873.Spec : Prop :=
  ∀ n, P3362013583988249873.a n = A103416 n

end A103416

/-! ## A103416.P11972475855525546389

`A103355(n+1)-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A103416

/-- `A103355(n+1)-1` -/
def P11972475855525546389.Spec : Prop :=
  ∀ n, P11972475855525546389.a n = A103416 n

theorem P11972475855525546389.correct : P11972475855525546389.Spec := by
  intro n
  simp only [A103416]

end A103416

/-! ## A103416.P6007095248339804300

`n-A000006(1+n)`
-/

namespace A103416.P6007095248339804300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000006 (1 + n)

end

end A103416.P6007095248339804300

namespace A103416

/-- `n-A000006(1+n)` -/
def P6007095248339804300.Spec : Prop :=
  ∀ n, P6007095248339804300.a n = A103416 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6007095248339804300.correct : P6007095248339804300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103416] [A103416.P6007095248339804300.a, A103416.P11972475855525546389.a] [A000006, A000006.P2817507747577515147.a, A103355, A103355.P17909756641454416049.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000196, A000196.P15434771586934192083.a]

end A103416

/-! ## A103416.P4064216272220579282

`n-∑[char[A038107(n)]]`
-/

namespace A103416.P4064216272220579282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A103416.P4064216272220579282

namespace A103416

/-- `n-∑[char[A038107(n)]]` -/
def P4064216272220579282.Spec : Prop :=
  ∀ n, P4064216272220579282.a n = A103416 n

end A103416

/-! ## A103416.P11769361767086854125

`fp[A221056(n+1)]-1`
-/

namespace A103416.P11769361767086854125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221056 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A103416.P11769361767086854125

namespace A103416

/-- `fp[A221056(n+1)]-1` -/
def P11769361767086854125.Spec : Prop :=
  ∀ n, P11769361767086854125.a n = A103416 n

end A103416

/-! ## A103416.P10961087316806595376

`n-sqrt(A065730(n+1))`
-/

namespace A103416.P10961087316806595376
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.sqrt (A065730 (n + 1) : ℝ)

end

end A103416.P10961087316806595376

namespace A103416

/-- `n-sqrt(A065730(n+1))` -/
def P10961087316806595376.Spec : Prop :=
  ∀ n, P10961087316806595376.a n = (A103416 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10961087316806595376.correct : P10961087316806595376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103416] [A103416.P10961087316806595376.a, A103416.P11972475855525546389.a] [A065730, A065730.P12344914159723627506.a, A103355, A103355.P17909756641454416049.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A048760, A048760.P9900115946027900201.a, A000196, A000196.P15434771586934192083.a, A000290, A000290.P12206242496348924484.a]

end A103416

/-! ## A103416.P10969498186542157716

`1-A104103(n+1)+n`
-/

namespace A103416.P10969498186542157716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A104103 (n + 1) + (n : ℤ)

end

end A103416.P10969498186542157716

namespace A103416

/-- `1-A104103(n+1)+n` -/
def P10969498186542157716.Spec : Prop :=
  ∀ n, P10969498186542157716.a n = A103416 n

end A103416

/-! ## A103416.P10368659140057410291

`n-A096494(n+1)/2`
-/

namespace A103416.P10368659140057410291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (A096494 (n + 1) : ℚ) / 2

end

end A103416.P10368659140057410291

namespace A103416

/-- `n-A096494(n+1)/2` -/
def P10368659140057410291.Spec : Prop :=
  ∀ n, P10368659140057410291.a n = (A103416 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10368659140057410291.correct : P10368659140057410291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103416] [A103416.P10368659140057410291.a, A103416.P11972475855525546389.a] [A096494, A096494.P552534159965664402.a, A103355, A103355.P17909756641454416049.a, A000006, A000006.P2817507747577515147.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000196, A000196.P15434771586934192083.a]

end A103416

/-! ## A103416.P17644061672735130997

`n-floor(sqrt(A000040(n+1)))`
-/

namespace A103416.P17644061672735130997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A000040 (n + 1))

end

end A103416.P17644061672735130997

namespace A103416

/-- `n-floor(sqrt(A000040(n+1)))` -/
def P17644061672735130997.Spec : Prop :=
  ∀ n, P17644061672735130997.a n = A103416 n

/-- Found by the tactic `unfold_references`. -/
theorem P17644061672735130997.correct : P17644061672735130997.Spec := by
  intro n
  simp only [A103416, Nat.add_sub_cancel, A103416.P17644061672735130997.a, A103416.P11972475855525546389.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A103355, A103355.P17909756641454416049.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A103416

/-! ## A103416.P15706092675386815126

`n-floor(sqrt(A006005(n+1)))`
-/

namespace A103416.P15706092675386815126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A006005 (n + 1))

end

end A103416.P15706092675386815126

namespace A103416

/-- `n-floor(sqrt(A006005(n+1)))` -/
def P15706092675386815126.Spec : Prop :=
  ∀ n, P15706092675386815126.a n = A103416 n

end A103416

/-! ## A103416.P4664425992670465211

`n-floor(sqrt(A006093(n+1)))`
-/

namespace A103416.P4664425992670465211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A006093 (n + 1))

end

end A103416.P4664425992670465211

namespace A103416

/-- `n-floor(sqrt(A006093(n+1)))` -/
def P4664425992670465211.Spec : Prop :=
  ∀ n, P4664425992670465211.a n = A103416 n

end A103416

/-! ## A103416.P11485008966686108969

`n-floor(sqrt(A014193(n+1)))`
-/

namespace A103416.P11485008966686108969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A014193 (n + 1))

end

end A103416.P11485008966686108969

namespace A103416

/-- `n-floor(sqrt(A014193(n+1)))` -/
def P11485008966686108969.Spec : Prop :=
  ∀ n, P11485008966686108969.a n = A103416 n

end A103416

/-! ## A103416.P16056472160881287482

`n-floor(sqrt(A014686(n+1)))`
-/

namespace A103416.P16056472160881287482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A014686 (n + 1))

end

end A103416.P16056472160881287482

namespace A103416

/-- `n-floor(sqrt(A014686(n+1)))` -/
def P16056472160881287482.Spec : Prop :=
  ∀ n, P16056472160881287482.a n = A103416 n

end A103416

/-! ## A103416.P8175602329723543316

`n-floor(sqrt(A039915(n+1)))`
-/

namespace A103416.P8175602329723543316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A039915 (n + 1))

end

end A103416.P8175602329723543316

namespace A103416

/-- `n-floor(sqrt(A039915(n+1)))` -/
def P8175602329723543316.Spec : Prop :=
  ∀ n, P8175602329723543316.a n = A103416 n

end A103416

/-! ## A103416.P2370374087682112959

`n-floor(sqrt(A082542(n+1)))`
-/

namespace A103416.P2370374087682112959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A082542 (n + 1))

end

end A103416.P2370374087682112959

namespace A103416

/-- `n-floor(sqrt(A082542(n+1)))` -/
def P2370374087682112959.Spec : Prop :=
  ∀ n, P2370374087682112959.a n = A103416 n

end A103416

/-! ## A103416.P2366967336324016310

`n-floor(sqrt(A088190(n+1)))`
-/

namespace A103416.P2366967336324016310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A088190 (n + 1))

end

end A103416.P2366967336324016310

namespace A103416

/-- `n-floor(sqrt(A088190(n+1)))` -/
def P2366967336324016310.Spec : Prop :=
  ∀ n, P2366967336324016310.a n = A103416 n

end A103416

/-! ## A103416.P16760595392486939297

`n-floor(sqrt(A156037(n+1)))`
-/

namespace A103416.P16760595392486939297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A156037 (n + 1))

end

end A103416.P16760595392486939297

namespace A103416

/-- `n-floor(sqrt(A156037(n+1)))` -/
def P16760595392486939297.Spec : Prop :=
  ∀ n, P16760595392486939297.a n = A103416 n

end A103416

/-! ## A103416.P10357842129000963213

`Δ[n²]-A161188(n+1)`
-/

namespace A103416.P10357842129000963213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A161188 (n + 1)

end

end A103416.P10357842129000963213

namespace A103416

/-- `Δ[n²]-A161188(n+1)` -/
def P10357842129000963213.Spec : Prop :=
  ∀ n, P10357842129000963213.a n = A103416 n

/-- Found by the tactic `unfold_references`. -/
theorem P10357842129000963213.correct : P10357842129000963213.Spec := by
  intro n
  simp only [A103416, Nat.add_sub_cancel, A103416.P10357842129000963213.f1, A103416.P10357842129000963213.a, A103416.P11972475855525546389.a, A103355, A103355.P17909756641454416049.a, A161188, A161188.P8302005611444177040.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A103416

/-! ## A103416.P14220599448530994030

`n+1-sqrt(A145445(n+1))`
-/

namespace A103416.P14220599448530994030
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) - Real.sqrt (A145445 (n + 1) : ℝ)

end

end A103416.P14220599448530994030

namespace A103416

/-- `n+1-sqrt(A145445(n+1))` -/
def P14220599448530994030.Spec : Prop :=
  ∀ n, P14220599448530994030.a n = (A103416 n : ℝ)

end A103416

/-!
# A103417: Leading coefficients of self-interpolating polynomials from A103423.

The programs for A103417, there is no canonical definition to state claims against.
-/

/-! ## A103417.P12702370174789163369

`A103423(∑[n])`
-/

namespace A103417.P12702370174789163369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103423 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A103417.P12702370174789163369

/-!
# A103418: Lowest coefficients of self-interpolating polynomials from A103423.

The programs for A103418, there is no canonical definition to state claims against.
-/

/-! ## A103418.P1184564629152513337

`A103423(∑[n]+n)`
-/

namespace A103418.P1184564629152513337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103423 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A103418.P1184564629152513337

/-!
# A103419: Number of compositions of n in which the least part is odd.

The programs for A103419, there is no canonical definition to state claims against.
-/

/-! ## A103419.P7977703340479722560

`2^n-A103420(n+1)`
-/

namespace A103419.P7977703340479722560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A103420 (n + 1)

end

end A103419.P7977703340479722560

/-! ## A103419.P7225456408888069756

`abs(A103420(n+1)-A000079(n))`
-/

namespace A103419.P7225456408888069756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103420 (n + 1) - A000079 n|

end

end A103419.P7225456408888069756

/-! ## A103419.P11948370808126107147

`abs(A103420(n+1)-A171449(n))`
-/

namespace A103419.P11948370808126107147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103420 (n + 1) - A171449 n|

end

end A103419.P11948370808126107147

/-! ## A103419.P10749225364616923065

`A000051(n)-(A103420(n+1)+1)`
-/

namespace A103419.P10749225364616923065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A103420 (n + 1) + 1)

end

end A103419.P10749225364616923065

/-! ## A103419.P18101856458168382387

`A000225(n)+1-A103420(n+1)`
-/

namespace A103419.P18101856458168382387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A103420 (n + 1))

end

end A103419.P18101856458168382387

/-!
# A103420: Number of compositions of n in which the least part is even.

The programs for A103420, there is no canonical definition to state claims against.
-/

/-! ## A103420.P10848255618781008748

`2^n-A103419(n+1)`
-/

namespace A103420.P10848255618781008748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A103419 (n + 1)

end

end A103420.P10848255618781008748

/-! ## A103420.P2401553329652175197

`abs(A103419(n+1)-A000079(n))`
-/

namespace A103420.P2401553329652175197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103419 (n + 1) - A000079 n|

end

end A103420.P2401553329652175197

/-! ## A103420.P8845493395509704176

`and(-A103419(n+1), A000225(n))`
-/

namespace A103420.P8845493395509704176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A103419 (n + 1)) (A000225 n)

end

end A103420.P8845493395509704176

/-! ## A103420.P13994117079762908679

`A000051(n)-(A103419(n+1)+1)`
-/

namespace A103420.P13994117079762908679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A103419 (n + 1) + 1)

end

end A103420.P13994117079762908679

/-!
# A103421: Number of compositions of n in which the greatest part is odd.

The programs for A103421, there is no canonical definition to state claims against.
-/

/-! ## A103421.P16450157820851528584

`2^n-A103422(n+1)`
-/

namespace A103421.P16450157820851528584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A103422 (n + 1)

end

end A103421.P16450157820851528584

/-! ## A103421.P8703314603853688732

`abs(A103422(n+1)-A000079(n))`
-/

namespace A103421.P8703314603853688732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103422 (n + 1) - A000079 n|

end

end A103421.P8703314603853688732

/-! ## A103421.P269357998596454015

`abs(A103422(n+1)-A171449(n))`
-/

namespace A103421.P269357998596454015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103422 (n + 1) - A171449 n|

end

end A103421.P269357998596454015

/-! ## A103421.P1239445819916027337

`A000051(n)-(A103422(n+1)+1)`
-/

namespace A103421.P1239445819916027337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A103422 (n + 1) + 1)

end

end A103421.P1239445819916027337

/-! ## A103421.P13853818325963851646

`A000225(n)+1-A103422(n+1)`
-/

namespace A103421.P13853818325963851646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A103422 (n + 1))

end

end A103421.P13853818325963851646

/-!
# A103422: Number of compositions of n in which the greatest part is even.

The programs for A103422, there is no canonical definition to state claims against.
-/

/-! ## A103422.P6108249518565351370

`2^n-A103421(n+1)`
-/

namespace A103422.P6108249518565351370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A103421 (n + 1)

end

end A103422.P6108249518565351370

/-! ## A103422.P4360475013589593076

`abs(A103421(n+1)-A000079(n))`
-/

namespace A103422.P4360475013589593076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103421 (n + 1) - A000079 n|

end

end A103422.P4360475013589593076

/-! ## A103422.P9632741212214715547

`and(-A103421(n+1), A000225(n))`
-/

namespace A103422.P9632741212214715547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A103421 (n + 1)) (A000225 n)

end

end A103422.P9632741212214715547

/-! ## A103422.P10657254464636580100

`A000051(n)-(A103421(n+1)+1)`
-/

namespace A103422.P10657254464636580100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A103421 (n + 1) + 1)

end

end A103422.P10657254464636580100

/-! ## A103422.P8200944099052602750

`A334273(A304620(n+1))`
-/

namespace A103422.P8200944099052602750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (A304620 (n + 1)).toNat

end

end A103422.P8200944099052602750

/-!
# A103424: Expansion of e.g.f.: 1 + sinh(2*x).

The programs for A103424, the canonical program `A103424.P6710536826264513291` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103424 has offset 0).

The definition of A103424 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103424.P6710536826264513291

`ogf((1+2x-4x^2)/(1-4x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103424

/-- `ogf((1+2x-4x^2)/(1-4x^2))` -/
def P6710536826264513291.Spec : Prop :=
  ∀ n, P6710536826264513291.a n = A103424 n

theorem P6710536826264513291.correct : P6710536826264513291.Spec := by
  intro n
  simp only [A103424]

end A103424

/-! ## A103424.P7963614044959633726

`Δ[or(1, n)]^n`
-/

namespace A103424.P7963614044959633726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n

end

end A103424.P7963614044959633726

namespace A103424

/-- `Δ[or(1, n)]^n` -/
def P7963614044959633726.Spec : Prop :=
  ∀ n, P7963614044959633726.a n = A103424 n

end A103424

/-! ## A103424.P13904084440867348695

`Δ[and(n, -2)]^n`
-/

namespace A103424.P13904084440867348695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ n

end

end A103424.P13904084440867348695

namespace A103424

/-- `Δ[and(n, -2)]^n` -/
def P13904084440867348695.Spec : Prop :=
  ∀ n, P13904084440867348695.a n = A103424 n

end A103424

/-! ## A103424.P1035235463813957163

`(2*n%2)^n`
-/

namespace A103424.P1035235463813957163
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (n % 2)) ^ n

end

end A103424.P1035235463813957163

namespace A103424

/-- `(2*n%2)^n` -/
def P1035235463813957163.Spec : Prop :=
  ∀ n, (P1035235463813957163.a n : ℤ) = A103424 n

end A103424

/-! ## A103424.P16590057471027768616

`(2*and(1, n))^n`
-/

namespace A103424.P16590057471027768616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land 1 n) ^ n

end

end A103424.P16590057471027768616

namespace A103424

/-- `(2*and(1, n))^n` -/
def P16590057471027768616.Spec : Prop :=
  ∀ n, (P16590057471027768616.a n : ℤ) = A103424 n

end A103424

/-! ## A103424.P12766887046352910604

`lcm(2, and(1, n))^n`
-/

namespace A103424.P12766887046352910604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.land 1 n) ^ n

end

end A103424.P12766887046352910604

namespace A103424

/-- `lcm(2, and(1, n))^n` -/
def P12766887046352910604.Spec : Prop :=
  ∀ n, (P12766887046352910604.a n : ℤ) = A103424 n

end A103424

/-! ## A103424.P6069326376835879592

`and(2, -n²)^n`
-/

namespace A103424.P6069326376835879592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (-(n ^ 2 : ℤ)) ^ n

end

end A103424.P6069326376835879592

namespace A103424

/-- `and(2, -n²)^n` -/
def P6069326376835879592.Spec : Prop :=
  ∀ n, P6069326376835879592.a n = A103424 n

end A103424

/-! ## A103424.P13706336819594211115

`(1-(-1)^n)^n`
-/

namespace A103424.P13706336819594211115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (-1) ^ n) ^ n

end

end A103424.P13706336819594211115

namespace A103424

/-- `(1-(-1)^n)^n` -/
def P13706336819594211115.Spec : Prop :=
  ∀ n, P13706336819594211115.a n = A103424 n

end A103424

/-! ## A103424.P4353885655880957503

`and((-1)^n, 2^n)`
-/

namespace A103424.P4353885655880957503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-1) ^ n) (2 ^ n : ℤ)

end

end A103424.P4353885655880957503

namespace A103424

/-- `and((-1)^n, 2^n)` -/
def P4353885655880957503.Spec : Prop :=
  ∀ n, P4353885655880957503.a n = A103424 n

end A103424

/-! ## A103424.P15080054672290396121

`4*a(n-2)` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A103424.P15080054672290396121
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  4 * a (n - 2)

end

end A103424.P15080054672290396121

namespace A103424

/-- `4*a(n-2)` -/
def P15080054672290396121.Spec : Prop :=
  ∀ n, (P15080054672290396121.a n : ℤ) = A103424 n

/-- Found by the tactic `generating_function`. -/
theorem P15080054672290396121.correct : P15080054672290396121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103424, Nat.add_sub_cancel, A103424.P15080054672290396121.a, A103424.P6710536826264513291.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103424

/-! ## A103424.P4315566641562181706

`∑{p}[n+3, val(#², 2)^n]`
-/

namespace A103424.P4315566641562181706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (p ^ 2) 2 ^ n

end

end A103424.P4315566641562181706

namespace A103424

/-- `∑{p}[n+3, val(#², 2)^n]` -/
def P4315566641562181706.Spec : Prop :=
  ∀ n, (P4315566641562181706.a n : ℤ) = A103424 n

end A103424

/-! ## A103424.P6427993110844973674

`a(n-2)/(1/2)²` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A103424.P6427993110844973674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A103424.P6427993110844973674

namespace A103424

/-- `a(n-2)/(1/2)²` -/
def P6427993110844973674.Spec : Prop :=
  ∀ n, P6427993110844973674.a n = (A103424 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6427993110844973674.correct : P6427993110844973674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103424, Nat.add_sub_cancel, A103424.P6427993110844973674.a, A103424.P6710536826264513291.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103424

/-! ## A103424.P6185348507940151602

`floor(a(n-2)/(1-3/4))` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A103424.P6185348507940151602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  ⌊(a (n - 2) : ℚ) / (1 - (3 : ℚ) / 4)⌋

end

end A103424.P6185348507940151602

namespace A103424

/-- `floor(a(n-2)/(1-3/4))` -/
def P6185348507940151602.Spec : Prop :=
  ∀ n, P6185348507940151602.a n = A103424 n

end A103424

/-! ## A103424.P13040989756150576031

`a(n-2)+lcm(3, a(n-2))` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A103424.P13040989756150576031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  a (n - 2) + Nat.lcm 3 (a (n - 2))

end

end A103424.P13040989756150576031

namespace A103424

/-- `a(n-2)+lcm(3, a(n-2))` -/
def P13040989756150576031.Spec : Prop :=
  ∀ n, (P13040989756150576031.a n : ℤ) = A103424 n

end A103424

/-! ## A103424.P16807779068502031050

`a(n-2)+a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A103424.P16807779068502031050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + a (n - 2)))

end

end A103424.P16807779068502031050

namespace A103424

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-2)` -/
def P16807779068502031050.Spec : Prop :=
  ∀ n, (P16807779068502031050.a n : ℤ) = A103424 n

/-- Found by the tactic `generating_function`. -/
theorem P16807779068502031050.correct : P16807779068502031050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103424, Nat.add_sub_cancel, A103424.P16807779068502031050.a, A103424.P6710536826264513291.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103424

/-! ## A103424.P2959986679297510276

`floor((A277936(n)+1)/2)`
-/

namespace A103424.P2959986679297510276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A277936 n + 1 : ℚ) / 2⌋

end

end A103424.P2959986679297510276

namespace A103424

/-- `floor((A277936(n)+1)/2)` -/
def P2959986679297510276.Spec : Prop :=
  ∀ n, P2959986679297510276.a n = A103424 n

end A103424

/-! ## A103424.P8106486303979118527

`A199573((n+1)%(2*n+1))`
-/

namespace A103424.P8106486303979118527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199573 ((n + 1) % (2 * n + 1))

end

end A103424.P8106486303979118527

namespace A103424

/-- `A199573((n+1)%(2*n+1))` -/
def P8106486303979118527.Spec : Prop :=
  ∀ n, P8106486303979118527.a n = A103424 n

end A103424

/-! ## A103424.P12792488037409641959

`A131575(A014601(n))`
-/

namespace A103424.P12792488037409641959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 (A014601 n).toNat

end

end A103424.P12792488037409641959

namespace A103424

/-- `A131575(A014601(n))` -/
def P12792488037409641959.Spec : Prop :=
  ∀ n, P12792488037409641959.a n = A103424 n

end A103424

/-! ## A103424.P6620734408105060747

`A131572(A266220(n))`
-/

namespace A103424.P6620734408105060747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A266220 n).toNat

end

end A103424.P6620734408105060747

namespace A103424

/-- `A131572(A266220(n))` -/
def P6620734408105060747.Spec : Prop :=
  ∀ n, P6620734408105060747.a n = A103424 n

end A103424

/-! ## A103424.P12590491325537526180

`A297108(A062720(n+1))`
-/

namespace A103424.P12590491325537526180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297108 (A062720 (n + 1)).toNat

end

end A103424.P12590491325537526180

namespace A103424

/-- `A297108(A062720(n+1))` -/
def P12590491325537526180.Spec : Prop :=
  ∀ n, P12590491325537526180.a n = A103424 n

end A103424

/-!
# A103425: a(n) = 3*a(n-1) + a(n-2) - 3*a(n-3).

The programs for A103425, the canonical program `A103425.P12452645580836651238` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103425 has offset 0).

The definition of A103425 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+a(n-2)-3*a(n-3)` (program `A103425.P12452645580836651238`, by `A103425.P12452645580836651238.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103425.P6710022926270609685

`ogf((1-5x^2)/(1-3x-x^2+3x^3))`
-/

namespace A103425.P6710022926270609685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -5] [1, -3, -1, 3] n

end

end A103425.P6710022926270609685

namespace A103425

/-- `ogf((1-5x^2)/(1-3x-x^2+3x^3))` -/
def P6710022926270609685.Spec : Prop :=
  ∀ n, P6710022926270609685.a n = A103425 n

/-- Found by the tactic `generating_function`. -/
theorem P6710022926270609685.correct : P6710022926270609685.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103425, Nat.add_sub_cancel, A103425.P6710022926270609685.a, A103425.P12452645580836651238.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A103425

/-! ## A103425.P12452645580836651238

`3*a(n-1)+a(n-2)-3*a(n-3)` with `a(0)=1, a(1)=3, a(2)=5`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103425

/-- `3*a(n-1)+a(n-2)-3*a(n-3)` -/
def P12452645580836651238.Spec : Prop :=
  ∀ n, P12452645580836651238.a n = A103425 n

theorem P12452645580836651238.correct : P12452645580836651238.Spec := by
  intro n
  simp only [A103425]

end A103425

/-! ## A103425.P11452609393613927083

`1+(3^n-(-1)^n)/2`
-/

namespace A103425.P11452609393613927083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((3 ^ n : ℤ) - (-1) ^ n : ℚ) / 2

end

end A103425.P11452609393613927083

namespace A103425

/-- `1+(3^n-(-1)^n)/2` -/
def P11452609393613927083.Spec : Prop :=
  ∀ n, P11452609393613927083.a n = (A103425 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11452609393613927083.correct : P11452609393613927083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A103425, Nat.add_sub_cancel, A103425.P11452609393613927083.a, A103425.P12452645580836651238.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A103425, Nat.add_sub_cancel, A103425.P11452609393613927083.a, A103425.P12452645580836651238.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103425

/-! ## A103425.P3416212379699165052

`or(1, ∑[ceil(3^(n-1))])`
-/

namespace A103425.P3416212379699165052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A103425.P3416212379699165052

namespace A103425

/-- `or(1, ∑[ceil(3^(n-1))])` -/
def P3416212379699165052.Spec : Prop :=
  ∀ n, P3416212379699165052.a n = A103425 n

end A103425

/-! ## A103425.P10148116630798415895

`∑[ogf((-1+5x^2)/(-1+2x+3x^2))]`
-/

namespace A103425.P10148116630798415895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -5] [1, -2, -3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103425.P10148116630798415895

namespace A103425

/-- `∑[ogf((-1+5x^2)/(-1+2x+3x^2))]` -/
def P10148116630798415895.Spec : Prop :=
  ∀ n, P10148116630798415895.a n = A103425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10148116630798415895.correct : P10148116630798415895.Spec := by
  sequence_tactic Tactics.keepers_merged [A103425] [A103425.P10148116630798415895.f1, A103425.P10148116630798415895.a, A103425.P12452645580836651238.a] []

end A103425

/-! ## A103425.P1707853806520716109

`xor(2, 3*a(n-1)-2)` with `a(0)=1`
-/

namespace A103425.P1707853806520716109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor 2 (3 * a (n - 1) - 2)

end

end A103425.P1707853806520716109

namespace A103425

/-- `xor(2, 3*a(n-1)-2)` -/
def P1707853806520716109.Spec : Prop :=
  ∀ n, P1707853806520716109.a n = A103425 n

end A103425

/-! ## A103425.P421232348433939902

`xor(∑[ceil(3^(n-1))], char[2*n+1])`
-/

namespace A103425.P421232348433939902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A103425.P421232348433939902

namespace A103425

/-- `xor(∑[ceil(3^(n-1))], char[2*n+1])` -/
def P421232348433939902.Spec : Prop :=
  ∀ n, P421232348433939902.a n = A103425 n

end A103425

/-! ## A103425.P5078354977307556610

`3*a(n-2)+2*(a(n-1)-2)` with `a(0)=1, a(1)=3`
-/

namespace A103425.P5078354977307556610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 2) + 2 * (a (n - 1) - 2)

end

end A103425.P5078354977307556610

namespace A103425

/-- `3*a(n-2)+2*(a(n-1)-2)` -/
def P5078354977307556610.Spec : Prop :=
  ∀ n, P5078354977307556610.a n = A103425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5078354977307556610.correct : P5078354977307556610.Spec := by
  sequence_tactic Tactics.keepers_merged [A103425] [A103425.P5078354977307556610.a, A103425.P12452645580836651238.a] []

end A103425

/-! ## A103425.P10103832369172217390

`3*a(n-2)-2*(2-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A103425.P10103832369172217390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 2) - 2 * (2 - a (n - 1))

end

end A103425.P10103832369172217390

namespace A103425

/-- `3*a(n-2)-2*(2-a(n-1))` -/
def P10103832369172217390.Spec : Prop :=
  ∀ n, P10103832369172217390.a n = A103425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10103832369172217390.correct : P10103832369172217390.Spec := by
  sequence_tactic Tactics.keepers_merged [A103425] [A103425.P10103832369172217390.a, A103425.P12452645580836651238.a] []

end A103425

/-! ## A103425.P16243963458303531496

`abs(or(1, A341463(n)))`
-/

namespace A103425.P16243963458303531496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (A341463 n)|

end

end A103425.P16243963458303531496

namespace A103425

/-- `abs(or(1, A341463(n)))` -/
def P16243963458303531496.Spec : Prop :=
  ∀ n, P16243963458303531496.a n = A103425 n

end A103425

/-! ## A103425.P1827343709371074387

`∑[or(2, A140429(n))-1]`
-/

namespace A103425.P1827343709371074387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A140429 n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103425.P1827343709371074387

namespace A103425

/-- `∑[or(2, A140429(n))-1]` -/
def P1827343709371074387.Spec : Prop :=
  ∀ n, P1827343709371074387.a n = A103425 n

end A103425

/-! ## A103425.P18188388303998127891

`∑{#}[n, C(n, #)*A103424(#)]`
-/

namespace A103425.P18188388303998127891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A103424 k

end

end A103425.P18188388303998127891

namespace A103425

/-- `∑{#}[n, C(n, #)*A103424(#)]` -/
def P18188388303998127891.Spec : Prop :=
  ∀ n, P18188388303998127891.a n = A103425 n

end A103425

/-! ## A103425.P15124361327403761859

`Δ[A122983(n)+n]`
-/

namespace A103425.P15124361327403761859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122983 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103425.P15124361327403761859

namespace A103425

/-- `Δ[A122983(n)+n]` -/
def P15124361327403761859.Spec : Prop :=
  ∀ n, P15124361327403761859.a n = A103425 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15124361327403761859.correct : P15124361327403761859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103425] [A103425.P15124361327403761859.f1, A103425.P15124361327403761859.a, A103425.P12452645580836651238.a] [A122983, A122983.P4975975740937140405.a]

end A103425

/-! ## A103425.P7849155298813001492

`∑[abs(A287479(2*n)+1)]`
-/

namespace A103425.P7849155298813001492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A287479 (2 * n) + 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103425.P7849155298813001492

namespace A103425

/-- `∑[abs(A287479(2*n)+1)]` -/
def P7849155298813001492.Spec : Prop :=
  ∀ n, P7849155298813001492.a n = A103425 n

end A103425

/-! ## A103425.P7477074757315959160

`(A010684(n)+A000244(n))/2`
-/

namespace A103425.P7477074757315959160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010684 n + A000244 n : ℚ) / 2

end

end A103425.P7477074757315959160

namespace A103425

/-- `(A010684(n)+A000244(n))/2` -/
def P7477074757315959160.Spec : Prop :=
  ∀ n, P7477074757315959160.a n = (A103425 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7477074757315959160.correct : P7477074757315959160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103425] [A103425.P7477074757315959160.a, A103425.P12452645580836651238.a] [A000244, A000244.P17162167222172810417.a, A010684, A010684.P11440423886746696901.a]

end A103425

/-! ## A103425.P4125670098795923025

`floor(A000034(n)+A000244(n)/2)`
-/

namespace A103425.P4125670098795923025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000034 n : ℚ) + (A000244 n : ℚ) / 2⌋

end

end A103425.P4125670098795923025

namespace A103425

/-- `floor(A000034(n)+A000244(n)/2)` -/
def P4125670098795923025.Spec : Prop :=
  ∀ n, P4125670098795923025.a n = A103425 n

end A103425

/-! ## A103425.P17434309569467037003

`round((A024023(n)+3-A109613(n)+n)/2)`
-/

namespace A103425.P17434309569467037003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A024023 n + (3 - A109613 n + (n : ℤ)) : ℚ) / 2)

end

end A103425.P17434309569467037003

namespace A103425

/-- `round((A024023(n)+3-A109613(n)+n)/2)` -/
def P17434309569467037003.Spec : Prop :=
  ∀ n, P17434309569467037003.a n = A103425 n

end A103425

/-! ## A103425.P5591352073686878412

`∪[A007051(2*n+1)+1, A007051(2*n)]`
-/

namespace A103425.P5591352073686878412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (2 * n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A103425.P5591352073686878412

namespace A103425

/-- `∪[A007051(2*n+1)+1, A007051(2*n)]` -/
def P5591352073686878412.Spec : Prop :=
  ∀ n, (P5591352073686878412.a n : ℤ) = A103425 n

end A103425

/-! ## A103425.P8658748586782070241

`(A000244(n)-A057077(A016969(n))+2)/2`
-/

namespace A103425.P8658748586782070241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n - A057077 (A016969 n).toNat + 2 : ℚ) / 2

end

end A103425.P8658748586782070241

namespace A103425

/-- `(A000244(n)-A057077(A016969(n))+2)/2` -/
def P8658748586782070241.Spec : Prop :=
  ∀ n, P8658748586782070241.a n = (A103425 n : ℚ)

end A103425

/-! ## A103425.P13289428256604044358

`A005030(n)%A081251(n+1)`
-/

namespace A103425.P13289428256604044358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005030 n) (A081251 (n + 1))

end

end A103425.P13289428256604044358

namespace A103425

/-- `A005030(n)%A081251(n+1)` -/
def P13289428256604044358.Spec : Prop :=
  ∀ n, P13289428256604044358.a n = A103425 n

end A103425

/-!
# A103426: (1/4)*Number of non-degenerate triangles that can be formed from the points of an (n+1)X(n+1)X(n+1) lattice cube.

The programs for A103426, there is no canonical definition to state claims against.
-/

/-! ## A103426.P15694957353771933074

`A103500(n+1)+3*A103427(n+1)`
-/

namespace A103426.P15694957353771933074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103500 (n + 1) + 3 * A103427 (n + 1)

end

end A103426.P15694957353771933074

/-!
# A103427: (1/12) * Number of non-degenerate scalene triangles that can be formed from the points of an (n+1) X (n+1) X (n+1) lattice cube.

The programs for A103427, there is no canonical definition to state claims against.
-/

/-! ## A103427.P393110874113915134

`(A103426(n+1)-A103500(n+1))/3`
-/

namespace A103427.P393110874113915134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103426 (n + 1) - A103500 (n + 1) : ℚ) / 3

end

end A103427.P393110874113915134

/-!
# A103431: Subsequence of the Gaussian primes, where only Gaussian primes a+bi with a>0, b>=0 are listed. Ordered by the norm N(a+bi)=a^2+b^2 and the size of the real part, when the norms are equal. a(n) is the real part of the Gaussian prime. Sequence A103432 gives the imaginary parts.

The programs for A103431, there is no canonical definition to state claims against.
-/

/-! ## A103431.P5727067852447444683

`A023531(A000108(n))+A007879(n)`
-/

namespace A103431.P5727067852447444683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (A000108 n).toNat + A007879 n

end

end A103431.P5727067852447444683

/-! ## A103431.P3096676218355210088

`A152271(n)+A003849(A016743(n))`
-/

namespace A103431.P3096676218355210088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n + A003849 (A016743 n).toNat

end

end A103431.P3096676218355210088

/-! ## A103431.P454175756629442730

`A260739(n+1)+A211487(A000108(n))`
-/

namespace A103431.P454175756629442730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260739 (n + 1) + A211487 (A000108 n).toNat

end

end A103431.P454175756629442730

/-! ## A103431.P16407728746745635722

`A248034(n)+A010054(A229958(n+1))`
-/

namespace A103431.P16407728746745635722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248034 n + A010054 (A229958 (n + 1)).toNat

end

end A103431.P16407728746745635722

/-! ## A103431.P16606211455368739506

`A325352(n+1)+A189624(A001333(n))`
-/

namespace A103431.P16606211455368739506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325352 (n + 1) + A189624 (A001333 n).toNat

end

end A103431.P16606211455368739506

/-!
# A103432: Subsequence of the Gaussian primes, where only Gaussian primes a+bi with a>0, b>=0 are listed. Ordered by the norm N(a+bi)=a^2+b^2 and the size of the real part when the norms are equal. The sequence gives the imaginary parts. See A103431 for the real parts.

The programs for A103432, there is no canonical definition to state claims against.
-/

/-! ## A103432.P5860914970916759080

`A239621(lt[1, n*A239621(n+1)])`
-/

namespace A103432.P5860914970916759080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A239621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239621 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A103432.P5860914970916759080

/-! ## A103432.P757600544201521929

`A239397(lt[A199572(n), A239397(n+1)])`
-/

namespace A103432.P757600544201521929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199572 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239397 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A103432.P757600544201521929

/-!
# A103433: a(n) = Sum_{i=1..n} Fibonacci(2i-1)^2.

The programs for A103433, the canonical program `A103433.P6194559142303920155` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103433 has offset 0).

The definition of A103433 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103433.P11219175439661960046

`ogf((x-4x^2+x^3)/(1-9x+16x^2-9x^3+x^4))`
-/

namespace A103433.P11219175439661960046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, 1] [1, -9, 16, -9, 1] n

end

end A103433.P11219175439661960046

namespace A103433

/-- `ogf((x-4x^2+x^3)/(1-9x+16x^2-9x^3+x^4))` -/
def P11219175439661960046.Spec : Prop :=
  ∀ n, P11219175439661960046.a n = A103433 n

end A103433

/-! ## A103433.P6194559142303920155

`(A000045(4*n)+2*n)/5`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103433

/-- `(A000045(4*n)+2*n)/5` -/
def P6194559142303920155.Spec : Prop :=
  ∀ n, P6194559142303920155.a n = (A103433 n : ℚ)

end A103433

/-! ## A103433.P10108746420322740503

`∑[A001519(n)²]-1`
-/

namespace A103433.P10108746420322740503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103433.P10108746420322740503

namespace A103433

/-- `∑[A001519(n)²]-1` -/
def P10108746420322740503.Spec : Prop :=
  ∀ n, P10108746420322740503.a n = A103433 n

end A103433

/-! ## A103433.P12202958248038605273

`∑[(1-A186025(n))²]`
-/

namespace A103433.P12202958248038605273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A186025 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P12202958248038605273

namespace A103433

/-- `∑[(1-A186025(n))²]` -/
def P12202958248038605273.Spec : Prop :=
  ∀ n, P12202958248038605273.a n = A103433 n

end A103433

/-! ## A103433.P12767314055563803994

`∑[(A052995(n)/2)²]`
-/

namespace A103433.P12767314055563803994
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A052995 n : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P12767314055563803994

namespace A103433

/-- `∑[(A052995(n)/2)²]` -/
def P12767314055563803994.Spec : Prop :=
  ∀ n, P12767314055563803994.a n = (A103433 n : ℚ)

end A103433

/-! ## A103433.P5026446255715836485

`∑[(1-A093467(n+1))²]`
-/

namespace A103433.P5026446255715836485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A093467 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P5026446255715836485

namespace A103433

/-- `∑[(1-A093467(n+1))²]` -/
def P5026446255715836485.Spec : Prop :=
  ∀ n, P5026446255715836485.a n = A103433 n

end A103433

/-! ## A103433.P2290793656285544188

`∑[A087123(2*n)²]-1`
-/

namespace A103433.P2290793656285544188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087123 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103433.P2290793656285544188

namespace A103433

/-- `∑[A087123(2*n)²]-1` -/
def P2290793656285544188.Spec : Prop :=
  ∀ n, P2290793656285544188.a n = A103433 n

end A103433

/-! ## A103433.P14646748304106792482

`∑[A212804(2*n)²]-1`
-/

namespace A103433.P14646748304106792482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103433.P14646748304106792482

namespace A103433

/-- `∑[A212804(2*n)²]-1` -/
def P14646748304106792482.Spec : Prop :=
  ∀ n, P14646748304106792482.a n = A103433 n

end A103433

/-! ## A103433.P1428887771154173662

`∑[A000045(comp[2*(n+1)])²]`
-/

namespace A103433.P1428887771154173662
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P1428887771154173662

namespace A103433

/-- `∑[A000045(comp[2*(n+1)])²]` -/
def P1428887771154173662.Spec : Prop :=
  ∀ n, P1428887771154173662.a n = A103433 n

end A103433

/-! ## A103433.P4035136529393865633

`∑[record[A000045(lcm(16, n)/16)²]]`
-/

namespace A103433.P4035136529393865633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((Nat.lcm 16 n : ℚ) / 16)).toNat ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P4035136529393865633

namespace A103433

/-- `∑[record[A000045(lcm(16, n)/16)²]]` -/
def P4035136529393865633.Spec : Prop :=
  ∀ n, P4035136529393865633.a n = A103433 n

end A103433

/-! ## A103433.P15485431006622703898

`∑[floor((1-ϕ)*A000045(2*n))²]`
-/

namespace A103433.P15485431006622703898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - Real.goldenRatio) * (A000045 (2 * n) : ℝ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P15485431006622703898

namespace A103433

/-- `∑[floor((1-ϕ)*A000045(2*n))²]` -/
def P15485431006622703898.Spec : Prop :=
  ∀ n, P15485431006622703898.a n = A103433 n

end A103433

/-! ## A103433.P9853651477548609042

`∑[∑[A000045(abs(2*(1-n)))]²]-1`
-/

namespace A103433.P9853651477548609042
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |2 * (1 - (n : ℤ))|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103433.P9853651477548609042

namespace A103433

/-- `∑[∑[A000045(abs(2*(1-n)))]²]-1` -/
def P9853651477548609042.Spec : Prop :=
  ∀ n, P9853651477548609042.a n = A103433 n

end A103433

/-! ## A103433.P15730968537524364326

`∑[A000045(comp[2*(n-char[1])])²]-1`
-/

namespace A103433.P15730968537524364326
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103433.P15730968537524364326

namespace A103433

/-- `∑[A000045(comp[2*(n-char[1])])²]-1` -/
def P15730968537524364326.Spec : Prop :=
  ∀ n, P15730968537524364326.a n = A103433 n

end A103433

/-! ## A103433.P16031698009415520658

`a(n-1)+A000045(2*n-1)²` with `a(0)=0`
-/

namespace A103433.P16031698009415520658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A000045 (2 * n - 1) ^ 2

end

end A103433.P16031698009415520658

namespace A103433

/-- `a(n-1)+A000045(2*n-1)²` -/
def P16031698009415520658.Spec : Prop :=
  ∀ n, P16031698009415520658.a n = A103433 n

end A103433

/-! ## A103433.P9484017997810653298

`floor(a(n-1)+A000045(n-1+n)²)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A103433.P9484017997810653298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A000045 ((n : ℤ) - 1 + (n : ℤ)).toNat ^ 2

end

end A103433.P9484017997810653298

namespace A103433

/-- `floor(a(n-1)+A000045(n-1+n)²)` -/
def P9484017997810653298.Spec : Prop :=
  ∀ n, P9484017997810653298.a n = A103433 n

end A103433

/-! ## A103433.P5058094396202072334

`A115059(A113127(n))`
-/

namespace A103433.P5058094396202072334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115059 (A113127 n).toNat

end

end A103433.P5058094396202072334

namespace A103433

/-- `A115059(A113127(n))` -/
def P5058094396202072334.Spec : Prop :=
  ∀ n, P5058094396202072334.a n = A103433 n

end A103433

/-! ## A103433.P14203279054776035359

`∑[A007598(A004273(n))]`
-/

namespace A103433.P14203279054776035359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103433.P14203279054776035359

namespace A103433

/-- `∑[A007598(A004273(n))]` -/
def P14203279054776035359.Spec : Prop :=
  ∀ n, P14203279054776035359.a n = A103433 n

end A103433

/-! ## A103433.P4490664042954094289

`A001654(2*n)-A103434(n)`
-/

namespace A103433.P4490664042954094289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (2 * n) - A103434 n

end

end A103433.P4490664042954094289

namespace A103433

/-- `A001654(2*n)-A103434(n)` -/
def P4490664042954094289.Spec : Prop :=
  ∀ n, P4490664042954094289.a n = A103433 n

end A103433

/-! ## A103433.P12971233473184921572

`A103434(n)-A119283(2*n)`
-/

namespace A103433.P12971233473184921572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103434 n - A119283 (2 * n)

end

end A103433.P12971233473184921572

namespace A103433

/-- `A103434(n)-A119283(2*n)` -/
def P12971233473184921572.Spec : Prop :=
  ∀ n, P12971233473184921572.a n = A103433 n

end A103433

/-!
# A103434: a(n) = Sum_{i=1..n} Fibonacci(2i)^2.

The programs for A103434, the canonical program `A103434.P2183364077100428592` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103434 has offset 0).

The definition of A103434 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103434.P8792792742278362735

`ogf((x+x^2)/(1-9x+16x^2-9x^3+x^4))`
-/

namespace A103434.P8792792742278362735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1] [1, -9, 16, -9, 1] n

end

end A103434.P8792792742278362735

namespace A103434

/-- `ogf((x+x^2)/(1-9x+16x^2-9x^3+x^4))` -/
def P8792792742278362735.Spec : Prop :=
  ∀ n, P8792792742278362735.a n = A103434 n

end A103434

/-! ## A103434.P2269362080265608203

`∑{#}[2*n, (-1)^#*A000045(#)*A000045(#+1)]`
-/

namespace A103434.P2269362080265608203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A000045 k * A000045 (k + 1)

end

end A103434.P2269362080265608203

namespace A103434

/-- `∑{#}[2*n, (-1)^#*A000045(#)*A000045(#+1)]` -/
def P2269362080265608203.Spec : Prop :=
  ∀ n, P2269362080265608203.a n = A103434 n

end A103434

/-! ## A103434.P2183364077100428592

`1/5*(A000045(4*n+2)-2*n-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103434

/-- `1/5*(A000045(4*n+2)-2*n-1)` -/
def P2183364077100428592.Spec : Prop :=
  ∀ n, P2183364077100428592.a n = (A103434 n : ℚ)

end A103434

/-! ## A103434.P18064331433089321309

`∑[∑[floor(ϕ²*a(n-1))]²]` with `a(0)=0, a(1)=1`
-/

namespace A103434.P18064331433089321309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  ⌊Real.goldenRatio ^ 2 * (f2 (n - 1) : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P18064331433089321309

namespace A103434

/-- `∑[∑[floor(ϕ²*a(n-1))]²]` -/
def P18064331433089321309.Spec : Prop :=
  ∀ n, P18064331433089321309.a n = A103434 n

end A103434

/-! ## A103434.P15455450654377161077

`∑[∑{#}[n-1, C(2*n-1-#, #)]²]`
-/

namespace A103434.P15455450654377161077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f2 n + 1).toNat, Nat.choose ((2 * n : ℤ) - 1 - (k : ℤ)).toNat k) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P15455450654377161077

namespace A103434

/-- `∑[∑{#}[n-1, C(2*n-1-#, #)]²]` -/
def P15455450654377161077.Spec : Prop :=
  ∀ n, (P15455450654377161077.a n : ℤ) = A103434 n

end A103434

/-! ## A103434.P6201310393928210542

`∑[A049684(n)]`
-/

namespace A103434.P6201310393928210542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P6201310393928210542

namespace A103434

/-- `∑[A049684(n)]` -/
def P6201310393928210542.Spec : Prop :=
  ∀ n, P6201310393928210542.a n = A103434 n

end A103434

/-! ## A103434.P12529091318486850137

`A115059(4*n)`
-/

namespace A103434.P12529091318486850137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115059 (4 * n)

end

end A103434.P12529091318486850137

namespace A103434

/-- `A115059(4*n)` -/
def P12529091318486850137.Spec : Prop :=
  ∀ n, P12529091318486850137.a n = A103434 n

end A103434

/-! ## A103434.P8255612826689015097

`∑[A001906(n)²]`
-/

namespace A103434.P8255612826689015097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P8255612826689015097

namespace A103434

/-- `∑[A001906(n)²]` -/
def P8255612826689015097.Spec : Prop :=
  ∀ n, P8255612826689015097.a n = A103434 n

end A103434

/-! ## A103434.P10829898010451059859

`∑[A007598(2*n)]`
-/

namespace A103434.P10829898010451059859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P10829898010451059859

namespace A103434

/-- `∑[A007598(2*n)]` -/
def P10829898010451059859.Spec : Prop :=
  ∀ n, P10829898010451059859.a n = A103434 n

end A103434

/-! ## A103434.P106482394001594828

`∑[A357553(4*n)]`
-/

namespace A103434.P106482394001594828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357553 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P106482394001594828

namespace A103434

/-- `∑[A357553(4*n)]` -/
def P106482394001594828.Spec : Prop :=
  ∀ n, P106482394001594828.a n = A103434 n

end A103434

/-! ## A103434.P11083721989018414999

`∑[Δ[A001519(n)]²]`
-/

namespace A103434.P11083721989018414999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P11083721989018414999

namespace A103434

/-- `∑[Δ[A001519(n)]²]` -/
def P11083721989018414999.Spec : Prop :=
  ∀ n, P11083721989018414999.a n = A103434 n

end A103434

/-! ## A103434.P9255047587201898544

`∑[Δ[A032908(n)]²]`
-/

namespace A103434.P9255047587201898544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032908 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P9255047587201898544

namespace A103434

/-- `∑[Δ[A032908(n)]²]` -/
def P9255047587201898544.Spec : Prop :=
  ∀ n, P9255047587201898544.a n = A103434 n

end A103434

/-! ## A103434.P10175753902694619708

`∑[(1-A055588(n))²]`
-/

namespace A103434.P10175753902694619708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A055588 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P10175753902694619708

namespace A103434

/-- `∑[(1-A055588(n))²]` -/
def P10175753902694619708.Spec : Prop :=
  ∀ n, P10175753902694619708.a n = A103434 n

end A103434

/-! ## A103434.P16930894855890916083

`∑[A088305(n)²]-1`
-/

namespace A103434.P16930894855890916083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103434.P16930894855890916083

namespace A103434

/-- `∑[A088305(n)²]-1` -/
def P16930894855890916083.Spec : Prop :=
  ∀ n, P16930894855890916083.a n = A103434 n

end A103434

/-! ## A103434.P817929675620005152

`∑[(A249450(n)+2)²]`
-/

namespace A103434.P817929675620005152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A249450 n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P817929675620005152

namespace A103434

/-- `∑[(A249450(n)+2)²]` -/
def P817929675620005152.Spec : Prop :=
  ∀ n, P817929675620005152.a n = A103434 n

end A103434

/-! ## A103434.P15831731432896659172

`∑[A000045(2*n)²]`
-/

namespace A103434.P15831731432896659172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P15831731432896659172

namespace A103434

/-- `∑[A000045(2*n)²]` -/
def P15831731432896659172.Spec : Prop :=
  ∀ n, P15831731432896659172.a n = A103434 n

end A103434

/-! ## A103434.P6414497927611382323

`∑[A005013(2*n)²]`
-/

namespace A103434.P6414497927611382323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005013 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P6414497927611382323

namespace A103434

/-- `∑[A005013(2*n)²]` -/
def P6414497927611382323.Spec : Prop :=
  ∀ n, P6414497927611382323.a n = A103434 n

end A103434

/-! ## A103434.P4753692486851494852

`∑[A094966(2*n)²]`
-/

namespace A103434.P4753692486851494852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P4753692486851494852

namespace A103434

/-- `∑[A094966(2*n)²]` -/
def P4753692486851494852.Spec : Prop :=
  ∀ n, P4753692486851494852.a n = A103434 n

end A103434

/-! ## A103434.P7378528075306989167

`∑[A109522(2*n)²]`
-/

namespace A103434.P7378528075306989167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109522 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103434.P7378528075306989167

namespace A103434

/-- `∑[A109522(2*n)²]` -/
def P7378528075306989167.Spec : Prop :=
  ∀ n, P7378528075306989167.a n = A103434 n

end A103434

/-!
# A103435: a(n) = 2^n * Fibonacci(n).

The programs for A103435, the canonical program `A103435.P5733607655013083088` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103435 has offset 0).

The definition of A103435 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*A000045(n)` (program `A103435.P5733607655013083088`, by `A103435.P5733607655013083088.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103435.P13031136474013845542

`ogf(2x/(1-2x-4x^2))`
-/

namespace A103435.P13031136474013845542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -2, -4] n

end

end A103435.P13031136474013845542

namespace A103435

/-- `ogf(2x/(1-2x-4x^2))` -/
def P13031136474013845542.Spec : Prop :=
  ∀ n, P13031136474013845542.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13031136474013845542.correct : P13031136474013845542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P13031136474013845542.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a]

end A103435

/-! ## A103435.P13052167630817308825

`2*a(n-1)+4*a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A103435.P13052167630817308825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  2 * a (n - 1) + 4 * a (n - 2)

end

end A103435.P13052167630817308825

namespace A103435

/-- `2*a(n-1)+4*a(n-2)` -/
def P13052167630817308825.Spec : Prop :=
  ∀ n, (P13052167630817308825.a n : ℤ) = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13052167630817308825.correct : P13052167630817308825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P13052167630817308825.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a]

end A103435

/-! ## A103435.P4808696966008972383

`2*A085449(n)`
-/

namespace A103435.P4808696966008972383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085449 n

end

end A103435.P4808696966008972383

namespace A103435

/-- `2*A085449(n)` -/
def P4808696966008972383.Spec : Prop :=
  ∀ n, P4808696966008972383.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4808696966008972383.correct : P4808696966008972383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P4808696966008972383.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A085449, A085449.P739960782031410857.a]

end A103435

/-! ## A103435.P5733607655013083088

`2^n*A000045(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103435

/-- `2^n*A000045(n)` -/
def P5733607655013083088.Spec : Prop :=
  ∀ n, P5733607655013083088.a n = A103435 n

theorem P5733607655013083088.correct : P5733607655013083088.Spec := by
  intro n
  simp only [A103435]

end A103435

/-! ## A103435.P2310352326145839890

`2^n*round(ϕ^n/sqrt(5))`
-/

namespace A103435.P2310352326145839890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ))

end

end A103435.P2310352326145839890

namespace A103435

/-- `2^n*round(ϕ^n/sqrt(5))` -/
def P2310352326145839890.Spec : Prop :=
  ∀ n, P2310352326145839890.a n = A103435 n

end A103435

/-! ## A103435.P10808994637121754045

`8*(a(n-3)+a(n-2))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A103435.P10808994637121754045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  8 * (a (n - 3) + a (n - 2))

end

end A103435.P10808994637121754045

namespace A103435

/-- `8*(a(n-3)+a(n-2))` -/
def P10808994637121754045.Spec : Prop :=
  ∀ n, (P10808994637121754045.a n : ℤ) = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10808994637121754045.correct : P10808994637121754045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P10808994637121754045.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a]

end A103435

/-! ## A103435.P14412449968009468748

`4*(a(n-1)-2*a(n-3))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A103435.P14412449968009468748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  4 * (a (n - 1) - 2 * a (n - 3))

end

end A103435.P14412449968009468748

namespace A103435

/-- `4*(a(n-1)-2*a(n-3))` -/
def P14412449968009468748.Spec : Prop :=
  ∀ n, P14412449968009468748.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14412449968009468748.correct : P14412449968009468748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P14412449968009468748.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a]

end A103435

/-! ## A103435.P4346993674589463020

`∑{#}[floor((n-1)/2), C(n-1-#, #)*2^n]`
-/

namespace A103435.P4346993674589463020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - 1 - (k : ℤ)).toNat k * 2 ^ n

end

end A103435.P4346993674589463020

namespace A103435

/-- `∑{#}[floor((n-1)/2), C(n-1-#, #)*2^n]` -/
def P4346993674589463020.Spec : Prop :=
  ∀ n, (P4346993674589463020.a n : ℤ) = A103435 n

end A103435

/-! ## A103435.P6083623279747966913

`Δ[A014334(n)]`
-/

namespace A103435.P6083623279747966913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103435.P6083623279747966913

namespace A103435

/-- `Δ[A014334(n)]` -/
def P6083623279747966913.Spec : Prop :=
  ∀ n, P6083623279747966913.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6083623279747966913.correct : P6083623279747966913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P6083623279747966913.f1, A103435.P6083623279747966913.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A014334, A014334.P13857905234463766476.a]

end A103435

/-! ## A103435.P18008195826963307188

`A006483(n)-1`
-/

namespace A103435.P18008195826963307188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006483 n - 1

end

end A103435.P18008195826963307188

namespace A103435

/-- `A006483(n)-1` -/
def P18008195826963307188.Spec : Prop :=
  ∀ n, P18008195826963307188.a n = A103435 n

/-- Found by the tactic `unfold_references`. -/
theorem P18008195826963307188.correct : P18008195826963307188.Spec := by
  intro n
  simp only [A103435, Nat.add_sub_cancel, A103435.P18008195826963307188.a, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a, A006483, A006483.P1423349417915343725.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A103435

/-! ## A103435.P1103334641067044998

`A209084(n)/2`
-/

namespace A103435.P1103334641067044998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209084 n : ℚ) / 2

end

end A103435.P1103334641067044998

namespace A103435

/-- `A209084(n)/2` -/
def P1103334641067044998.Spec : Prop :=
  ∀ n, P1103334641067044998.a n = (A103435 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1103334641067044998.correct : P1103334641067044998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P1103334641067044998.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A209084, A209084.P17628721794901898696.a]

end A103435

/-! ## A103435.P987859063130525978

`Δ[2*A014335(n)]`
-/

namespace A103435.P987859063130525978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103435.P987859063130525978

namespace A103435

/-- `Δ[2*A014335(n)]` -/
def P987859063130525978.Spec : Prop :=
  ∀ n, P987859063130525978.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P987859063130525978.correct : P987859063130525978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P987859063130525978.f1, A103435.P987859063130525978.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A014335, A014335.P18281927150287947530.a]

end A103435

/-! ## A103435.P13626276465533280384

`abs(A086344(n+1)/2)`
-/

namespace A103435.P13626276465533280384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A086344 (n + 1) : ℚ) / 2|

end

end A103435.P13626276465533280384

namespace A103435

/-- `abs(A086344(n+1)/2)` -/
def P13626276465533280384.Spec : Prop :=
  ∀ n, P13626276465533280384.a n = (A103435 n : ℚ)

end A103435

/-! ## A103435.P4387122914845975835

`Δ[2^n/5*A000032(n)]`
-/

namespace A103435.P4387122914845975835
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 5 * (A000032 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103435.P4387122914845975835

namespace A103435

/-- `Δ[2^n/5*A000032(n)]` -/
def P4387122914845975835.Spec : Prop :=
  ∀ n, P4387122914845975835.a n = (A103435 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4387122914845975835.correct : P4387122914845975835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P4387122914845975835.f1, A103435.P4387122914845975835.a, A103435.P5733607655013083088.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A103435

/-! ## A103435.P7858340642479685530

`A063782(n)-A084057(n)`
-/

namespace A103435.P7858340642479685530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063782 n - A084057 n

end

end A103435.P7858340642479685530

namespace A103435

/-- `A063782(n)-A084057(n)` -/
def P7858340642479685530.Spec : Prop :=
  ∀ n, P7858340642479685530.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7858340642479685530.correct : P7858340642479685530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P7858340642479685530.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A063782, A063782.P750457964841289750.a, A084057, A084057.P15831015062418186845.a]

end A103435

/-! ## A103435.P11442474782229414929

`A093043(n+1)+A093042(n)`
-/

namespace A103435.P11442474782229414929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093043 (n + 1) + A093042 n

end

end A103435.P11442474782229414929

namespace A103435

/-- `A093043(n+1)+A093042(n)` -/
def P11442474782229414929.Spec : Prop :=
  ∀ n, P11442474782229414929.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11442474782229414929.correct : P11442474782229414929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P11442474782229414929.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A093042, A093042.P826109446157459072.a, A093043, A093043.P16195009962351085280.a, A001045, A001045.P7867134490160464591.a]

end A103435

/-! ## A103435.P10612064008431118427

`A093045(n)+A093044(n+1)`
-/

namespace A103435.P10612064008431118427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093045 n + A093044 (n + 1)

end

end A103435.P10612064008431118427

namespace A103435

/-- `A093045(n)+A093044(n+1)` -/
def P10612064008431118427.Spec : Prop :=
  ∀ n, P10612064008431118427.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10612064008431118427.correct : P10612064008431118427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P10612064008431118427.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A093044, A093044.P8184675162386132713.a, A093045, A093045.P12068821877396402852.a]

end A103435

/-! ## A103435.P5675118769624708178

`A014334(n+1)-A014334(n)`
-/

namespace A103435.P5675118769624708178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014334 (n + 1) - A014334 n

end

end A103435.P5675118769624708178

namespace A103435

/-- `A014334(n+1)-A014334(n)` -/
def P5675118769624708178.Spec : Prop :=
  ∀ n, P5675118769624708178.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5675118769624708178.correct : P5675118769624708178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P5675118769624708178.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A014334, A014334.P13857905234463766476.a]

end A103435

/-! ## A103435.P6341720605706409486

`A063727(n)+A063727(n)-A087131(n)`
-/

namespace A103435.P6341720605706409486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n + (A063727 n - A087131 n)

end

end A103435.P6341720605706409486

namespace A103435

/-- `A063727(n)+A063727(n)-A087131(n)` -/
def P6341720605706409486.Spec : Prop :=
  ∀ n, P6341720605706409486.a n = A103435 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6341720605706409486.correct : P6341720605706409486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103435] [A103435.P6341720605706409486.a, A103435.P5733607655013083088.a] [A000045, A000045.P11838749114346432762.a, A063727, A063727.P4628812826446673500.a, A087131, A087131.P12842770828918022610.a, A000032, A000032.P8352177345629330861.a]

end A103435

/-!
# A103436: a(n) = Sum_{i>=1} i^n*Fibonacci(i)/2^i.

The programs for A103436, there is no canonical definition to state claims against.
-/

/-! ## A103436.P12697941296676123781

`2*A098799(n)`
-/

namespace A103436.P12697941296676123781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098799 n

end

end A103436.P12697941296676123781

/-! ## A103436.P9136652288505972566

`lcm(A010700(n), A098799(n))`
-/

namespace A103436.P9136652288505972566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010700 n) (A098799 n)

end

end A103436.P9136652288505972566

/-! ## A103436.P15777867586517696581

`A103437(n)-2*A302922(n)`
-/

namespace A103436.P15777867586517696581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103437 n - 2 * A302922 n

end

end A103436.P15777867586517696581

/-! ## A103436.P17960898584495155475

`lcm(2, A098799(A008554(n+1)))`
-/

namespace A103436.P17960898584495155475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A098799 (A008554 (n + 1)).toNat)

end

end A103436.P17960898584495155475

/-! ## A103436.P6910476079599380472

`A098799(A008554(n+1))+A098799(n)`
-/

namespace A103436.P6910476079599380472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098799 (A008554 (n + 1)).toNat + A098799 n

end

end A103436.P6910476079599380472

/-!
# A103437: Sum_{i>=1} (i^n*Lucas(i)/2^i).

The programs for A103437, there is no canonical definition to state claims against.
-/

/-! ## A103437.P1046630013100221831

`A302926(n%a(n-1)+1)` with `a(0)=4`
-/

namespace A103437.P1046630013100221831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A302926 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A103437.P1046630013100221831

/-! ## A103437.P659031808072000252

`A302926(n+1)-A000038(n)`
-/

namespace A103437.P659031808072000252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302926 (n + 1) - A000038 n

end

end A103437.P659031808072000252

/-! ## A103437.P2870197535774664319

`A302926(n+1)-2*A000007(n)`
-/

namespace A103437.P2870197535774664319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302926 (n + 1) - 2 * A000007 n

end

end A103437.P2870197535774664319

/-! ## A103437.P16681993124593099504

`A302926(n+1)+A000038(n)*A156706(n+1)`
-/

namespace A103437.P16681993124593099504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302926 (n + 1) + A000038 n * A156706 (n + 1)

end

end A103437.P16681993124593099504

/-! ## A103437.P15484245128230709499

`A302926(n+1)+(-A000038(n))^A000201(n+1)`
-/

namespace A103437.P15484245128230709499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A302926 (n + 1) : ℚ) + (-A000038 n : ℚ) ^ (A000201 (n + 1) : ℤ)

end

end A103437.P15484245128230709499

/-!
# A103438: Square array T(m,n) read by antidiagonals: Sum_{k=1..n} k^m.

The programs for A103438, the canonical program `A103438.P17124900926383950609` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103438 has offset 0).

The definition of A103438 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4773 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103438.P14817633277698433192

`T(n-1,k-1)+col(n)^(row(n)-col(n))` with `a(0)=0`
-/

namespace A103438.P14817633277698433192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A103438.P14817633277698433192

namespace A103438

/-- `T(n-1,k-1)+col(n)^(row(n)-col(n))` -/
def P14817633277698433192.Spec : Prop :=
  ∀ n, P14817633277698433192.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P17124900926383950609

`A004248(n)+T(n-1,k-1)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103438

/-- `A004248(n)+T(n-1,k-1)` -/
def P17124900926383950609.Spec : Prop :=
  ∀ n, P17124900926383950609.a n = A103438 n

theorem P17124900926383950609.correct : P17124900926383950609.Spec := by
  intro n
  simp only [A103438]

end A103438

/-! ## A103438.P85697437358637708

`T(n-1,k-1)+col(n)^A025581(n)` with `a(0)=0`
-/

namespace A103438.P85697437358637708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n : ℚ) ^ (A025581 n : ℤ)

end

end A103438.P85697437358637708

namespace A103438

/-- `T(n-1,k-1)+col(n)^A025581(n)` -/
def P85697437358637708.Spec : Prop :=
  ∀ n, P85697437358637708.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P15543472894525945833

`T(n-1,k-1)+col(n)^col(A061579(n))` with `a(0)=0`
-/

namespace A103438.P15543472894525945833
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n ^ SequenceMachineLib.triCol (A061579 n).toNat

end

end A103438.P15543472894525945833

namespace A103438

/-- `T(n-1,k-1)+col(n)^col(A061579(n))` -/
def P15543472894525945833.Spec : Prop :=
  ∀ n, (P15543472894525945833.a n : ℤ) = A103438 n

end A103438

/-! ## A103438.P2077496627911389344

`A055652(n)-A003992(n)+T(n-1,k-1)` with `a(0)=0`
-/

namespace A103438.P2077496627911389344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A055652 n - A003992 n + SequenceMachineLib.triUpLeft a n

end

end A103438.P2077496627911389344

namespace A103438

/-- `A055652(n)-A003992(n)+T(n-1,k-1)` -/
def P2077496627911389344.Spec : Prop :=
  ∀ n, P2077496627911389344.a n = A103438 n

end A103438

/-! ## A103438.P11372473770552633393

`T(n-1,k-1)+A002262(n)^A025581(n)` with `a(0)=0`
-/

namespace A103438.P11372473770552633393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002262 n : ℚ) ^ (A025581 n : ℤ)

end

end A103438.P11372473770552633393

namespace A103438

/-- `T(n-1,k-1)+A002262(n)^A025581(n)` -/
def P11372473770552633393.Spec : Prop :=
  ∀ n, P11372473770552633393.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P7854349196616105199

`T(n-1,k-1)+A002262(n)^(A004736(n+1)-1)` with `a(0)=0`
-/

namespace A103438.P7854349196616105199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002262 n : ℚ) ^ (A004736 (n + 1) - 1 : ℤ)

end

end A103438.P7854349196616105199

namespace A103438

/-- `T(n-1,k-1)+A002262(n)^(A004736(n+1)-1)` -/
def P7854349196616105199.Spec : Prop :=
  ∀ n, P7854349196616105199.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P429760348480821119

`T(n-1,k-1)+(A002260(n+1)-1)^A025581(n)` with `a(0)=0`
-/

namespace A103438.P429760348480821119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002260 (n + 1) - 1 : ℚ) ^ (A025581 n : ℤ)

end

end A103438.P429760348480821119

namespace A103438

/-- `T(n-1,k-1)+(A002260(n+1)-1)^A025581(n)` -/
def P429760348480821119.Spec : Prop :=
  ∀ n, P429760348480821119.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P5209851407261866295

`T(n-1,k-1)+A002262(n)^(A057555(2*(n+1))-1)` with `a(0)=0`
-/

namespace A103438.P5209851407261866295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002262 n : ℚ) ^ (A057555 (2 * (n + 1)) - 1 : ℤ)

end

end A103438.P5209851407261866295

namespace A103438

/-- `T(n-1,k-1)+A002262(n)^(A057555(2*(n+1))-1)` -/
def P5209851407261866295.Spec : Prop :=
  ∀ n, P5209851407261866295.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P6039738644125316032

`T(n-1,k-1)+(A002260(n+1)-1)^(A004736(n+1)-1)` with `a(0)=0`
-/

namespace A103438.P6039738644125316032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002260 (n + 1) - 1 : ℚ) ^ (A004736 (n + 1) - 1 : ℤ)

end

end A103438.P6039738644125316032

namespace A103438

/-- `T(n-1,k-1)+(A002260(n+1)-1)^(A004736(n+1)-1)` -/
def P6039738644125316032.Spec : Prop :=
  ∀ n, P6039738644125316032.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P8617262584526184151

`T(n-1,k-1)+A002262(n)^(A000217(round(sqrt(2*n+1)))-(n+1))` with `a(0)=0`
-/

namespace A103438.P8617262584526184151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A002262 n : ℚ) ^ (A000217 (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))).toNat - (n + 1 : ℤ) : ℤ)

end

end A103438.P8617262584526184151

namespace A103438

/-- `T(n-1,k-1)+A002262(n)^(A000217(round(sqrt(2*n+1)))-(n+1))` -/
def P8617262584526184151.Spec : Prop :=
  ∀ n, P8617262584526184151.a n = (A103438 n : ℚ)

end A103438

/-! ## A103438.P9376899190005121698

`A003992(row(n)*(row(n)+3)/2-col(n))+T(n-1,k-1)` with `a(0)=0`
-/

namespace A103438.P9376899190005121698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A003992 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat + SequenceMachineLib.triUpLeft a n

end

end A103438.P9376899190005121698

namespace A103438

/-- `A003992(row(n)*(row(n)+3)/2-col(n))+T(n-1,k-1)` -/
def P9376899190005121698.Spec : Prop :=
  ∀ n, P9376899190005121698.a n = A103438 n

end A103438

/-! ## A103438.P17834639076957001500

`A192001(A038722(1+n))-A009998(n)`
-/

namespace A103438.P17834639076957001500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192001 (A038722 (1 + n)).toNat - A009998 n

end

end A103438.P17834639076957001500

namespace A103438

/-- `A192001(A038722(1+n))-A009998(n)` -/
def P17834639076957001500.Spec : Prop :=
  ∀ n, P17834639076957001500.a n = A103438 n

end A103438

/-! ## A103438.P5246807480606356962

`A192001(A185869(n+1)-A016777(n))-A009998(n)`
-/

namespace A103438.P5246807480606356962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192001 (A185869 (n + 1) - A016777 n).toNat - A009998 n

end

end A103438.P5246807480606356962

namespace A103438

/-- `A192001(A185869(n+1)-A016777(n))-A009998(n)` -/
def P5246807480606356962.Spec : Prop :=
  ∀ n, P5246807480606356962.a n = A103438 n

end A103438

/-!
# A103439: a(n) = Sum_{i=0..n-1} Sum_{j=0..i} (i-j+1)^j.

The programs for A103439, there is no canonical definition to state claims against.
-/

/-! ## A103439.P6528170027720788715

`∑[∑{#}[n-1, (n-#)^#]]`
-/

namespace A103439.P6528170027720788715
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ((n : ℤ) - (k : ℤ)) ^ k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103439.P6528170027720788715

/-! ## A103439.P6376564585352673670

`A104879(n)-1`
-/

namespace A103439.P6376564585352673670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104879 n - 1

end

end A103439.P6376564585352673670

/-! ## A103439.P31309643731982021

`∑[A101494(∑[n])]-1`
-/

namespace A103439.P31309643731982021
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101494 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103439.P31309643731982021

/-! ## A103439.P18333241329179825193

`A026898(n-1)+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A103439.P18333241329179825193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A026898 (n - 1) + a (n - 1)

end

end A103439.P18333241329179825193

/-! ## A103439.P14399755442496118947

`∑[A026898(n)]-A026898(n)`
-/

namespace A103439.P14399755442496118947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026898 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A026898 n

end

end A103439.P14399755442496118947

/-! ## A103439.P1403031438984519287

`∑[A026898(n)]%Δ[A104879(n)]`
-/

namespace A103439.P1403031438984519287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026898 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (f2 (n + 1) - f2 n)

end

end A103439.P1403031438984519287

/-! ## A103439.P4974277504294614315

`∑[A003101(n)+1]%A026898(n)`
-/

namespace A103439.P4974277504294614315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003101 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A026898 n)

end

end A103439.P4974277504294614315

/-! ## A103439.P15722245383164423962

`∑[A101494(∑[n+1])]%A026898(n)`
-/

namespace A103439.P15722245383164423962
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101494 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A026898 n)

end

end A103439.P15722245383164423962

/-! ## A103439.P13273740455707741049

`∑[(A062810(n+1)+1)/2]%A026898(n)`
-/

namespace A103439.P13273740455707741049
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062810 (n + 1) + 1 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)) (A026898 n)

end

end A103439.P13273740455707741049

/-! ## A103439.P14852215598428562417

`∑[A287216(∑[n+2]-1)]-1`
-/

namespace A103439.P14852215598428562417
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287216 (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A103439.P14852215598428562417

/-!
# A103440: a(n) = Sum[d|n, d==1 (mod 3), d^2] - Sum[d|n, d==2 (mod 3), d^2].

The programs for A103440, the canonical program `A103440.P7885621993487044640` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103440 has offset 1).

The definition of A103440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103440.P7885621993487044640

`∑{d}[1+n, #*A162397(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A103440

/-- `∑{d}[1+n, #*A162397(#)]` -/
def P7885621993487044640.Spec : Prop :=
  ∀ n, P7885621993487044640.a n = A103440 (n + 1)

theorem P7885621993487044640.correct : P7885621993487044640.Spec := by
  intro n
  simp only [A103440, Nat.add_sub_cancel]

end A103440

/-! ## A103440.P3394195225349946250

`A103637(1+n)-A103638(n+1)`
-/

namespace A103440.P3394195225349946250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103637 (1 + n) - A103638 (n + 1)

end

end A103440.P3394195225349946250

namespace A103440

/-- `A103637(1+n)-A103638(n+1)` -/
def P3394195225349946250.Spec : Prop :=
  ∀ n, P3394195225349946250.a n = A103440 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3394195225349946250.correct : P3394195225349946250.Spec := by
  intro n
  simp only [A103440, Nat.add_sub_cancel, A103440.P3394195225349946250.a, A103440.P7885621993487044640.f1, A103440.P7885621993487044640.a, A103637, A103637.P8644165102707501571.f1, A103637.P8644165102707501571.a, A103638, A103638.P9627106120389046738.a, A162397, A162397.P17892200127642729839.a, A102283, A102283.P18218274576938374007.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A103440

/-! ## A103440.P5360588016775410336

`∑{d}[n+1, A111661(#)*A209229((n+1)/#)]`
-/

namespace A103440.P5360588016775410336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A111661 d * A209229 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A103440.P5360588016775410336

namespace A103440

/-- `∑{d}[n+1, A111661(#)*A209229((n+1)/#)]` -/
def P5360588016775410336.Spec : Prop :=
  ∀ n, P5360588016775410336.a n = A103440 (n + 1)

end A103440

/-! ## A103440.P1320684252859581795

`∑{d}[n+1, A036987(#-1)*A111661((n+1)/#)]`
-/

namespace A103440.P1320684252859581795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A036987 (d - 1) * A111661 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A103440.P1320684252859581795

namespace A103440

/-- `∑{d}[n+1, A036987(#-1)*A111661((n+1)/#)]` -/
def P1320684252859581795.Spec : Prop :=
  ∀ n, P1320684252859581795.a n = A103440 (n + 1)

end A103440

/-! ## A103440.P15249082963207732023

`∑{d}[n+1, #²*A102283(#)]`
-/

namespace A103440.P15249082963207732023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d ^ 2 : ℤ) * A102283 d

end

end A103440.P15249082963207732023

namespace A103440

/-- `∑{d}[n+1, #²*A102283(#)]` -/
def P15249082963207732023.Spec : Prop :=
  ∀ n, P15249082963207732023.a n = A103440 (n + 1)

end A103440

/-! ## A103440.P1817264814162919019

`A181905(A038502(n+1))`
-/

namespace A103440.P1817264814162919019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181905 (A038502 (n + 1)).toNat

end

end A103440.P1817264814162919019

namespace A103440

/-- `A181905(A038502(n+1))` -/
def P1817264814162919019.Spec : Prop :=
  ∀ n, P1817264814162919019.a n = A103440 (n + 1)

end A103440

/-!
# A103441: Triangle read by rows: T(n,k) = number of bracelets of n beads (necklaces that can be flipped over) with exactly two colors and k white beads for which the set of distances among the white beads are different.

The programs for A103441, there is no canonical definition to state claims against.
-/

/-! ## A103441.P16323347976580835586

`A224697(lt[1, A174039(n)])`
-/

namespace A103441.P16323347976580835586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224697 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A103441.P16323347976580835586

/-! ## A103441.P18319458730051941490

`A110591(3^A180980(n+1))`
-/

namespace A103441.P18319458730051941490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A180980 (n + 1) : ℤ))).toNat

end

end A103441.P18319458730051941490

/-! ## A103441.P410170329112595187

`A033265(A088635(A131402(n)))`
-/

namespace A103441.P410170329112595187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033265 (A088635 (A131402 n).toNat).toNat

end

end A103441.P410170329112595187

/-! ## A103441.P7220031762203852903

`A037968(A118180(n))`
-/

namespace A103441.P7220031762203852903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037968 (A118180 n).toNat

end

end A103441.P7220031762203852903

/-!
# A103442: Row sums of A103441. Number of two-colored bracelets of n beads with different sets of distances among the white beads.

The programs for A103442, there is no canonical definition to state claims against.
-/

/-! ## A103442.P14842404524737606396

`A055086(n)+A002024(A307062(n))`
-/

namespace A103442.P14842404524737606396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 n + A002024 (A307062 n).toNat

end

end A103442.P14842404524737606396

/-! ## A103442.P14483264587807516134

`A257639(A060925(n))+A000720(n+1)`
-/

namespace A103442.P14483264587807516134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A060925 n).toNat + A000720 (n + 1)

end

end A103442.P14483264587807516134

/-! ## A103442.P12018540931307288323

`A079643(∑[A282732(n)])`
-/

namespace A103442.P12018540931307288323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282732 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079643 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A103442.P12018540931307288323

/-! ## A103442.P15139411867387601774

`A004526(n)+A000194(A291000(n))`
-/

namespace A103442.P15139411867387601774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + A000194 (A291000 n).toNat

end

end A103442.P15139411867387601774

/-!
# A103444: Triangle read by rows: T(n,k) is number of unitary divisors of C(n,k), 0<=k<=n.

The programs for A103444, the canonical program `A103444.P17671933729630594425` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103444 has offset 0).

The definition of A103444 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103444.P17671933729630594425

`2^A001221(C(row(n), col(n)))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103444

/-- `2^A001221(C(row(n), col(n)))` -/
def P17671933729630594425.Spec : Prop :=
  ∀ n, P17671933729630594425.a n = (A103444 n : ℚ)

end A103444

/-! ## A103444.P333998683801514431

`2^A048571(n)`
-/

namespace A103444.P333998683801514431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A048571 n : ℤ)

end

end A103444.P333998683801514431

namespace A103444

/-- `2^A048571(n)` -/
def P333998683801514431.Spec : Prop :=
  ∀ n, P333998683801514431.a n = (A103444 n : ℚ)

end A103444

/-! ## A103444.P1647931111292523615

`A000079(A048571(n))`
-/

namespace A103444.P1647931111292523615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A048571 n).toNat

end

end A103444.P1647931111292523615

namespace A103444

/-- `A000079(A048571(n))` -/
def P1647931111292523615.Spec : Prop :=
  ∀ n, P1647931111292523615.a n = A103444 n

end A103444

/-! ## A103444.P12907118156412716122

`∏{p}[T(n-1,k-1)+T(n-1,k), ceil(root(2, #))]` with `a(0)=1`
-/

namespace A103444.P12907118156412716122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (p : ℝ))⌉

end

end A103444.P12907118156412716122

namespace A103444

/-- `∏{p}[T(n-1,k-1)+T(n-1,k), ceil(root(2, #))]` -/
def P12907118156412716122.Spec : Prop :=
  ∀ n, P12907118156412716122.a n = A103444 n

end A103444

/-! ## A103444.P12459487033544494452

`∏{e}[∏{p}[T(n-1,k-1)+T(n-1,k), #], #+1]` with `a(0)=1`
-/

namespace A103444.P12459487033544494452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A103444.P12459487033544494452

namespace A103444

/-- `∏{e}[∏{p}[T(n-1,k-1)+T(n-1,k), #], #+1]` -/
def P12459487033544494452.Spec : Prop :=
  ∀ n, (P12459487033544494452.a n : ℤ) = A103444 n

end A103444

/-! ## A103444.P7250456348751294937

`∏{p}[C(row(n), col(n)), 2%#²]`
-/

namespace A103444.P7250456348751294937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), 2 % p ^ 2

end

end A103444.P7250456348751294937

namespace A103444

/-- `∏{p}[C(row(n), col(n)), 2%#²]` -/
def P7250456348751294937.Spec : Prop :=
  ∀ n, (P7250456348751294937.a n : ℤ) = A103444 n

end A103444

/-! ## A103444.P165523934591358535

`∏{p}[A007318(n), ceil(atan(#))]`
-/

namespace A103444.P165523934591358535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈Real.arctan (p : ℝ)⌉

end

end A103444.P165523934591358535

namespace A103444

/-- `∏{p}[A007318(n), ceil(atan(#))]` -/
def P165523934591358535.Spec : Prop :=
  ∀ n, P165523934591358535.a n = A103444 n

end A103444

/-! ## A103444.P8765227581923557542

`∏{p}[A117440(n), ceil(atan(#))]`
-/

namespace A103444.P8765227581923557542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117440 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈Real.arctan (p : ℝ)⌉

end

end A103444.P8765227581923557542

namespace A103444

/-- `∏{p}[A117440(n), ceil(atan(#))]` -/
def P8765227581923557542.Spec : Prop :=
  ∀ n, P8765227581923557542.a n = A103444 n

end A103444

/-! ## A103444.P17771377852984998666

`∏{e}[A080396(n), A000040(#)]`
-/

namespace A103444.P17771377852984998666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A103444.P17771377852984998666

namespace A103444

/-- `∏{e}[A080396(n), A000040(#)]` -/
def P17771377852984998666.Spec : Prop :=
  ∀ n, P17771377852984998666.a n = A103444 n

end A103444

/-! ## A103444.P10649292764532669272

`∏{p}[A007318(n), A001222(#²)]`
-/

namespace A103444.P10649292764532669272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 (p ^ 2)

end

end A103444.P10649292764532669272

namespace A103444

/-- `∏{p}[A007318(n), A001222(#²)]` -/
def P10649292764532669272.Spec : Prop :=
  ∀ n, P10649292764532669272.a n = A103444 n

end A103444

/-! ## A103444.P3766047609116204210

`∏{p}[A007318(n), A319786(#²)]`
-/

namespace A103444.P3766047609116204210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A319786 (p ^ 2)

end

end A103444.P3766047609116204210

namespace A103444

/-- `∏{p}[A007318(n), A319786(#²)]` -/
def P3766047609116204210.Spec : Prop :=
  ∀ n, P3766047609116204210.a n = A103444 n

end A103444

/-! ## A103444.P4759558001659810469

`A000005(A080396(n))`
-/

namespace A103444.P4759558001659810469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A080396 n).toNat

end

end A103444.P4759558001659810469

namespace A103444

/-- `A000005(A080396(n))` -/
def P4759558001659810469.Spec : Prop :=
  ∀ n, P4759558001659810469.a n = A103444 n

end A103444

/-! ## A103444.P2647614777173710148

`∑{d}[A007318(n), abs(A008683(#))]`
-/

namespace A103444.P2647614777173710148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, |A008683 d|

end

end A103444.P2647614777173710148

namespace A103444

/-- `∑{d}[A007318(n), abs(A008683(#))]` -/
def P2647614777173710148.Spec : Prop :=
  ∀ n, P2647614777173710148.a n = A103444 n

end A103444

/-! ## A103444.P14031158802038780370

`A034444(A007318(n))`
-/

namespace A103444.P14031158802038780370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A007318 n).toNat

end

end A103444.P14031158802038780370

namespace A103444

/-- `A034444(A007318(n))` -/
def P14031158802038780370.Spec : Prop :=
  ∀ n, P14031158802038780370.a n = A103444 n

end A103444

/-! ## A103444.P1848501814999490100

`A365210(A007318(2*n-n))`
-/

namespace A103444.P1848501814999490100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365210 (A007318 (2 * n - n)).toNat

end

end A103444.P1848501814999490100

namespace A103444

/-- `A365210(A007318(2*n-n))` -/
def P1848501814999490100.Spec : Prop :=
  ∀ n, P1848501814999490100.a n = A103444 n

end A103444

/-! ## A103444.P3528295049982101465

`A086669(A131112(n))`
-/

namespace A103444.P3528295049982101465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086669 (A131112 n).toNat

end

end A103444.P3528295049982101465

namespace A103444

/-- `A086669(A131112(n))` -/
def P3528295049982101465.Spec : Prop :=
  ∀ n, P3528295049982101465.a n = A103444 n

end A103444

/-! ## A103444.P3913735975441358328

`A264782(A132046(n))`
-/

namespace A103444.P3913735975441358328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264782 (A132046 n).toNat

end

end A103444.P3913735975441358328

namespace A103444

/-- `A264782(A132046(n))` -/
def P3913735975441358328.Spec : Prop :=
  ∀ n, P3913735975441358328.a n = A103444 n

end A103444

/-! ## A103444.P14283974930593596336

`∏{e}[A080396(n)², #]`
-/

namespace A103444.P14283974930593596336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080396 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A103444.P14283974930593596336

namespace A103444

/-- `∏{e}[A080396(n)², #]` -/
def P14283974930593596336.Spec : Prop :=
  ∀ n, (P14283974930593596336.a n : ℤ) = A103444 n

end A103444

/-!
# A103445: Sum of the numbers of unitary divisors of the binomial coefficients C(n,k), k=0..n.

The programs for A103445, there is no canonical definition to state claims against.
-/

/-! ## A103445.P15577468840901054546

`∑[and(A003418(n), A245879(n+1))]`
-/

namespace A103445.P15577468840901054546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003418 n) (A245879 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103445.P15577468840901054546

/-! ## A103445.P1336108374486869540

`A027383(∑[char[A172119(3*n+1)]])`
-/

namespace A103445.P1336108374486869540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172119 (3 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A103445.P1336108374486869540

/-! ## A103445.P17384695218401878666

`or(A173068(A000041(n)), A191113(n+1))`
-/

namespace A103445.P17384695218401878666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A173068 (A000041 n).toNat) (A191113 (n + 1))

end

end A103445.P17384695218401878666

/-! ## A103445.P1678767374756062129

`or(A100143(n+1), A111894(A242362(n)))`
-/

namespace A103445.P1678767374756062129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A100143 (n + 1)) (A111894 (A242362 n).toNat)

end

end A103445.P1678767374756062129

/-!
# A103446: Unlabeled analog of A025168.

The programs for A103446, there is no canonical definition to state claims against.
-/

/-! ## A103446.P9947313001129747981

`ceil(n/(n+1))*A218482(n)`
-/

namespace A103446.P9947313001129747981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (n + 1 : ℚ)⌉ * A218482 n

end

end A103446.P9947313001129747981

/-! ## A103446.P10297088515311428500

`A218482(n)-A000007(n)`
-/

namespace A103446.P10297088515311428500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218482 n - A000007 n

end

end A103446.P10297088515311428500

/-! ## A103446.P5378381797023436796

`and(A057428(n), A218482(n))`
-/

namespace A103446.P5378381797023436796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A218482 n)

end

end A103446.P5378381797023436796

/-! ## A103446.P11452877496599537837

`and(A134824(n), A218482(n))`
-/

namespace A103446.P11452877496599537837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A134824 n) (A218482 n)

end

end A103446.P11452877496599537837

/-! ## A103446.P2903934801871675987

`A218482(n)-A326956(2*n+1)`
-/

namespace A103446.P2903934801871675987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218482 n - A326956 (2 * n + 1)

end

end A103446.P2903934801871675987

/-! ## A103446.P13208433669616073195

`Δ[A218481(log2(ceil(2^(n-1))))]`
-/

namespace A103446.P13208433669616073195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218481 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103446.P13208433669616073195

/-! ## A103446.P3723133002215740473

`record[Δ[A218481(floor(3*n/5))]]`
-/

namespace A103446.P3723133002215740473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218481 ⌊3 * ((n : ℚ) / 5)⌋.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103446.P3723133002215740473

/-! ## A103446.P11548829436731791280

`A218482(n)%A002409(n)`
-/

namespace A103446.P11548829436731791280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A218482 n) (A002409 n)

end

end A103446.P11548829436731791280

/-! ## A103446.P2940757294081002561

`∑{#}[n, C(n, #)*A240690(#+1)]`
-/

namespace A103446.P2940757294081002561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A240690 (k + 1)

end

end A103446.P2940757294081002561

/-! ## A103446.P7215331827511406541

`A218482(n)%A002039(n)`
-/

namespace A103446.P7215331827511406541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A218482 n) (A002039 n)

end

end A103446.P7215331827511406541

/-! ## A103446.P7482687024077042570

`A218482(n)%A000149(n)`
-/

namespace A103446.P7482687024077042570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A218482 n) (A000149 n)

end

end A103446.P7482687024077042570

/-! ## A103446.P2722903773996631672

`and(A024036(n), A218482(n))`
-/

namespace A103446.P2722903773996631672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024036 n) (A218482 n)

end

end A103446.P2722903773996631672

/-! ## A103446.P17596880604205966738

`and(A198693(n), A218482(n))`
-/

namespace A103446.P17596880604205966738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198693 n) (A218482 n)

end

end A103446.P17596880604205966738

/-! ## A103446.P12946225854425580215

`and(A114569(n), A218482(n))`
-/

namespace A103446.P12946225854425580215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A114569 n) (A218482 n)

end

end A103446.P12946225854425580215

/-! ## A103446.P12971867182300027003

`and(A156760(n), A218482(n))`
-/

namespace A103446.P12971867182300027003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A156760 n) (A218482 n)

end

end A103446.P12971867182300027003

/-! ## A103446.P12182195724499252028

`and(A198694(n), A218482(n))`
-/

namespace A103446.P12182195724499252028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198694 n) (A218482 n)

end

end A103446.P12182195724499252028

/-! ## A103446.P15818527453156284504

`and(A198695(n), A218482(n))`
-/

namespace A103446.P15818527453156284504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198695 n) (A218482 n)

end

end A103446.P15818527453156284504

/-! ## A103446.P11440911650324036792

`A398990(∑[n+1]+1)`
-/

namespace A103446.P11440911650324036792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398990 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A103446.P11440911650324036792

/-!
# A103447: Triangle read by rows: T(n,k) = Moebius(binomial(n,k)) (0 <= k <= n).

The programs for A103447, the canonical program `A103447.P16192378896202134082` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103447 has offset 0).

The definition of A103447 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(C(row(n), col(n)))` (program `A103447.P16192378896202134082`, by `A103447.P16192378896202134082.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103447.P16192378896202134082

`A008683(C(row(n), col(n)))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103447

/-- `A008683(C(row(n), col(n)))` -/
def P16192378896202134082.Spec : Prop :=
  ∀ n, P16192378896202134082.a n = A103447 n

theorem P16192378896202134082.correct : P16192378896202134082.Spec := by
  intro n
  simp only [A103447]

end A103447

/-! ## A103447.P9174891763122253944

`A008683(A007318(n))`
-/

namespace A103447.P9174891763122253944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A007318 n).toNat

end

end A103447.P9174891763122253944

namespace A103447

/-- `A008683(A007318(n))` -/
def P9174891763122253944.Spec : Prop :=
  ∀ n, P9174891763122253944.a n = A103447 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9174891763122253944.correct : P9174891763122253944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103447] [A103447.P9174891763122253944.a, A103447.P16192378896202134082.a] [A007318, A007318.P11755526479805562006.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A103447

/-! ## A103447.P7226800188889240892

`∏{e}[T(n-1,k-1)+T(n-1,k), -floor(1/#)]` with `a(0)=1`
-/

namespace A103447.P7226800188889240892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)

end

end A103447.P7226800188889240892

namespace A103447

/-- `∏{e}[T(n-1,k-1)+T(n-1,k), -floor(1/#)]` -/
def P7226800188889240892.Spec : Prop :=
  ∀ n, P7226800188889240892.a n = A103447 n

end A103447

/-! ## A103447.P11325302217644892980

`round(1/∏{e}[T(n-1,k-1)+T(n-1,k), -#²])` with `a(0)=1`
-/

namespace A103447.P11325302217644892980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ))

end

end A103447.P11325302217644892980

namespace A103447

/-- `round(1/∏{e}[T(n-1,k-1)+T(n-1,k), -#²])` -/
def P11325302217644892980.Spec : Prop :=
  ∀ n, P11325302217644892980.a n = A103447 n

end A103447

/-! ## A103447.P16436269695027154873

`round(1/∏{e}[T(n-1,k)-T(n-1,k-1), -#²])` with `a(0)=1`
-/

namespace A103447.P16436269695027154873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-(Nat.factorization (f1 n).natAbs p ^ 2 : ℤ)) : ℤ) : ℚ))

end

end A103447.P16436269695027154873

namespace A103447

/-- `round(1/∏{e}[T(n-1,k)-T(n-1,k-1), -#²])` -/
def P16436269695027154873.Spec : Prop :=
  ∀ n, P16436269695027154873.a n = A103447 n

end A103447

/-! ## A103447.P18144156131790518881

`∏{e}[T(n-1,k-1)-abs(T(n-1,k)), -floor(1/#)]` with `a(0)=1, a(1)=-1, a(2)=1`
-/

namespace A103447.P18144156131790518881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n - |SequenceMachineLib.triUp f1 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-⌊1 / (Nat.factorization (f1 n).natAbs p : ℚ)⌋)

end

end A103447.P18144156131790518881

namespace A103447

/-- `∏{e}[T(n-1,k-1)-abs(T(n-1,k)), -floor(1/#)]` -/
def P18144156131790518881.Spec : Prop :=
  ∀ n, P18144156131790518881.a n = A103447 n

end A103447

/-! ## A103447.P194215800688282343

`∏{e}[A007318(n), -floor(1/#)]`
-/

namespace A103447.P194215800688282343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-⌊1 / (Nat.factorization (f1 n).natAbs p : ℚ)⌋)

end

end A103447.P194215800688282343

namespace A103447

/-- `∏{e}[A007318(n), -floor(1/#)]` -/
def P194215800688282343.Spec : Prop :=
  ∀ n, P194215800688282343.a n = A103447 n

end A103447

/-! ## A103447.P15444196457622436366

`∏{e}[abs(A117440(n)), -floor(1/#)]`
-/

namespace A103447.P15444196457622436366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-⌊1 / (Nat.factorization (f1 n).natAbs p : ℚ)⌋)

end

end A103447.P15444196457622436366

namespace A103447

/-- `∏{e}[abs(A117440(n)), -floor(1/#)]` -/
def P15444196457622436366.Spec : Prop :=
  ∀ n, P15444196457622436366.a n = A103447 n

end A103447

/-! ## A103447.P11458355476997349897

`A055615(A007318(n))/A271187(n)`
-/

namespace A103447.P11458355476997349897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055615 (A007318 n).toNat : ℚ) / (A271187 n : ℚ)

end

end A103447.P11458355476997349897

namespace A103447

/-- `A055615(A007318(n))/A271187(n)` -/
def P11458355476997349897.Spec : Prop :=
  ∀ n, P11458355476997349897.a n = (A103447 n : ℚ)

end A103447

/-! ## A103447.P11963036752694895585

`A307420(A131114(n))`
-/

namespace A103447.P11963036752694895585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307420 (A131114 n).toNat

end

end A103447.P11963036752694895585

namespace A103447

/-- `A307420(A131114(n))` -/
def P11963036752694895585.Spec : Prop :=
  ∀ n, P11963036752694895585.a n = A103447 n

end A103447

/-!
# A103448: a(n) = Sum_{k=0..n} Moebius(binomial(n,k)).

The programs for A103448, the canonical program `A103448.P3698599101399805804` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103448 has offset 0).

The definition of A103448 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A008683(C(n, #))]` (program `A103448.P3698599101399805804`, by `A103448.P3698599101399805804.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103448.P3698599101399805804

`∑{#}[n, A008683(C(n, #))]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103448

/-- `∑{#}[n, A008683(C(n, #))]` -/
def P3698599101399805804.Spec : Prop :=
  ∀ n, P3698599101399805804.a n = A103448 n

theorem P3698599101399805804.correct : P3698599101399805804.Spec := by
  intro n
  simp only [A103448]

end A103448

/-!
# A103449: Values of k such that Sum_{m=0..k} Moebius(binomial(k,m)) = 0.

The programs for A103449, the canonical program `A103449.P15821363235425661569` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103449 has offset 1).

The definition of A103449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103449.P15821363235425661569

`eq[0, A103448(n)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A103449

/-- `eq[0, A103448(n)]` -/
def P15821363235425661569.Spec : Prop :=
  ∀ n, (P15821363235425661569.a n : ℤ) = A103449 (n + 1)

theorem P15821363235425661569.correct : P15821363235425661569.Spec := by
  intro n
  simp only [A103449, Nat.add_sub_cancel]

end A103449

/-! ## A103449.P1135602021873302978

`lt[A055778(A103448(n)²), 1]`
-/

namespace A103449.P1135602021873302978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055778 (A103448 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A103449.P1135602021873302978

namespace A103449

/-- `lt[A055778(A103448(n)²), 1]` -/
def P1135602021873302978.Spec : Prop :=
  ∀ n, (P1135602021873302978.a n : ℤ) = A103449 (n + 1)

end A103449

/-! ## A103449.P17189730274144085904

`lt[A074206(A103448(n)²), 1]`
-/

namespace A103449.P17189730274144085904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A103448 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A103449.P17189730274144085904

namespace A103449

/-- `lt[A074206(A103448(n)²), 1]` -/
def P17189730274144085904.Spec : Prop :=
  ∀ n, (P17189730274144085904.a n : ℤ) = A103449 (n + 1)

end A103449

/-! ## A103449.P9811938975796883386

`lt[A103448(A103448(n)²), 2]`
-/

namespace A103449.P9811938975796883386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103448 (A103448 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A103449.P9811938975796883386

namespace A103449

/-- `lt[A103448(A103448(n)²), 2]` -/
def P9811938975796883386.Spec : Prop :=
  ∀ n, (P9811938975796883386.a n : ℤ) = A103449 (n + 1)

end A103449

/-! ## A103449.P3957806593742437690

`lt[A103448(n)^2, A249442(2*n+4)]`
-/

namespace A103449.P3957806593742437690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103448 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249442 (2 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A103449.P3957806593742437690

namespace A103449

/-- `lt[A103448(n)^2, A249442(2*n+4)]` -/
def P3957806593742437690.Spec : Prop :=
  ∀ n, (P3957806593742437690.a n : ℤ) = A103449 (n + 1)

end A103449

/-!
# A103450: A figurate number triangle read by rows.

The programs for A103450, the canonical program `A103450.P15759975905584063005` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103450 has offset 0).

The definition of A103450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103450.P1657933861726278484

`A144225(1+n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A103450.P1657933861726278484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A144225 (1 + n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A103450.P1657933861726278484

namespace A103450

/-- `A144225(1+n)+T(n-1,k)+T(n-1,k-1)` -/
def P1657933861726278484.Spec : Prop :=
  ∀ n, P1657933861726278484.a n = A103450 n

end A103450

/-! ## A103450.P8695541157334161341

`A159854(1+n)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A103450.P8695541157334161341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A159854 (1 + n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A103450.P8695541157334161341

namespace A103450

/-- `A159854(1+n)+T(n-1,k)+T(n-1,k-1)` -/
def P8695541157334161341.Spec : Prop :=
  ∀ n, P8695541157334161341.a n = A103450 n

end A103450

/-! ## A103450.P10875150094687498145

`A127954(2+n)-Δ[A097805(n)]`
-/

namespace A103450.P10875150094687498145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127954 (2 + n) - (f1 (n + 1) - f1 n)

end

end A103450.P10875150094687498145

namespace A103450

/-- `A127954(2+n)-Δ[A097805(n)]` -/
def P10875150094687498145.Spec : Prop :=
  ∀ n, P10875150094687498145.a n = A103450 n

end A103450

/-! ## A103450.P8967674513939407448

`A007318(n)+A155865(n)-A103451(n)`
-/

namespace A103450.P8967674513939407448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A155865 n - A103451 n)

end

end A103450.P8967674513939407448

namespace A103450

/-- `A007318(n)+A155865(n)-A103451(n)` -/
def P8967674513939407448.Spec : Prop :=
  ∀ n, P8967674513939407448.a n = A103450 n

end A103450

/-! ## A103450.P15759975905584063005

`A007318(n)+A025581(n)*A097805(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A103450

/-- `A007318(n)+A025581(n)*A097805(n)` -/
def P15759975905584063005.Spec : Prop :=
  ∀ n, P15759975905584063005.a n = A103450 n

theorem P15759975905584063005.correct : P15759975905584063005.Spec := by
  intro n
  simp only [A103450]

end A103450

/-! ## A103450.P4829708970718093671

`A007318(n)+A155865(n)%A155863(n)`
-/

namespace A103450.P4829708970718093671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + Int.tmod (A155865 n) (A155863 n)

end

end A103450.P4829708970718093671

namespace A103450

/-- `A007318(n)+A155865(n)%A155863(n)` -/
def P4829708970718093671.Spec : Prop :=
  ∀ n, P4829708970718093671.a n = A103450 n

end A103450

/-! ## A103450.P6469223436163840233

`A128710(n)-(A127954(n+1)+A097805(n+1))`
-/

namespace A103450.P6469223436163840233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128710 n - (A127954 (n + 1) + A097805 (n + 1))

end

end A103450.P6469223436163840233

namespace A103450

/-- `A128710(n)-(A127954(n+1)+A097805(n+1))` -/
def P6469223436163840233.Spec : Prop :=
  ∀ n, P6469223436163840233.a n = A103450 n

end A103450

/-! ## A103450.P10690653472292678408

`A097805(n)+A002260(n+1)*A097805(n+1)`
-/

namespace A103450.P10690653472292678408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + A002260 (n + 1) * A097805 (n + 1)

end

end A103450.P10690653472292678408

namespace A103450

/-- `A097805(n)+A002260(n+1)*A097805(n+1)` -/
def P10690653472292678408.Spec : Prop :=
  ∀ n, P10690653472292678408.a n = A103450 n

end A103450

/-! ## A103450.P1724038417865943505

`A097805(n)+A002262(n+1)*A097805(n+1)`
-/

namespace A103450.P1724038417865943505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n + A002262 (n + 1) * A097805 (n + 1)

end

end A103450.P1724038417865943505

namespace A103450

/-- `A097805(n)+A002262(n+1)*A097805(n+1)` -/
def P1724038417865943505.Spec : Prop :=
  ∀ n, P1724038417865943505.a n = A103450 n

end A103450

/-! ## A103450.P11392994569764567865

`A127954(n+2)+A097805(n)-A097805(n+1)`
-/

namespace A103450.P11392994569764567865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127954 (n + 2) + (A097805 n - A097805 (n + 1))

end

end A103450.P11392994569764567865

namespace A103450

/-- `A127954(n+2)+A097805(n)-A097805(n+1)` -/
def P11392994569764567865.Spec : Prop :=
  ∀ n, P11392994569764567865.a n = A103450 n

end A103450

/-! ## A103450.P6661404764610044759

`A097805(A014132(n+1))+A025581(n)*A097805(n)`
-/

namespace A103450.P6661404764610044759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (A014132 (n + 1)).toNat + A025581 n * A097805 n

end

end A103450.P6661404764610044759

namespace A103450

/-- `A097805(A014132(n+1))+A025581(n)*A097805(n)` -/
def P6661404764610044759.Spec : Prop :=
  ∀ n, P6661404764610044759.a n = A103450 n

end A103450

/-!
# A103451: Triangular array T read by rows: T(n, 0) = T(n, n) = 1, T(n, k) = 0 for 0 < k < n.

The programs for A103451, the canonical program `A103451.P17979688990469160940` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103451 has offset 0).

The definition of A103451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103451.P17979688990469160940

`abs(Δ[abs(T(n-1,k))])` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103451

/-- `abs(Δ[abs(T(n-1,k))])` -/
def P17979688990469160940.Spec : Prop :=
  ∀ n, P17979688990469160940.a n = A103451 n

theorem P17979688990469160940.correct : P17979688990469160940.Spec := by
  intro n
  simp only [A103451]

end A103451

/-! ## A103451.P6868441574138177220

`Δ[-T(n-1,k)]²` with `a(0)=0, a(1)=1`
-/

namespace A103451.P6868441574138177220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  -SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A103451.P6868441574138177220

namespace A103451

/-- `Δ[-T(n-1,k)]²` -/
def P6868441574138177220.Spec : Prop :=
  ∀ n, P6868441574138177220.a n = A103451 n

end A103451

/-! ## A103451.P17811527045658333957

`Δ[T(n-1,k)²]²` with `a(0)=0, a(1)=1`
-/

namespace A103451.P17811527045658333957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A103451.P17811527045658333957

namespace A103451

/-- `Δ[T(n-1,k)²]²` -/
def P17811527045658333957.Spec : Prop :=
  ∀ n, P17811527045658333957.a n = A103451 n

end A103451

/-! ## A103451.P3014754368525842648

`dr(Δ[floor(T(n-1,k))])` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103451.P3014754368525842648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A103451.P3014754368525842648

namespace A103451

/-- `dr(Δ[floor(T(n-1,k))])` -/
def P3014754368525842648.Spec : Prop :=
  ∀ n, (P3014754368525842648.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P1949220406352097509

`Δ[row(n)]^col(n)`
-/

namespace A103451.P1949220406352097509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ SequenceMachineLib.triCol n

end

end A103451.P1949220406352097509

namespace A103451

/-- `Δ[row(n)]^col(n)` -/
def P1949220406352097509.Spec : Prop :=
  ∀ n, P1949220406352097509.a n = A103451 n

end A103451

/-! ## A103451.P16055843394849740034

`abs(Δ[char[∑[1+n]]])`
-/

namespace A103451.P16055843394849740034
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A103451.P16055843394849740034

namespace A103451

/-- `abs(Δ[char[∑[1+n]]])` -/
def P16055843394849740034.Spec : Prop :=
  ∀ n, P16055843394849740034.a n = A103451 n

end A103451

/-! ## A103451.P7117707732031310654

`dr(Δ[char[∑[n+1]]])`
-/

namespace A103451.P7117707732031310654
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A103451.P7117707732031310654

namespace A103451

/-- `dr(Δ[char[∑[n+1]]])` -/
def P7117707732031310654.Spec : Prop :=
  ∀ n, (P7117707732031310654.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P3645478776911231522

`char[eq[1, 1+T(n-2,k-1)]]` with `a(0)=1`
-/

namespace A103451.P3645478776911231522
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  1 + SequenceMachineLib.triUp2Left f3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A103451.P3645478776911231522

namespace A103451

/-- `char[eq[1, 1+T(n-2,k-1)]]` -/
def P3645478776911231522.Spec : Prop :=
  ∀ n, (P3645478776911231522.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P15714103596761171223

`char[eq[1, T(n-1,k)+T(n-1,k-1)]]` with `a(0)=1`
-/

namespace A103451.P15714103596761171223
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  SequenceMachineLib.triUp f3 n + SequenceMachineLib.triUpLeft f3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A103451.P15714103596761171223

namespace A103451

/-- `char[eq[1, T(n-1,k)+T(n-1,k-1)]]` -/
def P15714103596761171223.Spec : Prop :=
  ∀ n, (P15714103596761171223.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P9652327007745948974

`Δ[char[C(n+2, 2)]]²`
-/

namespace A103451.P9652327007745948974
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A103451.P9652327007745948974

namespace A103451

/-- `Δ[char[C(n+2, 2)]]²` -/
def P9652327007745948974.Spec : Prop :=
  ∀ n, P9652327007745948974.a n = A103451 n

end A103451

/-! ## A103451.P16400657704667612706

`and(1, Δ[char[∑[n+1]]])`
-/

namespace A103451.P16400657704667612706
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A103451.P16400657704667612706

namespace A103451

/-- `and(1, Δ[char[∑[n+1]]])` -/
def P16400657704667612706.Spec : Prop :=
  ∀ n, P16400657704667612706.a n = A103451 n

end A103451

/-! ## A103451.P1076855882716142996

`char[∑[gcd(floor(n/2), n)]]`
-/

namespace A103451.P1076855882716142996
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n : ℚ) / 2⌋ (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A103451.P1076855882716142996

namespace A103451

/-- `char[∑[gcd(floor(n/2), n)]]` -/
def P1076855882716142996.Spec : Prop :=
  ∀ n, (P1076855882716142996.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P12060892763602168546

`∑{d}[Δ[char[∑[n+1]]], #]`
-/

namespace A103451.P12060892763602168546
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A103451.P12060892763602168546

namespace A103451

/-- `∑{d}[Δ[char[∑[n+1]]], #]` -/
def P12060892763602168546.Spec : Prop :=
  ∀ n, (P12060892763602168546.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P375829383109079725

`∑{digits}[Δ[char[∑[n+1]]], #]`
-/

namespace A103451.P375829383109079725
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A103451.P375829383109079725

namespace A103451

/-- `∑{digits}[Δ[char[∑[n+1]]], #]` -/
def P375829383109079725.Spec : Prop :=
  ∀ n, (P375829383109079725.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P361916981241478499

`∏{digits}[Δ[char[∑[n+1]]], #]`
-/

namespace A103451.P361916981241478499
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod

end

end A103451.P361916981241478499

namespace A103451

/-- `∏{digits}[Δ[char[∑[n+1]]], #]` -/
def P361916981241478499.Spec : Prop :=
  ∀ n, (P361916981241478499.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P2034061719038011661

`char[∪[∑[n+2], ∑[n]]]`
-/

namespace A103451.P2034061719038011661
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f4 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A103451.P2034061719038011661

namespace A103451

/-- `char[∪[∑[n+2], ∑[n]]]` -/
def P2034061719038011661.Spec : Prop :=
  ∀ n, (P2034061719038011661.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P9682568072105669768

`acos(cos(Δ[char[∑[n+1]]]))`
-/

namespace A103451.P9682568072105669768
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ))

end

end A103451.P9682568072105669768

namespace A103451

/-- `acos(cos(Δ[char[∑[n+1]]]))` -/
def P9682568072105669768.Spec : Prop :=
  ∀ n, P9682568072105669768.a n = (A103451 n : ℝ)

end A103451

/-! ## A103451.P10963398375482216237

`(T(n-1,k-1)+T(n-1,k))*(1-T(n-2,k-1))` with `a(0)=1`
-/

namespace A103451.P10963398375482216237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) * (1 - SequenceMachineLib.triUp2Left a n)

end

end A103451.P10963398375482216237

namespace A103451

/-- `(T(n-1,k-1)+T(n-1,k))*(1-T(n-2,k-1))` -/
def P10963398375482216237.Spec : Prop :=
  ∀ n, P10963398375482216237.a n = A103451 n

end A103451

/-! ## A103451.P5227869142283826497

`C(col(n), row(n))^col(n)`
-/

namespace A103451.P5227869142283826497
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) ^ SequenceMachineLib.triCol n

end

end A103451.P5227869142283826497

namespace A103451

/-- `C(col(n), row(n))^col(n)` -/
def P5227869142283826497.Spec : Prop :=
  ∀ n, (P5227869142283826497.a n : ℤ) = A103451 n

end A103451

/-! ## A103451.P14287756755341880100

`C(gcd(col(n), row(n)), row(n))`
-/

namespace A103451.P14287756755341880100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)) (SequenceMachineLib.triRow n)

end

end A103451.P14287756755341880100

namespace A103451

/-- `C(gcd(col(n), row(n)), row(n))` -/
def P14287756755341880100.Spec : Prop :=
  ∀ n, (P14287756755341880100.a n : ℤ) = A103451 n

end A103451

/-!
# A103452: Inverse of number triangle A103451.

The programs for A103452, the canonical program `A103452.P3230523001495895955` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103452 has offset 0).

The definition of A103452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103452.P3230523001495895955

`Δ[abs(T(n-1,k))]` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103452

/-- `Δ[abs(T(n-1,k))]` -/
def P3230523001495895955.Spec : Prop :=
  ∀ n, P3230523001495895955.a n = A103452 n

theorem P3230523001495895955.correct : P3230523001495895955.Spec := by
  intro n
  simp only [A103452]

end A103452

/-! ## A103452.P14205415001053054044

`Δ[T(n-1,k)²]` with `a(0)=0, a(1)=1`
-/

namespace A103452.P14205415001053054044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P14205415001053054044

namespace A103452

/-- `Δ[T(n-1,k)²]` -/
def P14205415001053054044.Spec : Prop :=
  ∀ n, P14205415001053054044.a n = A103452 n

end A103452

/-! ## A103452.P4965115530535304262

`Δ[sqrt(T(n-1,k))]` with `a(0)=0, a(1)=1`
-/

namespace A103452.P4965115530535304262
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103452.P4965115530535304262

namespace A103452

/-- `Δ[sqrt(T(n-1,k))]` -/
def P4965115530535304262.Spec : Prop :=
  ∀ n, P4965115530535304262.a n = (A103452 n : ℝ)

end A103452

/-! ## A103452.P15054672299160503713

`Δ[T(n-1,k)!]` with `a(0)=1, a(1)=2`
-/

namespace A103452.P15054672299160503713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  Nat.factorial (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P15054672299160503713

namespace A103452

/-- `Δ[T(n-1,k)!]` -/
def P15054672299160503713.Spec : Prop :=
  ∀ n, P15054672299160503713.a n = A103452 n

end A103452

/-! ## A103452.P2776933046595479221

`Δ[dr(T(n-1,k))]` with `a(0)=0, a(1)=1`
-/

namespace A103452.P2776933046595479221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.triUp f1 n : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P2776933046595479221

namespace A103452

/-- `Δ[dr(T(n-1,k))]` -/
def P2776933046595479221.Spec : Prop :=
  ∀ n, P2776933046595479221.a n = A103452 n

end A103452

/-! ## A103452.P9603377944423062352

`Δ[floor(T(n-1,k))]` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103452.P9603377944423062352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P9603377944423062352

namespace A103452

/-- `Δ[floor(T(n-1,k))]` -/
def P9603377944423062352.Spec : Prop :=
  ∀ n, P9603377944423062352.a n = A103452 n

/-- Found by the tactic `unfold`. -/
theorem P9603377944423062352.correct : P9603377944423062352.Spec := by
  intro n
  simp only [A103452, Nat.add_sub_cancel, A103452.P9603377944423062352.f1, A103452.P9603377944423062352.a, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a, SequenceMachineLib.memo_apply]

end A103452

/-! ## A103452.P12480854624011490618

`Δ[ceil(T(n-1,k))]` with `a(0)=0, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A103452.P12480854624011490618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P12480854624011490618

namespace A103452

/-- `Δ[ceil(T(n-1,k))]` -/
def P12480854624011490618.Spec : Prop :=
  ∀ n, P12480854624011490618.a n = A103452 n

/-- Found by the tactic `unfold`. -/
theorem P12480854624011490618.correct : P12480854624011490618.Spec := by
  intro n
  simp only [A103452, Nat.add_sub_cancel, A103452.P12480854624011490618.f1, A103452.P12480854624011490618.a, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a, SequenceMachineLib.memo_apply]

end A103452

/-! ## A103452.P6955978039701165821

`Δ[round(T(n-1,k))]` with `a(0)=0, a(1)=1`

`round` is left out, it is the identity on integers.
-/

namespace A103452.P6955978039701165821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P6955978039701165821

namespace A103452

/-- `Δ[round(T(n-1,k))]` -/
def P6955978039701165821.Spec : Prop :=
  ∀ n, P6955978039701165821.a n = A103452 n

/-- Found by the tactic `unfold`. -/
theorem P6955978039701165821.correct : P6955978039701165821.Spec := by
  intro n
  simp only [A103452, Nat.add_sub_cancel, A103452.P6955978039701165821.f1, A103452.P6955978039701165821.a, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a, SequenceMachineLib.memo_apply]

end A103452

/-! ## A103452.P10080700723599226345

`Δ[char[∑[n+1]]]`
-/

namespace A103452.P10080700723599226345
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P10080700723599226345

namespace A103452

/-- `Δ[char[∑[n+1]]]` -/
def P10080700723599226345.Spec : Prop :=
  ∀ n, P10080700723599226345.a n = A103452 n

end A103452

/-! ## A103452.P14270710742039602360

`-Δ[gcd(col(n), T(n-1,k-1))]` with `a(0)=1`
-/

namespace A103452.P14270710742039602360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triCol n) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A103452.P14270710742039602360

namespace A103452

/-- `-Δ[gcd(col(n), T(n-1,k-1))]` -/
def P14270710742039602360.Spec : Prop :=
  ∀ n, P14270710742039602360.a n = A103452 n

end A103452

/-! ## A103452.P107963040419123312

`T(n-1,k-1)-a(n-1)` with `a(0)=1, a(1)=-1, a(2)=1`
-/

namespace A103452.P107963040419123312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - a (n - 1)

end

end A103452.P107963040419123312

namespace A103452

/-- `T(n-1,k-1)-a(n-1)` -/
def P107963040419123312.Spec : Prop :=
  ∀ n, P107963040419123312.a n = A103452 n

end A103452

/-! ## A103452.P7487690268601982798

`Δ[char[a(n-1)+n+1]]` with `a(0)=1`
-/

namespace A103452.P7487690268601982798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A103452.P7487690268601982798

namespace A103452

/-- `Δ[char[a(n-1)+n+1]]` -/
def P7487690268601982798.Spec : Prop :=
  ∀ n, P7487690268601982798.a n = A103452 n

end A103452

/-! ## A103452.P3052127794807362185

`T(n-1,k-1)-T(T(n-1,k-1)*T(n-1,k-1), T(n-1,k-1)+col(n))` with `a(0)=1`
-/

namespace A103452.P3052127794807362185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n : ℤ))

end

end A103452.P3052127794807362185

namespace A103452

/-- `T(n-1,k-1)-T(T(n-1,k-1)*T(n-1,k-1), T(n-1,k-1)+col(n))` -/
def P3052127794807362185.Spec : Prop :=
  ∀ n, P3052127794807362185.a n = A103452 n

end A103452

/-! ## A103452.P1000856593533943412

`(1-T(n-2,k-1))*(T(n-1,k-1)-(T(n-2,k-1)+T(n-1,k)*T(n-1,k)))` with `a(0)=1`
-/

namespace A103452.P1000856593533943412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp a n * SequenceMachineLib.triUp a n))

end

end A103452.P1000856593533943412

namespace A103452

/-- `(1-T(n-2,k-1))*(T(n-1,k-1)-(T(n-2,k-1)+T(n-1,k)*T(n-1,k)))` -/
def P1000856593533943412.Spec : Prop :=
  ∀ n, P1000856593533943412.a n = A103452 n

end A103452

/-! ## A103452.P13105105208398378229

`(1-T(n-2,k-1)*T(n-2,k-1))*(T(n-1,k-1)-T(n-1,k)*T(n-1,k))` with `a(0)=1`
-/

namespace A103452.P13105105208398378229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUp2Left a n * SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n * SequenceMachineLib.triUp a n)

end

end A103452.P13105105208398378229

namespace A103452

/-- `(1-T(n-2,k-1)*T(n-2,k-1))*(T(n-1,k-1)-T(n-1,k)*T(n-1,k))` -/
def P13105105208398378229.Spec : Prop :=
  ∀ n, P13105105208398378229.a n = A103452 n

end A103452

/-! ## A103452.P11627892924918655229

`T(n-1,k-1)-T(col(n), T(T(n-1,k-1), T(T(n-1,k+1), col(n))))` with `a(0)=1`
-/

namespace A103452.P11627892924918655229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triCol n : ℤ)))

end

end A103452.P11627892924918655229

namespace A103452

/-- `T(n-1,k-1)-T(col(n), T(T(n-1,k-1), T(T(n-1,k+1), col(n))))` -/
def P11627892924918655229.Spec : Prop :=
  ∀ n, P11627892924918655229.a n = A103452 n

end A103452

/-! ## A103452.P571863192992297894

`T(n-1,k-1)*T(n-1,k-1)-T(T(n-1,k-1)-2*T(n-1,k-1), col(n))` with `a(0)=1`
-/

namespace A103452.P571863192992297894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n - 2 * SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triCol n : ℤ)

end

end A103452.P571863192992297894

namespace A103452

/-- `T(n-1,k-1)*T(n-1,k-1)-T(T(n-1,k-1)-2*T(n-1,k-1), col(n))` -/
def P571863192992297894.Spec : Prop :=
  ∀ n, P571863192992297894.a n = A103452 n

end A103452

/-! ## A103452.P17286179084583604228

`T(n-1,k-1)-T(T(1, T(n-1,k-1)+2), T(n-1,k-1)+col(n))` with `a(0)=1`
-/

namespace A103452.P17286179084583604228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpLeft a n + 2)) (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n : ℤ))

end

end A103452.P17286179084583604228

namespace A103452

/-- `T(n-1,k-1)-T(T(1, T(n-1,k-1)+2), T(n-1,k-1)+col(n))` -/
def P17286179084583604228.Spec : Prop :=
  ∀ n, P17286179084583604228.a n = A103452 n

end A103452

/-! ## A103452.P3965825738994887714

`T(T(n-1,k), T(n-1,k-1)-1)-T(T(n-1,k-1)-col(n), T(n-1,k-1))` with `a(0)=1`
-/

namespace A103452.P3965825738994887714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n - 1) - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triCol n : ℤ)) (SequenceMachineLib.triUpLeft a n)

end

end A103452.P3965825738994887714

namespace A103452

/-- `T(T(n-1,k), T(n-1,k-1)-1)-T(T(n-1,k-1)-col(n), T(n-1,k-1))` -/
def P3965825738994887714.Spec : Prop :=
  ∀ n, P3965825738994887714.a n = A103452 n

end A103452

/-! ## A103452.P669166682572031970

`T(n-1,k-1)-T(col(n), T(T(n-1,k-1), T(T(n-1,k-1)-col(n), T(n-1,k-1))))` with `a(0)=1`
-/

namespace A103452.P669166682572031970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triCol n : ℤ)) (SequenceMachineLib.triUpLeft a n)))

end

end A103452.P669166682572031970

namespace A103452

/-- `T(n-1,k-1)-T(col(n), T(T(n-1,k-1), T(T(n-1,k-1)-col(n), T(n-1,k-1))))` -/
def P669166682572031970.Spec : Prop :=
  ∀ n, P669166682572031970.a n = A103452 n

end A103452

/-!
# A103453: a(n) = 0^n + 3^n - 1.

The programs for A103453, the canonical program `A103453.P259737519639379403` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103453 has offset 0).

The definition of A103453 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `0^n+3^n-1` (program `A103453.P259737519639379403`, by `A103453.P259737519639379403.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103453.P12873519465806168230

`ogf((1-2x+3x^2)/(1-4x+3x^2))`
-/

namespace A103453.P12873519465806168230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -4, 3] n

end

end A103453.P12873519465806168230

namespace A103453

/-- `ogf((1-2x+3x^2)/(1-4x+3x^2))` -/
def P12873519465806168230.Spec : Prop :=
  ∀ n, P12873519465806168230.a n = A103453 n

/-- Found by the tactic `generating_function`. -/
theorem P12873519465806168230.correct : P12873519465806168230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103453, Nat.add_sub_cancel, A103453.P12873519465806168230.a, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103453

/-! ## A103453.P259737519639379403

`0^n+3^n-1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103453

/-- `0^n+3^n-1` -/
def P259737519639379403.Spec : Prop :=
  ∀ n, P259737519639379403.a n = A103453 n

theorem P259737519639379403.correct : P259737519639379403.Spec := by
  intro n
  simp only [A103453]

end A103453

/-! ## A103453.P2788154589328785918

`∑{#}[n, A103452(C(n+1, 2)+#)*3^#]`
-/

namespace A103453.P2788154589328785918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103452 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A103453.P2788154589328785918

namespace A103453

/-- `∑{#}[n, A103452(C(n+1, 2)+#)*3^#]` -/
def P2788154589328785918.Spec : Prop :=
  ∀ n, P2788154589328785918.a n = A103453 n

end A103453

/-! ## A103453.P110242269175698656

`floor(3^n-sin(n)²)`
-/

namespace A103453.P110242269175698656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 ^ n : ℝ) - Real.sin (n : ℝ) ^ 2⌋

end

end A103453.P110242269175698656

namespace A103453

/-- `floor(3^n-sin(n)²)` -/
def P110242269175698656.Spec : Prop :=
  ∀ n, P110242269175698656.a n = A103453 n

end A103453

/-! ## A103453.P14465678596018558352

`3^n-ceil(sin(n)²)`
-/

namespace A103453.P14465678596018558352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A103453.P14465678596018558352

namespace A103453

/-- `3^n-ceil(sin(n)²)` -/
def P14465678596018558352.Spec : Prop :=
  ∀ n, P14465678596018558352.a n = A103453 n

end A103453

/-! ## A103453.P7566306039467804343

`abs(3^n-ceil(acot(n)))`
-/

namespace A103453.P7566306039467804343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 ^ n : ℤ) - ⌈SequenceMachineLib.acot (n : ℝ)⌉|

end

end A103453.P7566306039467804343

namespace A103453

/-- `abs(3^n-ceil(acot(n)))` -/
def P7566306039467804343.Spec : Prop :=
  ∀ n, P7566306039467804343.a n = A103453 n

end A103453

/-! ## A103453.P6522339909017792944

`xor(3^n, ceil(abs(sin(n))))`
-/

namespace A103453.P6522339909017792944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (3 ^ n : ℤ) ⌈|Real.sin (n : ℝ)|⌉

end

end A103453.P6522339909017792944

namespace A103453

/-- `xor(3^n, ceil(abs(sin(n))))` -/
def P6522339909017792944.Spec : Prop :=
  ∀ n, P6522339909017792944.a n = A103453 n

end A103453

/-! ## A103453.P15935825516898610564

`xor(3^n, ceil(sin(n)²))`
-/

namespace A103453.P15935825516898610564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (3 ^ n : ℤ) ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A103453.P15935825516898610564

namespace A103453

/-- `xor(3^n, ceil(sin(n)²))` -/
def P15935825516898610564.Spec : Prop :=
  ∀ n, P15935825516898610564.a n = A103453 n

end A103453

/-! ## A103453.P5331501523594929083

`round(3^n-atan(atan(n)))`
-/

namespace A103453.P5331501523594929083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 ^ n : ℝ) - Real.arctan (Real.arctan (n : ℝ)))

end

end A103453.P5331501523594929083

namespace A103453

/-- `round(3^n-atan(atan(n)))` -/
def P5331501523594929083.Spec : Prop :=
  ∀ n, P5331501523594929083.a n = A103453 n

end A103453

/-! ## A103453.P7581301877465522622

`2+3*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A103453.P7581301877465522622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 + 3 * a (n - 1)

end

end A103453.P7581301877465522622

namespace A103453

/-- `2+3*a(n-1)` -/
def P7581301877465522622.Spec : Prop :=
  ∀ n, (P7581301877465522622.a n : ℤ) = A103453 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7581301877465522622.correct : P7581301877465522622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103453, Nat.add_sub_cancel, A103453.P7581301877465522622.a, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103453, Nat.add_sub_cancel, A103453.P7581301877465522622.a, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103453

/-! ## A103453.P12668860367795629437

`lcm(3, a(n-1))+2` with `a(0)=1, a(1)=2`
-/

namespace A103453.P12668860367795629437
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 2

end

end A103453.P12668860367795629437

namespace A103453

/-- `lcm(3, a(n-1))+2` -/
def P12668860367795629437.Spec : Prop :=
  ∀ n, (P12668860367795629437.a n : ℤ) = A103453 n

end A103453

/-! ## A103453.P13748624670022383383

`∑[3*a(n-1)]` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A103453.P13748624670022383383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 6] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103453.P13748624670022383383

namespace A103453

/-- `∑[3*a(n-1)]` -/
def P13748624670022383383.Spec : Prop :=
  ∀ n, (P13748624670022383383.a n : ℤ) = A103453 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13748624670022383383.correct : P13748624670022383383.Spec := by
  sequence_tactic Tactics.keepers_merged [A103453] [A103453.P13748624670022383383.f1, A103453.P13748624670022383383.a, A103453.P259737519639379403.a] []

end A103453

/-! ## A103453.P17540170791594718252

`xor(1, 3*floor(3^(n-1)))`
-/

namespace A103453.P17540170791594718252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (3 * ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋)

end

end A103453.P17540170791594718252

namespace A103453

/-- `xor(1, 3*floor(3^(n-1)))` -/
def P17540170791594718252.Spec : Prop :=
  ∀ n, P17540170791594718252.a n = A103453 n

end A103453

/-! ## A103453.P9037812082975653024

`3*or(1, a(n-1))-1` with `a(0)=1`
-/

namespace A103453.P9037812082975653024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * Int.lor 1 (a (n - 1)) - 1

end

end A103453.P9037812082975653024

namespace A103453

/-- `3*or(1, a(n-1))-1` -/
def P9037812082975653024.Spec : Prop :=
  ∀ n, P9037812082975653024.a n = A103453 n

end A103453

/-! ## A103453.P5552865283330415615

`record[3*a(n-1)]-1` with `a(0)=2, a(1)=1`
-/

namespace A103453.P5552865283330415615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - 1

end

end A103453.P5552865283330415615

namespace A103453

/-- `record[3*a(n-1)]-1` -/
def P5552865283330415615.Spec : Prop :=
  ∀ n, P5552865283330415615.a n = A103453 n

end A103453

/-! ## A103453.P10547629140053089715

`3^n-gcd(3, a(n-1))` with `a(0)=1`
-/

namespace A103453.P10547629140053089715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ n : ℤ) - (Int.gcd 3 (a (n - 1)) : ℤ)

end

end A103453.P10547629140053089715

namespace A103453

/-- `3^n-gcd(3, a(n-1))` -/
def P10547629140053089715.Spec : Prop :=
  ∀ n, P10547629140053089715.a n = A103453 n

end A103453

/-! ## A103453.P8686932825802644330

`5-3*(1-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A103453.P8686932825802644330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  5 - 3 * (1 - a (n - 1))

end

end A103453.P8686932825802644330

namespace A103453

/-- `5-3*(1-a(n-1))` -/
def P8686932825802644330.Spec : Prop :=
  ∀ n, P8686932825802644330.a n = A103453 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8686932825802644330.correct : P8686932825802644330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103453, Nat.add_sub_cancel, A103453.P8686932825802644330.a, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103453, Nat.add_sub_cancel, A103453.P8686932825802644330.a, A103453.P259737519639379403.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103453

/-! ## A103453.P15172227860951374275

`3^n-a(n-1)/floor(a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103453.P15172227860951374275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ n : ℚ) - a (n - 1) / (⌊a (n - 1)⌋ : ℚ)

end

end A103453.P15172227860951374275

namespace A103453

/-- `3^n-a(n-1)/floor(a(n-1))` -/
def P15172227860951374275.Spec : Prop :=
  ∀ n, P15172227860951374275.a n = (A103453 n : ℚ)

end A103453

/-! ## A103453.P13884579354097971163

`3^n-a(a(n-1)-floor(a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103453.P13884579354097971163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ n : ℤ) - a (a (n - 1) - a (n - 1)).toNat

end

end A103453.P13884579354097971163

namespace A103453

/-- `3^n-a(a(n-1)-floor(a(n-1)))` -/
def P13884579354097971163.Spec : Prop :=
  ∀ n, P13884579354097971163.a n = A103453 n

end A103453

/-!
# A103454: a(n) = 0^n + 4^n - 1.

The programs for A103454, the canonical program `A103454.P9944020970169822377` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103454 has offset 0).

The definition of A103454 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `0^n+4^n-1` (program `A103454.P9944020970169822377`, by `A103454.P9944020970169822377.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103454.P12438887315816920882

`ogf((1-2x+4x^2)/(1-5x+4x^2))`
-/

namespace A103454.P12438887315816920882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4] [1, -5, 4] n

end

end A103454.P12438887315816920882

namespace A103454

/-- `ogf((1-2x+4x^2)/(1-5x+4x^2))` -/
def P12438887315816920882.Spec : Prop :=
  ∀ n, P12438887315816920882.a n = A103454 n

/-- Found by the tactic `generating_function`. -/
theorem P12438887315816920882.correct : P12438887315816920882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103454, Nat.add_sub_cancel, A103454.P12438887315816920882.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103454

/-! ## A103454.P9944020970169822377

`0^n+4^n-1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103454

/-- `0^n+4^n-1` -/
def P9944020970169822377.Spec : Prop :=
  ∀ n, P9944020970169822377.a n = A103454 n

theorem P9944020970169822377.correct : P9944020970169822377.Spec := by
  intro n
  simp only [A103454]

end A103454

/-! ## A103454.P6809256821461305266

`5*a(n-1)-4*a(n-2)` with `a(0)=1, a(1)=3, a(2)=15`
-/

namespace A103454.P6809256821461305266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 15] fun n a =>
  5 * a (n - 1) - 4 * a (n - 2)

end

end A103454.P6809256821461305266

namespace A103454

/-- `5*a(n-1)-4*a(n-2)` -/
def P6809256821461305266.Spec : Prop :=
  ∀ n, P6809256821461305266.a n = A103454 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6809256821461305266.correct : P6809256821461305266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A103454, Nat.add_sub_cancel, A103454.P6809256821461305266.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      simp only [A103454, Nat.add_sub_cancel, A103454.P6809256821461305266.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103454

/-! ## A103454.P10391783752662588817

`∑{#}[n, A103452(C(n+1, 2)+#)*4^#]`
-/

namespace A103454.P10391783752662588817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103452 (Nat.choose (n + 1) 2 + k) * (4 ^ k : ℤ)

end

end A103454.P10391783752662588817

namespace A103454

/-- `∑{#}[n, A103452(C(n+1, 2)+#)*4^#]` -/
def P10391783752662588817.Spec : Prop :=
  ∀ n, P10391783752662588817.a n = A103454 n

end A103454

/-! ## A103454.P11664647977406722957

`lcm(2, 4^n)-1`
-/

namespace A103454.P11664647977406722957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (4 ^ n) : ℤ) - 1

end

end A103454.P11664647977406722957

namespace A103454

/-- `lcm(2, 4^n)-1` -/
def P11664647977406722957.Spec : Prop :=
  ∀ n, P11664647977406722957.a n = A103454 n

end A103454

/-! ## A103454.P5747391613257525212

`or(1, 4^n-1)`
-/

namespace A103454.P5747391613257525212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((4 ^ n : ℤ) - 1)

end

end A103454.P5747391613257525212

namespace A103454

/-- `or(1, 4^n-1)` -/
def P5747391613257525212.Spec : Prop :=
  ∀ n, P5747391613257525212.a n = A103454 n

end A103454

/-! ## A103454.P1570434255863114526

`abs(or(1, -4^n))`
-/

namespace A103454.P1570434255863114526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(4 ^ n : ℤ))|

end

end A103454.P1570434255863114526

namespace A103454

/-- `abs(or(1, -4^n))` -/
def P1570434255863114526.Spec : Prop :=
  ∀ n, P1570434255863114526.a n = A103454 n

end A103454

/-! ## A103454.P4534467416153647897

`-or(1, -4^n)`
-/

namespace A103454.P4534467416153647897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(4 ^ n : ℤ))

end

end A103454.P4534467416153647897

namespace A103454

/-- `-or(1, -4^n)` -/
def P4534467416153647897.Spec : Prop :=
  ∀ n, P4534467416153647897.a n = A103454 n

end A103454

/-! ## A103454.P5193675217026906852

`3+4*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A103454.P5193675217026906852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 + 4 * a (n - 1)

end

end A103454.P5193675217026906852

namespace A103454

/-- `3+4*a(n-1)` -/
def P5193675217026906852.Spec : Prop :=
  ∀ n, (P5193675217026906852.a n : ℤ) = A103454 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5193675217026906852.correct : P5193675217026906852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103454, Nat.add_sub_cancel, A103454.P5193675217026906852.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103454, Nat.add_sub_cancel, A103454.P5193675217026906852.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103454

/-! ## A103454.P18063964665663981990

`xor(3, 4*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A103454.P18063964665663981990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.xor 3 (4 * a (n - 1))

end

end A103454.P18063964665663981990

namespace A103454

/-- `xor(3, 4*a(n-1))` -/
def P18063964665663981990.Spec : Prop :=
  ∀ n, (P18063964665663981990.a n : ℤ) = A103454 n

end A103454

/-! ## A103454.P714212632973525187

`∑[4*a(n-1)]` with `a(0)=1, a(1)=2, a(2)=12`
-/

namespace A103454.P714212632973525187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 12] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103454.P714212632973525187

namespace A103454

/-- `∑[4*a(n-1)]` -/
def P714212632973525187.Spec : Prop :=
  ∀ n, (P714212632973525187.a n : ℤ) = A103454 n

/-- Found by the tactic `keepers_merged`. -/
theorem P714212632973525187.correct : P714212632973525187.Spec := by
  sequence_tactic Tactics.keepers_merged [A103454] [A103454.P714212632973525187.f1, A103454.P714212632973525187.a, A103454.P9944020970169822377.a] []

end A103454

/-! ## A103454.P4274582309929861381

`record[4*a(n-1)]-1` with `a(0)=2, a(1)=1`
-/

namespace A103454.P4274582309929861381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - 1

end

end A103454.P4274582309929861381

namespace A103454

/-- `record[4*a(n-1)]-1` -/
def P4274582309929861381.Spec : Prop :=
  ∀ n, P4274582309929861381.a n = A103454 n

end A103454

/-! ## A103454.P154498899456467433

`4^n-gcd(2, a(n-1))` with `a(0)=1`
-/

namespace A103454.P154498899456467433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (4 ^ n : ℤ) - (Int.gcd 2 (a (n - 1)) : ℤ)

end

end A103454.P154498899456467433

namespace A103454

/-- `4^n-gcd(2, a(n-1))` -/
def P154498899456467433.Spec : Prop :=
  ∀ n, P154498899456467433.a n = A103454 n

end A103454

/-! ## A103454.P12280663025866173698

`4^and(n, a(n-1))-1` with `a(0)=1`
-/

namespace A103454.P12280663025866173698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 : ℚ) ^ (Int.land (n : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℤ) - 1

end

end A103454.P12280663025866173698

namespace A103454

/-- `4^and(n, a(n-1))-1` -/
def P12280663025866173698.Spec : Prop :=
  ∀ n, P12280663025866173698.a n = (A103454 n : ℚ)

end A103454

/-! ## A103454.P10829350614129729067

`7-4*(1-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A103454.P10829350614129729067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  7 - 4 * (1 - a (n - 1))

end

end A103454.P10829350614129729067

namespace A103454

/-- `7-4*(1-a(n-1))` -/
def P10829350614129729067.Spec : Prop :=
  ∀ n, P10829350614129729067.a n = A103454 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10829350614129729067.correct : P10829350614129729067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103454, Nat.add_sub_cancel, A103454.P10829350614129729067.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103454, Nat.add_sub_cancel, A103454.P10829350614129729067.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103454

/-! ## A103454.P3914451340140268306

`a(n-1)/(1/2)²+3` with `a(0)=1, a(1)=3`
-/

namespace A103454.P3914451340140268306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 3

end

end A103454.P3914451340140268306

namespace A103454

/-- `a(n-1)/(1/2)²+3` -/
def P3914451340140268306.Spec : Prop :=
  ∀ n, P3914451340140268306.a n = (A103454 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3914451340140268306.correct : P3914451340140268306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103454, Nat.add_sub_cancel, A103454.P3914451340140268306.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103454, Nat.add_sub_cancel, A103454.P3914451340140268306.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103454

/-! ## A103454.P4046628334796055550

`3-a(n-1)/(3/4-1)` with `a(0)=1, a(1)=3`
-/

namespace A103454.P4046628334796055550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A103454.P4046628334796055550

namespace A103454

/-- `3-a(n-1)/(3/4-1)` -/
def P4046628334796055550.Spec : Prop :=
  ∀ n, P4046628334796055550.a n = (A103454 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4046628334796055550.correct : P4046628334796055550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103454, Nat.add_sub_cancel, A103454.P4046628334796055550.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103454, Nat.add_sub_cancel, A103454.P4046628334796055550.a, A103454.P9944020970169822377.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103454

/-! ## A103454.P3881654864372691655

`4^n-a(a(n-1)-floor(a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103454.P3881654864372691655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (4 ^ n : ℤ) - a (a (n - 1) - a (n - 1)).toNat

end

end A103454.P3881654864372691655

namespace A103454

/-- `4^n-a(a(n-1)-floor(a(n-1)))` -/
def P3881654864372691655.Spec : Prop :=
  ∀ n, P3881654864372691655.a n = A103454 n

end A103454

/-! ## A103454.P12482684716044360283

`record[A277936(n)]`
-/

namespace A103454.P12482684716044360283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277936 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103454.P12482684716044360283

namespace A103454

/-- `record[A277936(n)]` -/
def P12482684716044360283.Spec : Prop :=
  ∀ n, P12482684716044360283.a n = A103454 n

end A103454

/-! ## A103454.P45564234563324331

`record[A282124(n)]`
-/

namespace A103454.P45564234563324331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103454.P45564234563324331

namespace A103454

/-- `record[A282124(n)]` -/
def P45564234563324331.Spec : Prop :=
  ∀ n, P45564234563324331.a n = A103454 n

end A103454

/-!
# A103455: a(n) = 0^n + 5^n - 1.

The programs for A103455, the canonical program `A103455.P10477490954289158756` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103455 has offset 0).

The definition of A103455 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `0^n+5^n-1` (program `A103455.P10477490954289158756`, by `A103455.P10477490954289158756.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103455.P12152446654201658939

`ogf((1-2x+5x^2)/(1-6x+5x^2))`
-/

namespace A103455.P12152446654201658939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 5] [1, -6, 5] n

end

end A103455.P12152446654201658939

namespace A103455

/-- `ogf((1-2x+5x^2)/(1-6x+5x^2))` -/
def P12152446654201658939.Spec : Prop :=
  ∀ n, P12152446654201658939.a n = A103455 n

/-- Found by the tactic `generating_function`. -/
theorem P12152446654201658939.correct : P12152446654201658939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103455, Nat.add_sub_cancel, A103455.P12152446654201658939.a, A103455.P10477490954289158756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103455

/-! ## A103455.P10477490954289158756

`0^n+5^n-1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103455

/-- `0^n+5^n-1` -/
def P10477490954289158756.Spec : Prop :=
  ∀ n, P10477490954289158756.a n = A103455 n

theorem P10477490954289158756.correct : P10477490954289158756.Spec := by
  intro n
  simp only [A103455]

end A103455

/-! ## A103455.P7139555462301099493

`∑{#}[n, A103452(C(n+1, 2)+#)*5^#]`
-/

namespace A103455.P7139555462301099493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103452 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ)

end

end A103455.P7139555462301099493

namespace A103455

/-- `∑{#}[n, A103452(C(n+1, 2)+#)*5^#]` -/
def P7139555462301099493.Spec : Prop :=
  ∀ n, P7139555462301099493.a n = A103455 n

end A103455

/-! ## A103455.P18076015853810655565

`abs(5^n-ceil(acot(n)))`
-/

namespace A103455.P18076015853810655565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 ^ n : ℤ) - ⌈SequenceMachineLib.acot (n : ℝ)⌉|

end

end A103455.P18076015853810655565

namespace A103455

/-- `abs(5^n-ceil(acot(n)))` -/
def P18076015853810655565.Spec : Prop :=
  ∀ n, P18076015853810655565.a n = A103455 n

end A103455

/-! ## A103455.P15244708614387469108

`xor(5^n, ceil(abs(sin(n))))`
-/

namespace A103455.P15244708614387469108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (5 ^ n : ℤ) ⌈|Real.sin (n : ℝ)|⌉

end

end A103455.P15244708614387469108

namespace A103455

/-- `xor(5^n, ceil(abs(sin(n))))` -/
def P15244708614387469108.Spec : Prop :=
  ∀ n, P15244708614387469108.a n = A103455 n

end A103455

/-! ## A103455.P1138361274023048894

`xor(5^n, ceil(sin(n)²))`
-/

namespace A103455.P1138361274023048894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (5 ^ n : ℤ) ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A103455.P1138361274023048894

namespace A103455

/-- `xor(5^n, ceil(sin(n)²))` -/
def P1138361274023048894.Spec : Prop :=
  ∀ n, P1138361274023048894.a n = A103455 n

end A103455

/-! ## A103455.P8230612770980832952

`xor(5^n, floor(atan(n+1)))`
-/

namespace A103455.P8230612770980832952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (5 ^ n : ℤ) ⌊Real.arctan (n + 1 : ℝ)⌋

end

end A103455.P8230612770980832952

namespace A103455

/-- `xor(5^n, floor(atan(n+1)))` -/
def P8230612770980832952.Spec : Prop :=
  ∀ n, P8230612770980832952.a n = A103455 n

end A103455

/-! ## A103455.P3104065486398205338

`5*a(n-1)+4` with `a(0)=1, a(1)=4`
-/

namespace A103455.P3104065486398205338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  5 * a (n - 1) + 4

end

end A103455.P3104065486398205338

namespace A103455

/-- `5*a(n-1)+4` -/
def P3104065486398205338.Spec : Prop :=
  ∀ n, (P3104065486398205338.a n : ℤ) = A103455 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3104065486398205338.correct : P3104065486398205338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103455, Nat.add_sub_cancel, A103455.P3104065486398205338.a, A103455.P10477490954289158756.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103455, Nat.add_sub_cancel, A103455.P3104065486398205338.a, A103455.P10477490954289158756.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103455

/-! ## A103455.P4270815266042013591

`lcm(5, a(n-1))+4` with `a(0)=1, a(1)=4`
-/

namespace A103455.P4270815266042013591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 4

end

end A103455.P4270815266042013591

namespace A103455

/-- `lcm(5, a(n-1))+4` -/
def P4270815266042013591.Spec : Prop :=
  ∀ n, (P4270815266042013591.a n : ℤ) = A103455 n

end A103455

/-! ## A103455.P10170004445143997038

`∑[5*a(n-1)]` with `a(0)=1, a(1)=3, a(2)=20`
-/

namespace A103455.P10170004445143997038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 20] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103455.P10170004445143997038

namespace A103455

/-- `∑[5*a(n-1)]` -/
def P10170004445143997038.Spec : Prop :=
  ∀ n, (P10170004445143997038.a n : ℤ) = A103455 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10170004445143997038.correct : P10170004445143997038.Spec := by
  sequence_tactic Tactics.keepers_merged [A103455] [A103455.P10170004445143997038.f1, A103455.P10170004445143997038.a, A103455.P10477490954289158756.a] []

end A103455

/-! ## A103455.P4269411106793381959

`xor(1, 5*floor(5^(n-1)))`
-/

namespace A103455.P4269411106793381959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (5 * ⌊(5 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋)

end

end A103455.P4269411106793381959

namespace A103455

/-- `xor(1, 5*floor(5^(n-1)))` -/
def P4269411106793381959.Spec : Prop :=
  ∀ n, P4269411106793381959.a n = A103455 n

end A103455

/-! ## A103455.P13121413816964493254

`5*or(1, a(n-1))-1` with `a(0)=1`
-/

namespace A103455.P13121413816964493254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * Int.lor 1 (a (n - 1)) - 1

end

end A103455.P13121413816964493254

namespace A103455

/-- `5*or(1, a(n-1))-1` -/
def P13121413816964493254.Spec : Prop :=
  ∀ n, P13121413816964493254.a n = A103455 n

end A103455

/-! ## A103455.P4900019330377537401

`record[5*a(n-1)]-1` with `a(0)=2, a(1)=1`
-/

namespace A103455.P4900019330377537401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - 1

end

end A103455.P4900019330377537401

namespace A103455

/-- `record[5*a(n-1)]-1` -/
def P4900019330377537401.Spec : Prop :=
  ∀ n, P4900019330377537401.a n = A103455 n

end A103455

/-! ## A103455.P3283179074156207153

`5^n-gcd(5, a(n-1))` with `a(0)=1`
-/

namespace A103455.P3283179074156207153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (5 ^ n : ℤ) - (Int.gcd 5 (a (n - 1)) : ℤ)

end

end A103455.P3283179074156207153

namespace A103455

/-- `5^n-gcd(5, a(n-1))` -/
def P3283179074156207153.Spec : Prop :=
  ∀ n, P3283179074156207153.a n = A103455 n

end A103455

/-! ## A103455.P4189585584615225720

`5^n-a(a(n-1)-floor(a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A103455.P4189585584615225720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (5 ^ n : ℤ) - a (a (n - 1) - a (n - 1)).toNat

end

end A103455.P4189585584615225720

namespace A103455

/-- `5^n-a(a(n-1)-floor(a(n-1)))` -/
def P4189585584615225720.Spec : Prop :=
  ∀ n, P4189585584615225720.a n = A103455 n

end A103455

/-! ## A103455.P7109999546901435731

`∏{d}[n, A019323(#)]`
-/

namespace A103455.P7109999546901435731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A019323 d

end

end A103455.P7109999546901435731

namespace A103455

/-- `∏{d}[n, A019323(#)]` -/
def P7109999546901435731.Spec : Prop :=
  ∀ n, P7109999546901435731.a n = A103455 n

end A103455

/-! ## A103455.P16906387571441589109

`A048330(A008574(n))`
-/

namespace A103455.P16906387571441589109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048330 (A008574 n).toNat

end

end A103455.P16906387571441589109

namespace A103455

/-- `A048330(A008574(n))` -/
def P16906387571441589109.Spec : Prop :=
  ∀ n, P16906387571441589109.a n = A103455 n

end A103455

/-! ## A103455.P13324621291756350302

`max(A001792(n), A024049(n))`
-/

namespace A103455.P13324621291756350302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A001792 n) (A024049 n)

end

end A103455.P13324621291756350302

namespace A103455

/-- `max(A001792(n), A024049(n))` -/
def P13324621291756350302.Spec : Prop :=
  ∀ n, P13324621291756350302.a n = A103455 n

end A103455

/-! ## A103455.P11027658039658653947

`max(A024049(n), A034478(n))`
-/

namespace A103455.P11027658039658653947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A024049 n) (A034478 n)

end

end A103455.P11027658039658653947

namespace A103455

/-- `max(A024049(n), A034478(n))` -/
def P11027658039658653947.Spec : Prop :=
  ∀ n, P11027658039658653947.a n = A103455 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11027658039658653947.correct : P11027658039658653947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103455] [A103455.P11027658039658653947.a, A103455.P10477490954289158756.a] [A024049, A024049.P18010332611898517157.a, A034478, A034478.P14299507060647208907.a]

end A103455

/-! ## A103455.P1078817374104587034

`max(A024049(n), A097162(n))`
-/

namespace A103455.P1078817374104587034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A024049 n) (A097162 n)

end

end A103455.P1078817374104587034

namespace A103455

/-- `max(A024049(n), A097162(n))` -/
def P1078817374104587034.Spec : Prop :=
  ∀ n, P1078817374104587034.a n = A103455 n

end A103455

/-!
# A103456: a(n) = 0^n + 10^n - 1.

The programs for A103456, the canonical program `A103456.P11252445265459271757` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103456 has offset 0).

The definition of A103456 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `0^n+10^n-1` (program `A103456.P11252445265459271757`, by `A103456.P11252445265459271757.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103456.P14255899543810160506

`ogf((1-2x+10x^2)/(1-11x+10x^2))`
-/

namespace A103456.P14255899543810160506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 10] [1, -11, 10] n

end

end A103456.P14255899543810160506

namespace A103456

/-- `ogf((1-2x+10x^2)/(1-11x+10x^2))` -/
def P14255899543810160506.Spec : Prop :=
  ∀ n, P14255899543810160506.a n = A103456 n

/-- Found by the tactic `generating_function`. -/
theorem P14255899543810160506.correct : P14255899543810160506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103456, Nat.add_sub_cancel, A103456.P14255899543810160506.a, A103456.P11252445265459271757.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103456

/-! ## A103456.P11252445265459271757

`0^n+10^n-1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103456

/-- `0^n+10^n-1` -/
def P11252445265459271757.Spec : Prop :=
  ∀ n, P11252445265459271757.a n = A103456 n

theorem P11252445265459271757.correct : P11252445265459271757.Spec := by
  intro n
  simp only [A103456]

end A103456

/-! ## A103456.P1123215775571280118

`∑{#}[n, A103452(C(n+1, 2)+#)*10^#]`
-/

namespace A103456.P1123215775571280118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103452 (Nat.choose (n + 1) 2 + k) * (10 ^ k : ℤ)

end

end A103456.P1123215775571280118

namespace A103456

/-- `∑{#}[n, A103452(C(n+1, 2)+#)*10^#]` -/
def P1123215775571280118.Spec : Prop :=
  ∀ n, P1123215775571280118.a n = A103456 n

end A103456

/-! ## A103456.P4962270500296368687

`lcm(2, 10^n)-1`
-/

namespace A103456.P4962270500296368687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (10 ^ n) : ℤ) - 1

end

end A103456.P4962270500296368687

namespace A103456

/-- `lcm(2, 10^n)-1` -/
def P4962270500296368687.Spec : Prop :=
  ∀ n, P4962270500296368687.a n = A103456 n

end A103456

/-! ## A103456.P13134415476728166895

`or(1, 10^n-1)`
-/

namespace A103456.P13134415476728166895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((10 ^ n : ℤ) - 1)

end

end A103456.P13134415476728166895

namespace A103456

/-- `or(1, 10^n-1)` -/
def P13134415476728166895.Spec : Prop :=
  ∀ n, P13134415476728166895.a n = A103456 n

end A103456

/-! ## A103456.P10501142301876544258

`abs(or(1, -10^n))`
-/

namespace A103456.P10501142301876544258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(10 ^ n : ℤ))|

end

end A103456.P10501142301876544258

namespace A103456

/-- `abs(or(1, -10^n))` -/
def P10501142301876544258.Spec : Prop :=
  ∀ n, P10501142301876544258.a n = A103456 n

end A103456

/-! ## A103456.P10697060920548510867

`-or(1, -10^n)`
-/

namespace A103456.P10697060920548510867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(10 ^ n : ℤ))

end

end A103456.P10697060920548510867

namespace A103456

/-- `-or(1, -10^n)` -/
def P10697060920548510867.Spec : Prop :=
  ∀ n, P10697060920548510867.a n = A103456 n

end A103456

/-! ## A103456.P765717419504393374

`floor(10^n-tanh(n))`
-/

namespace A103456.P765717419504393374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 ^ n : ℝ) - Real.tanh (n : ℝ)⌋

end

end A103456.P765717419504393374

namespace A103456

/-- `floor(10^n-tanh(n))` -/
def P765717419504393374.Spec : Prop :=
  ∀ n, P765717419504393374.a n = A103456 n

end A103456

/-! ## A103456.P12066768708851751866

`10^n-ceil(tanh(n))`
-/

namespace A103456.P12066768708851751866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) - ⌈Real.tanh (n : ℝ)⌉

end

end A103456.P12066768708851751866

namespace A103456

/-- `10^n-ceil(tanh(n))` -/
def P12066768708851751866.Spec : Prop :=
  ∀ n, P12066768708851751866.a n = A103456 n

end A103456

/-! ## A103456.P2925747786665522383

`round(10^n-tanh(n))`
-/

namespace A103456.P2925747786665522383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((10 ^ n : ℝ) - Real.tanh (n : ℝ))

end

end A103456.P2925747786665522383

namespace A103456

/-- `round(10^n-tanh(n))` -/
def P2925747786665522383.Spec : Prop :=
  ∀ n, P2925747786665522383.a n = A103456 n

end A103456

/-! ## A103456.P3631927746120230237

`10*a(n-1)+9` with `a(0)=1, a(1)=9`
-/

namespace A103456.P3631927746120230237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  10 * a (n - 1) + 9

end

end A103456.P3631927746120230237

namespace A103456

/-- `10*a(n-1)+9` -/
def P3631927746120230237.Spec : Prop :=
  ∀ n, (P3631927746120230237.a n : ℤ) = A103456 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3631927746120230237.correct : P3631927746120230237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103456, Nat.add_sub_cancel, A103456.P3631927746120230237.a, A103456.P11252445265459271757.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103456, Nat.add_sub_cancel, A103456.P3631927746120230237.a, A103456.P11252445265459271757.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103456

/-! ## A103456.P14709144745418044491

`A256162(Δ[n²])`
-/

namespace A103456.P14709144745418044491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A103456.P14709144745418044491

namespace A103456

/-- `A256162(Δ[n²])` -/
def P14709144745418044491.Spec : Prop :=
  ∀ n, P14709144745418044491.a n = A103456 n

end A103456

/-! ## A103456.P10232065640944301361

`∏{d}[n, A019328(#)]`
-/

namespace A103456.P10232065640944301361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A019328 d

end

end A103456.P10232065640944301361

namespace A103456

/-- `∏{d}[n, A019328(#)]` -/
def P10232065640944301361.Spec : Prop :=
  ∀ n, P10232065640944301361.a n = A103456 n

end A103456

/-! ## A103456.P5603476108093969132

`abs(1-A178500(n))`
-/

namespace A103456.P5603476108093969132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A178500 n|

end

end A103456.P5603476108093969132

namespace A103456

/-- `abs(1-A178500(n))` -/
def P5603476108093969132.Spec : Prop :=
  ∀ n, P5603476108093969132.a n = A103456 n

end A103456

/-! ## A103456.P778133917627286967

`record[abs(1-A178501(n))]`
-/

namespace A103456.P778133917627286967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A178501 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103456.P778133917627286967

namespace A103456

/-- `record[abs(1-A178501(n))]` -/
def P778133917627286967.Spec : Prop :=
  ∀ n, P778133917627286967.a n = A103456 n

end A103456

/-! ## A103456.P14917882751271199750

`A114322(A008574(n))`
-/

namespace A103456.P14917882751271199750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114322 (A008574 n).toNat

end

end A103456.P14917882751271199750

namespace A103456

/-- `A114322(A008574(n))` -/
def P14917882751271199750.Spec : Prop :=
  ∀ n, P14917882751271199750.a n = A103456 n

end A103456

/-! ## A103456.P2258665441748772565

`A114323(A008706(n))`
-/

namespace A103456.P2258665441748772565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114323 (A008706 n).toNat

end

end A103456.P2258665441748772565

namespace A103456

/-- `A114323(A008706(n))` -/
def P2258665441748772565.Spec : Prop :=
  ∀ n, P2258665441748772565.a n = A103456 n

end A103456

/-! ## A103456.P6624744156468661918

`A331788(A122709(n))`
-/

namespace A103456.P6624744156468661918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331788 (A122709 n).toNat

end

end A103456.P6624744156468661918

namespace A103456

/-- `A331788(A122709(n))` -/
def P6624744156468661918.Spec : Prop :=
  ∀ n, P6624744156468661918.a n = A103456 n

end A103456

/-! ## A103456.P2354482063080981400

`∩[A010785(n), A181607(n+1)]`
-/

namespace A103456.P2354482063080981400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181607 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103456.P2354482063080981400

namespace A103456

/-- `∩[A010785(n), A181607(n+1)]` -/
def P2354482063080981400.Spec : Prop :=
  ∀ n, (P2354482063080981400.a n : ℤ) = A103456 n

end A103456

/-! ## A103456.P12042030258491637266

`∩[A051885(n), A145875(n+1)]`
-/

namespace A103456.P12042030258491637266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051885 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145875 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103456.P12042030258491637266

namespace A103456

/-- `∩[A051885(n), A145875(n+1)]` -/
def P12042030258491637266.Spec : Prop :=
  ∀ n, (P12042030258491637266.a n : ℤ) = A103456 n

end A103456

/-!
# A103457: a(n) = 3^n + 1 - 0^n.

The programs for A103457, the canonical program `A103457.P18126289584890092929` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103457 has offset 0).

The definition of A103457 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n+1-0^n` (program `A103457.P18126289584890092929`, by `A103457.P18126289584890092929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103457.P3577555758428303902

`ogf((1-3x^2)/(1-4x+3x^2))`
-/

namespace A103457.P3577555758428303902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -4, 3] n

end

end A103457.P3577555758428303902

namespace A103457

/-- `ogf((1-3x^2)/(1-4x+3x^2))` -/
def P3577555758428303902.Spec : Prop :=
  ∀ n, P3577555758428303902.a n = A103457 n

/-- Found by the tactic `generating_function`. -/
theorem P3577555758428303902.correct : P3577555758428303902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103457, Nat.add_sub_cancel, A103457.P3577555758428303902.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103457

/-! ## A103457.P18126289584890092929

`3^n+1-0^n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103457

/-- `3^n+1-0^n` -/
def P18126289584890092929.Spec : Prop :=
  ∀ n, P18126289584890092929.a n = A103457 n

theorem P18126289584890092929.correct : P18126289584890092929.Spec := by
  intro n
  simp only [A103457]

end A103457

/-! ## A103457.P4214772310498078359

`3*a(n-1)-2` with `a(0)=1, a(1)=4`
-/

namespace A103457.P4214772310498078359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 * a (n - 1) - 2

end

end A103457.P4214772310498078359

namespace A103457

/-- `3*a(n-1)-2` -/
def P4214772310498078359.Spec : Prop :=
  ∀ n, P4214772310498078359.a n = A103457 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4214772310498078359.correct : P4214772310498078359.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103457, Nat.add_sub_cancel, A103457.P4214772310498078359.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103457, Nat.add_sub_cancel, A103457.P4214772310498078359.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103457

/-! ## A103457.P5252913580110409034

`ceil(3^n+abs(sin(n)))`
-/

namespace A103457.P5252913580110409034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 ^ n : ℝ) + |Real.sin (n : ℝ)|⌉

end

end A103457.P5252913580110409034

namespace A103457

/-- `ceil(3^n+abs(sin(n)))` -/
def P5252913580110409034.Spec : Prop :=
  ∀ n, P5252913580110409034.a n = A103457 n

end A103457

/-! ## A103457.P11966263776358683580

`ceil(3^n+sin(n)²)`
-/

namespace A103457.P11966263776358683580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 ^ n : ℝ) + Real.sin (n : ℝ) ^ 2⌉

end

end A103457.P11966263776358683580

namespace A103457

/-- `ceil(3^n+sin(n)²)` -/
def P11966263776358683580.Spec : Prop :=
  ∀ n, P11966263776358683580.a n = A103457 n

end A103457

/-! ## A103457.P16346192169488584059

`round(atan(atan(n))+3^n)`
-/

namespace A103457.P16346192169488584059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (Real.arctan (n : ℝ)) + (3 ^ n : ℝ))

end

end A103457.P16346192169488584059

namespace A103457

/-- `round(atan(atan(n))+3^n)` -/
def P16346192169488584059.Spec : Prop :=
  ∀ n, P16346192169488584059.a n = A103457 n

end A103457

/-! ## A103457.P8622788590350730559

`∑{#}[n, C(3, #²)^n]`
-/

namespace A103457.P8622788590350730559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 3 (k ^ 2) ^ n

end

end A103457.P8622788590350730559

namespace A103457

/-- `∑{#}[n, C(3, #²)^n]` -/
def P8622788590350730559.Spec : Prop :=
  ∀ n, (P8622788590350730559.a n : ℤ) = A103457 n

end A103457

/-! ## A103457.P3458620842082495518

`lcm(6, a(n-1))-2` with `a(0)=1`
-/

namespace A103457.P3458620842082495518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 6 (a (n - 1)) : ℤ) - 2

end

end A103457.P3458620842082495518

namespace A103457

/-- `lcm(6, a(n-1))-2` -/
def P3458620842082495518.Spec : Prop :=
  ∀ n, P3458620842082495518.a n = A103457 n

end A103457

/-! ## A103457.P14347322622254637567

`∑{d}[-a(n-1), #^n]` with `a(0)=1, a(1)=3`
-/

namespace A103457.P14347322622254637567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ n

end

end A103457.P14347322622254637567

namespace A103457

/-- `∑{d}[-a(n-1), #^n]` -/
def P14347322622254637567.Spec : Prop :=
  ∀ n, (P14347322622254637567.a n : ℤ) = A103457 n

end A103457

/-! ## A103457.P3898962367624204140

`a(floor(1/(n+1)))+3^n` with `a(0)=1`
-/

namespace A103457.P3898962367624204140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ⌊1 / (n + 1 : ℚ)⌋.toNat + 3 ^ n

end

end A103457.P3898962367624204140

namespace A103457

/-- `a(floor(1/(n+1)))+3^n` -/
def P3898962367624204140.Spec : Prop :=
  ∀ n, (P3898962367624204140.a n : ℤ) = A103457 n

end A103457

/-! ## A103457.P11048774314817506071

`floor(a(n-1)+a(n-1)+a(n-1)-2)` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A103457.P11048774314817506071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - 2))

end

end A103457.P11048774314817506071

namespace A103457

/-- `floor(a(n-1)+a(n-1)+a(n-1)-2)` -/
def P11048774314817506071.Spec : Prop :=
  ∀ n, P11048774314817506071.a n = A103457 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11048774314817506071.correct : P11048774314817506071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103457, Nat.add_sub_cancel, A103457.P11048774314817506071.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103457, Nat.add_sub_cancel, A103457.P11048774314817506071.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103457

/-! ## A103457.P10246656068630630727

`floor(a(n-1)-(2-a(n-1)-a(n-1)))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A103457.P10246656068630630727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - (2 - a (n - 1) - a (n - 1))

end

end A103457.P10246656068630630727

namespace A103457

/-- `floor(a(n-1)-(2-a(n-1)-a(n-1)))` -/
def P10246656068630630727.Spec : Prop :=
  ∀ n, P10246656068630630727.a n = A103457 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10246656068630630727.correct : P10246656068630630727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103457, Nat.add_sub_cancel, A103457.P10246656068630630727.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103457, Nat.add_sub_cancel, A103457.P10246656068630630727.a, A103457.P18126289584890092929.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103457

/-! ## A103457.P15358787348171251632

`record[Δ[A074324(n)]+1]`
-/

namespace A103457.P15358787348171251632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103457.P15358787348171251632

namespace A103457

/-- `record[Δ[A074324(n)]+1]` -/
def P15358787348171251632.Spec : Prop :=
  ∀ n, P15358787348171251632.a n = A103457 n

end A103457

/-! ## A103457.P12703511963052493756

`∑[A025192(n)+char[1]]`
-/

namespace A103457.P12703511963052493756
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103457.P12703511963052493756

namespace A103457

/-- `∑[A025192(n)+char[1]]` -/
def P12703511963052493756.Spec : Prop :=
  ∀ n, P12703511963052493756.a n = A103457 n

end A103457

/-! ## A103457.P9579190851320706548

`∑[A202337(n+2)/2]`
-/

namespace A103457.P9579190851320706548
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202337 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103457.P9579190851320706548

namespace A103457

/-- `∑[A202337(n+2)/2]` -/
def P9579190851320706548.Spec : Prop :=
  ∀ n, P9579190851320706548.a n = (A103457 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9579190851320706548.correct : P9579190851320706548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103457] [A103457.P9579190851320706548.f1, A103457.P9579190851320706548.a, A103457.P18126289584890092929.a] [A202337, A202337.P14038781161250011621.a]

end A103457

/-! ## A103457.P16879593149819604674

`record[A254006(n+1)+1]`
-/

namespace A103457.P16879593149819604674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103457.P16879593149819604674

namespace A103457

/-- `record[A254006(n+1)+1]` -/
def P16879593149819604674.Spec : Prop :=
  ∀ n, P16879593149819604674.a n = A103457 n

end A103457

/-! ## A103457.P16340407246100540035

`A110593(n)+a(n-1)` with `a(0)=1`
-/

namespace A103457.P16340407246100540035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110593 n + a (n - 1)

end

end A103457.P16340407246100540035

namespace A103457

/-- `A110593(n)+a(n-1)` -/
def P16340407246100540035.Spec : Prop :=
  ∀ n, P16340407246100540035.a n = A103457 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16340407246100540035.correct : P16340407246100540035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103457] [A103457.P16340407246100540035.a, A103457.P18126289584890092929.a] [A110593, A110593.P5041000441460646847.a]

end A103457

/-! ## A103457.P575531739017856250

`A094388((n+1)%(2*n+1))`
-/

namespace A103457.P575531739017856250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 ((n + 1) % (2 * n + 1))

end

end A103457.P575531739017856250

namespace A103457

/-- `A094388((n+1)%(2*n+1))` -/
def P575531739017856250.Spec : Prop :=
  ∀ n, P575531739017856250.a n = A103457 n

end A103457

/-! ## A103457.P4091235630818619830

`∏{e}[A006530(n+1), 3^n+#]`
-/

namespace A103457.P4091235630818619830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (3 ^ n + Nat.factorization (f1 n).natAbs p)

end

end A103457.P4091235630818619830

namespace A103457

/-- `∏{e}[A006530(n+1), 3^n+#]` -/
def P4091235630818619830.Spec : Prop :=
  ∀ n, (P4091235630818619830.a n : ℤ) = A103457 n

end A103457

/-! ## A103457.P8464906604714663344

`A167051(A008486(n))`
-/

namespace A103457.P8464906604714663344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167051 (A008486 n).toNat

end

end A103457.P8464906604714663344

namespace A103457

/-- `A167051(A008486(n))` -/
def P8464906604714663344.Spec : Prop :=
  ∀ n, P8464906604714663344.a n = A103457 n

end A103457

/-!
# A103458: a(n) = 7^n + 1 - 0^n.

The programs for A103458, the canonical program `A103458.P15873924745184383422` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103458 has offset 0).

The definition of A103458 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n+1-0^n` (program `A103458.P15873924745184383422`, by `A103458.P15873924745184383422.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103458.P4338096288924598755

`ogf((1-7x^2)/(1-8x+7x^2))`
-/

namespace A103458.P4338096288924598755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -7] [1, -8, 7] n

end

end A103458.P4338096288924598755

namespace A103458

/-- `ogf((1-7x^2)/(1-8x+7x^2))` -/
def P4338096288924598755.Spec : Prop :=
  ∀ n, P4338096288924598755.a n = A103458 n

/-- Found by the tactic `generating_function`. -/
theorem P4338096288924598755.correct : P4338096288924598755.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103458, Nat.add_sub_cancel, A103458.P4338096288924598755.a, A103458.P15873924745184383422.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103458

/-! ## A103458.P15873924745184383422

`7^n+1-0^n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103458

/-- `7^n+1-0^n` -/
def P15873924745184383422.Spec : Prop :=
  ∀ n, P15873924745184383422.a n = A103458 n

theorem P15873924745184383422.correct : P15873924745184383422.Spec := by
  intro n
  simp only [A103458]

end A103458

/-! ## A103458.P1707302636208598491

`7*a(n-1)-6` with `a(0)=1, a(1)=8`
-/

namespace A103458.P1707302636208598491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  7 * a (n - 1) - 6

end

end A103458.P1707302636208598491

namespace A103458

/-- `7*a(n-1)-6` -/
def P1707302636208598491.Spec : Prop :=
  ∀ n, P1707302636208598491.a n = A103458 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1707302636208598491.correct : P1707302636208598491.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103458, Nat.add_sub_cancel, A103458.P1707302636208598491.a, A103458.P15873924745184383422.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103458, Nat.add_sub_cancel, A103458.P1707302636208598491.a, A103458.P15873924745184383422.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103458

/-! ## A103458.P2529389010426856935

`floor(atan(n+1)+7^n)`
-/

namespace A103458.P2529389010426856935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ) + (7 ^ n : ℝ)⌋

end

end A103458.P2529389010426856935

namespace A103458

/-- `floor(atan(n+1)+7^n)` -/
def P2529389010426856935.Spec : Prop :=
  ∀ n, P2529389010426856935.a n = A103458 n

end A103458

/-! ## A103458.P13121931112963265834

`lcm(7, a(n-1))-6` with `a(0)=1, a(1)=8`
-/

namespace A103458.P13121931112963265834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  (Int.lcm 7 (a (n - 1)) : ℤ) - 6

end

end A103458.P13121931112963265834

namespace A103458

/-- `lcm(7, a(n-1))-6` -/
def P13121931112963265834.Spec : Prop :=
  ∀ n, P13121931112963265834.a n = A103458 n

end A103458

/-! ## A103458.P7403414241443565423

`∑[A055272(n)+char[1]]`
-/

namespace A103458.P7403414241443565423
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055272 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103458.P7403414241443565423

namespace A103458

/-- `∑[A055272(n)+char[1]]` -/
def P7403414241443565423.Spec : Prop :=
  ∀ n, P7403414241443565423.a n = A103458 n

end A103458

/-! ## A103458.P145149864194628455

`A076286(A350102(n))`
-/

namespace A103458.P145149864194628455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076286 (A350102 n).toNat

end

end A103458.P145149864194628455

namespace A103458

/-- `A076286(A350102(n))` -/
def P145149864194628455.Spec : Prop :=
  ∀ n, P145149864194628455.a n = A103458 n

end A103458

/-! ## A103458.P15018703508659307624

`ceil(tanh(n)+7^n)`
-/

namespace A103458.P15018703508659307624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh (n : ℝ) + (7 ^ n : ℝ)⌉

end

end A103458.P15018703508659307624

namespace A103458

/-- `ceil(tanh(n)+7^n)` -/
def P15018703508659307624.Spec : Prop :=
  ∀ n, P15018703508659307624.a n = A103458 n

end A103458

/-! ## A103458.P16630155241847164207

`round(tanh(n)+7^n)`
-/

namespace A103458.P16630155241847164207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh (n : ℝ) + (7 ^ n : ℝ))

end

end A103458.P16630155241847164207

namespace A103458

/-- `round(tanh(n)+7^n)` -/
def P16630155241847164207.Spec : Prop :=
  ∀ n, P16630155241847164207.a n = A103458 n

end A103458

/-! ## A103458.P5354280337151704388

`ceil(sqrt(A155590(2*n)))`
-/

namespace A103458.P5354280337151704388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A155590 (2 * n) : ℝ)⌉

end

end A103458.P5354280337151704388

namespace A103458

/-- `ceil(sqrt(A155590(2*n)))` -/
def P5354280337151704388.Spec : Prop :=
  ∀ n, P5354280337151704388.a n = A103458 n

end A103458

/-!
# A103459: a(n) = 8^n + 1 - 0^n.

The programs for A103459, the canonical program `A103459.P1140883576184880885` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103459 has offset 0).

The definition of A103459 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n+1-0^n` (program `A103459.P1140883576184880885`, by `A103459.P1140883576184880885.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103459.P5917625322033695416

`ogf((1-8x^2)/(1-9x+8x^2))`
-/

namespace A103459.P5917625322033695416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -8] [1, -9, 8] n

end

end A103459.P5917625322033695416

namespace A103459

/-- `ogf((1-8x^2)/(1-9x+8x^2))` -/
def P5917625322033695416.Spec : Prop :=
  ∀ n, P5917625322033695416.a n = A103459 n

/-- Found by the tactic `generating_function`. -/
theorem P5917625322033695416.correct : P5917625322033695416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103459, Nat.add_sub_cancel, A103459.P5917625322033695416.a, A103459.P1140883576184880885.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103459

/-! ## A103459.P1140883576184880885

`8^n+1-0^n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103459

/-- `8^n+1-0^n` -/
def P1140883576184880885.Spec : Prop :=
  ∀ n, P1140883576184880885.a n = A103459 n

theorem P1140883576184880885.correct : P1140883576184880885.Spec := by
  intro n
  simp only [A103459]

end A103459

/-! ## A103459.P13622276663001860110

`8*a(n-1)-7` with `a(0)=1, a(1)=9`
-/

namespace A103459.P13622276663001860110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  8 * a (n - 1) - 7

end

end A103459.P13622276663001860110

namespace A103459

/-- `8*a(n-1)-7` -/
def P13622276663001860110.Spec : Prop :=
  ∀ n, P13622276663001860110.a n = A103459 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13622276663001860110.correct : P13622276663001860110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103459, Nat.add_sub_cancel, A103459.P13622276663001860110.a, A103459.P1140883576184880885.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103459, Nat.add_sub_cancel, A103459.P13622276663001860110.a, A103459.P1140883576184880885.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103459

/-! ## A103459.P7799375069321422338

`or(1, 8^n)`
-/

namespace A103459.P7799375069321422338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (8 ^ n)

end

end A103459.P7799375069321422338

namespace A103459

/-- `or(1, 8^n)` -/
def P7799375069321422338.Spec : Prop :=
  ∀ n, (P7799375069321422338.a n : ℤ) = A103459 n

end A103459

/-! ## A103459.P5317220924353618517

`and(8^n, -2)+1`
-/

namespace A103459.P5317220924353618517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (8 ^ n : ℤ) (-2) + 1

end

end A103459.P5317220924353618517

namespace A103459

/-- `and(8^n, -2)+1` -/
def P5317220924353618517.Spec : Prop :=
  ∀ n, P5317220924353618517.a n = A103459 n

end A103459

/-! ## A103459.P5840122422608212258

`xor(1, and(8^n, -2))`
-/

namespace A103459.P5840122422608212258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.land (8 ^ n : ℤ) (-2))

end

end A103459.P5840122422608212258

namespace A103459

/-- `xor(1, and(8^n, -2))` -/
def P5840122422608212258.Spec : Prop :=
  ∀ n, P5840122422608212258.a n = A103459 n

end A103459

/-! ## A103459.P8450094870067410058

`xor(8^n, ceil(sin(n)²))`
-/

namespace A103459.P8450094870067410058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (8 ^ n : ℤ) ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A103459.P8450094870067410058

namespace A103459

/-- `xor(8^n, ceil(sin(n)²))` -/
def P8450094870067410058.Spec : Prop :=
  ∀ n, P8450094870067410058.a n = A103459 n

end A103459

/-! ## A103459.P15020271242534219849

`floor(atan(n+1)+8^n)`
-/

namespace A103459.P15020271242534219849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ) + (8 ^ n : ℝ)⌋

end

end A103459.P15020271242534219849

namespace A103459

/-- `floor(atan(n+1)+8^n)` -/
def P15020271242534219849.Spec : Prop :=
  ∀ n, P15020271242534219849.a n = A103459 n

end A103459

/-! ## A103459.P12151660640098802734

`lcm(8, a(n-1))-7` with `a(0)=1, a(1)=9`
-/

namespace A103459.P12151660640098802734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  (Int.lcm 8 (a (n - 1)) : ℤ) - 7

end

end A103459.P12151660640098802734

namespace A103459

/-- `lcm(8, a(n-1))-7` -/
def P12151660640098802734.Spec : Prop :=
  ∀ n, P12151660640098802734.a n = A103459 n

end A103459

/-! ## A103459.P7437550837070439511

`xor(8^n, (n+2)%(n+1))`
-/

namespace A103459.P7437550837070439511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (8 ^ n) ((n + 2) % (n + 1))

end

end A103459.P7437550837070439511

namespace A103459

/-- `xor(8^n, (n+2)%(n+1))` -/
def P7437550837070439511.Spec : Prop :=
  ∀ n, (P7437550837070439511.a n : ℤ) = A103459 n

end A103459

/-! ## A103459.P17981902943489102116

`A083318(3*n)`
-/

namespace A103459.P17981902943489102116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 (3 * n)

end

end A103459.P17981902943489102116

namespace A103459

/-- `A083318(3*n)` -/
def P17981902943489102116.Spec : Prop :=
  ∀ n, P17981902943489102116.a n = A103459 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17981902943489102116.correct : P17981902943489102116.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A103459] [A103459.P17981902943489102116.a, A103459.P1140883576184880885.a] [A083318, A083318.P12261063635234226654.a]

end A103459

/-! ## A103459.P3140914850345943742

`record[or(1, A094014(n))]`
-/

namespace A103459.P3140914850345943742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A094014 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A103459.P3140914850345943742

namespace A103459

/-- `record[or(1, A094014(n))]` -/
def P3140914850345943742.Spec : Prop :=
  ∀ n, P3140914850345943742.a n = A103459 n

end A103459

/-! ## A103459.P18344803834343465135

`A127904(3*n+1)`
-/

namespace A103459.P18344803834343465135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 (3 * n + 1)

end

end A103459.P18344803834343465135

namespace A103459

/-- `A127904(3*n+1)` -/
def P18344803834343465135.Spec : Prop :=
  ∀ n, P18344803834343465135.a n = A103459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18344803834343465135.correct : P18344803834343465135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103459] [A103459.P18344803834343465135.a, A103459.P1140883576184880885.a] [A127904, A127904.P13798271488026204075.a]

end A103459

/-! ## A103459.P9987501290167317742

`A143096(3*n+1)`
-/

namespace A103459.P9987501290167317742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143096 (3 * n + 1)

end

end A103459.P9987501290167317742

namespace A103459

/-- `A143096(3*n+1)` -/
def P9987501290167317742.Spec : Prop :=
  ∀ n, P9987501290167317742.a n = A103459 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9987501290167317742.correct : P9987501290167317742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103459] [A103459.P9987501290167317742.a, A103459.P1140883576184880885.a] [A143096, A143096.P18196558353757811506.a]

end A103459

/-! ## A103459.P4083526639197597380

`A174316(3*(n+1))/2`
-/

namespace A103459.P4083526639197597380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174316 (3 * (n + 1)) : ℚ) / 2

end

end A103459.P4083526639197597380

namespace A103459

/-- `A174316(3*(n+1))/2` -/
def P4083526639197597380.Spec : Prop :=
  ∀ n, P4083526639197597380.a n = (A103459 n : ℚ)

end A103459

/-! ## A103459.P4001981820896155131

`A052552(A008458(n))`
-/

namespace A103459.P4001981820896155131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 (A008458 n).toNat

end

end A103459.P4001981820896155131

namespace A103459

/-- `A052552(A008458(n))` -/
def P4001981820896155131.Spec : Prop :=
  ∀ n, P4001981820896155131.a n = A103459 n

end A103459

/-! ## A103459.P14308802150796396183

`A076287(A350102(n))`
-/

namespace A103459.P14308802150796396183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076287 (A350102 n).toNat

end

end A103459.P14308802150796396183

namespace A103459

/-- `A076287(A350102(n))` -/
def P14308802150796396183.Spec : Prop :=
  ∀ n, P14308802150796396183.a n = A103459 n

end A103459

/-! ## A103459.P9904642954797025247

`A062395(n)/A054977(n)`
-/

namespace A103459.P9904642954797025247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062395 n : ℚ) / (A054977 n : ℚ)

end

end A103459.P9904642954797025247

namespace A103459

/-- `A062395(n)/A054977(n)` -/
def P9904642954797025247.Spec : Prop :=
  ∀ n, P9904642954797025247.a n = (A103459 n : ℚ)

end A103459

/-! ## A103459.P16723522309973223696

`∩[A076287(n+1), A083318(n)]`
-/

namespace A103459.P16723522309973223696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076287 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103459.P16723522309973223696

namespace A103459

/-- `∩[A076287(n+1), A083318(n)]` -/
def P16723522309973223696.Spec : Prop :=
  ∀ n, (P16723522309973223696.a n : ℤ) = A103459 n

end A103459

/-! ## A103459.P14119580976727198859

`∩[A076287(n+1), A094373(n)]`
-/

namespace A103459.P14119580976727198859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076287 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103459.P14119580976727198859

namespace A103459

/-- `∩[A076287(n+1), A094373(n)]` -/
def P14119580976727198859.Spec : Prop :=
  ∀ n, (P14119580976727198859.a n : ℤ) = A103459 n

end A103459

/-!
# A103460: a(n) = 9^n + 1 - 0^n.

The programs for A103460, the canonical program `A103460.P16120955606914587622` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103460 has offset 0).

The definition of A103460 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9^n+1-0^n` (program `A103460.P16120955606914587622`, by `A103460.P16120955606914587622.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103460.P8713274023058148299

`ogf((1-9x^2)/(1-10x+9x^2))`
-/

namespace A103460.P8713274023058148299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -9] [1, -10, 9] n

end

end A103460.P8713274023058148299

namespace A103460

/-- `ogf((1-9x^2)/(1-10x+9x^2))` -/
def P8713274023058148299.Spec : Prop :=
  ∀ n, P8713274023058148299.a n = A103460 n

/-- Found by the tactic `generating_function`. -/
theorem P8713274023058148299.correct : P8713274023058148299.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103460, Nat.add_sub_cancel, A103460.P8713274023058148299.a, A103460.P16120955606914587622.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103460

/-! ## A103460.P16120955606914587622

`9^n+1-0^n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103460

/-- `9^n+1-0^n` -/
def P16120955606914587622.Spec : Prop :=
  ∀ n, P16120955606914587622.a n = A103460 n

theorem P16120955606914587622.correct : P16120955606914587622.Spec := by
  intro n
  simp only [A103460]

end A103460

/-! ## A103460.P4648927838701702544

`9*a(n-1)-8` with `a(0)=1, a(1)=10`
-/

namespace A103460.P4648927838701702544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  9 * a (n - 1) - 8

end

end A103460.P4648927838701702544

namespace A103460

/-- `9*a(n-1)-8` -/
def P4648927838701702544.Spec : Prop :=
  ∀ n, P4648927838701702544.a n = A103460 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4648927838701702544.correct : P4648927838701702544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A103460, Nat.add_sub_cancel, A103460.P4648927838701702544.a, A103460.P16120955606914587622.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [A103460, Nat.add_sub_cancel, A103460.P4648927838701702544.a, A103460.P16120955606914587622.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A103460

/-! ## A103460.P12128193983991441885

`xor(9^n, 3%(n+3))`
-/

namespace A103460.P12128193983991441885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (9 ^ n) (3 % (n + 3))

end

end A103460.P12128193983991441885

namespace A103460

/-- `xor(9^n, 3%(n+3))` -/
def P12128193983991441885.Spec : Prop :=
  ∀ n, (P12128193983991441885.a n : ℤ) = A103460 n

end A103460

/-! ## A103460.P10063808249270527149

`floor(atan(n+1)+9^n)`
-/

namespace A103460.P10063808249270527149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ) + (9 ^ n : ℝ)⌋

end

end A103460.P10063808249270527149

namespace A103460

/-- `floor(atan(n+1)+9^n)` -/
def P10063808249270527149.Spec : Prop :=
  ∀ n, P10063808249270527149.a n = A103460 n

end A103460

/-! ## A103460.P4891340879236009251

`lcm(9, a(n-1))-8` with `a(0)=1, a(1)=10`
-/

namespace A103460.P4891340879236009251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 8

end

end A103460.P4891340879236009251

namespace A103460

/-- `lcm(9, a(n-1))-8` -/
def P4891340879236009251.Spec : Prop :=
  ∀ n, P4891340879236009251.a n = A103460 n

end A103460

/-! ## A103460.P3439893724902473042

`∑{#}[n, C(3, #²)^(2*n)]`
-/

namespace A103460.P3439893724902473042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 3 (k ^ 2) ^ (2 * n)

end

end A103460.P3439893724902473042

namespace A103460

/-- `∑{#}[n, C(3, #²)^(2*n)]` -/
def P3439893724902473042.Spec : Prop :=
  ∀ n, (P3439893724902473042.a n : ℤ) = A103460 n

end A103460

/-! ## A103460.P9385585693650193020

`A084182(2*n)`
-/

namespace A103460.P9385585693650193020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084182 (2 * n)

end

end A103460.P9385585693650193020

namespace A103460

/-- `A084182(2*n)` -/
def P9385585693650193020.Spec : Prop :=
  ∀ n, P9385585693650193020.a n = A103460 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9385585693650193020.correct : P9385585693650193020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103460] [A103460.P9385585693650193020.a, A103460.P16120955606914587622.a] [A084182, A084182.P908938321505492218.a]

end A103460

/-! ## A103460.P2271897313501806453

`A103457(2*n)`
-/

namespace A103460.P2271897313501806453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103457 (2 * n)

end

end A103460.P2271897313501806453

namespace A103460

/-- `A103457(2*n)` -/
def P2271897313501806453.Spec : Prop :=
  ∀ n, P2271897313501806453.a n = A103460 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2271897313501806453.correct : P2271897313501806453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103460] [A103460.P2271897313501806453.a, A103460.P16120955606914587622.a] [A103457, A103457.P18126289584890092929.a]

end A103460

/-! ## A103460.P3500631679125305071

`∑[A055275(n)+char[1]]`
-/

namespace A103460.P3500631679125305071
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055275 n + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103460.P3500631679125305071

namespace A103460

/-- `∑[A055275(n)+char[1]]` -/
def P3500631679125305071.Spec : Prop :=
  ∀ n, P3500631679125305071.a n = A103460 n

end A103460

/-! ## A103460.P6588344822499299486

`A167051(A008458(n))`
-/

namespace A103460.P6588344822499299486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167051 (A008458 n).toNat

end

end A103460.P6588344822499299486

namespace A103460

/-- `A167051(A008458(n))` -/
def P6588344822499299486.Spec : Prop :=
  ∀ n, P6588344822499299486.a n = A103460 n

end A103460

/-! ## A103460.P10807404502563076508

`A076288(A350102(n))`
-/

namespace A103460.P10807404502563076508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076288 (A350102 n).toNat

end

end A103460.P10807404502563076508

namespace A103460

/-- `A076288(A350102(n))` -/
def P10807404502563076508.Spec : Prop :=
  ∀ n, P10807404502563076508.a n = A103460 n

end A103460

/-! ## A103460.P9697940921642618075

`A062396(n)/A054977(n)`
-/

namespace A103460.P9697940921642618075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062396 n : ℚ) / (A054977 n : ℚ)

end

end A103460.P9697940921642618075

namespace A103460

/-- `A062396(n)/A054977(n)` -/
def P9697940921642618075.Spec : Prop :=
  ∀ n, P9697940921642618075.a n = (A103460 n : ℚ)

end A103460

/-! ## A103460.P4322256580977810698

`∩[A084182(n), A103457(n)]`
-/

namespace A103460.P4322256580977810698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084182 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103457 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103460.P4322256580977810698

namespace A103460

/-- `∩[A084182(n), A103457(n)]` -/
def P4322256580977810698.Spec : Prop :=
  ∀ n, (P4322256580977810698.a n : ℤ) = A103460 n

end A103460

/-! ## A103460.P6940085650264652805

`A062396(n)/A141044(n+1)`
-/

namespace A103460.P6940085650264652805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062396 n : ℚ) / (A141044 (n + 1) : ℚ)

end

end A103460.P6940085650264652805

namespace A103460

/-- `A062396(n)/A141044(n+1)` -/
def P6940085650264652805.Spec : Prop :=
  ∀ n, P6940085650264652805.a n = (A103460 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6940085650264652805.correct : P6940085650264652805.Spec := by
  sequence_tactic Tactics.window7_closers_references [A103460] [A103460.P6940085650264652805.a, A103460.P16120955606914587622.a] [A062396, A062396.P17649402293761721907.a, A141044, A141044.P12728264761853196835.a]

end A103460

/-! ## A103460.P6285206397921213483

`A007051(2*n)*A040000(n)`
-/

namespace A103460.P6285206397921213483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (2 * n) * A040000 n

end

end A103460.P6285206397921213483

namespace A103460

/-- `A007051(2*n)*A040000(n)` -/
def P6285206397921213483.Spec : Prop :=
  ∀ n, P6285206397921213483.a n = A103460 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6285206397921213483.correct : P6285206397921213483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103460] [A103460.P6285206397921213483.a, A103460.P16120955606914587622.a] [A007051, A007051.P7538091996316338365.a, A040000, A040000.P13981935369101830614.a]

end A103460

/-! ## A103460.P6644438444436525944

`A040000(n)*A046717(2*n)`
-/

namespace A103460.P6644438444436525944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A046717 (2 * n)

end

end A103460.P6644438444436525944

namespace A103460

/-- `A040000(n)*A046717(2*n)` -/
def P6644438444436525944.Spec : Prop :=
  ∀ n, P6644438444436525944.a n = A103460 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6644438444436525944.correct : P6644438444436525944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103460] [A103460.P6644438444436525944.a, A103460.P16120955606914587622.a] [A040000, A040000.P13981935369101830614.a, A046717, A046717.P6816879839242327483.a]

end A103460

/-! ## A103460.P9789179673934706196

`∩[A076270(n+1), A084182(n)]`
-/

namespace A103460.P9789179673934706196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076270 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084182 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103460.P9789179673934706196

namespace A103460

/-- `∩[A076270(n+1), A084182(n)]` -/
def P9789179673934706196.Spec : Prop :=
  ∀ n, (P9789179673934706196.a n : ℤ) = A103460 n

end A103460

/-! ## A103460.P17917821002608825798

`∩[A076288(n+1), A084182(n)]`
-/

namespace A103460.P17917821002608825798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084182 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103460.P17917821002608825798

namespace A103460

/-- `∩[A076288(n+1), A084182(n)]` -/
def P17917821002608825798.Spec : Prop :=
  ∀ n, (P17917821002608825798.a n : ℤ) = A103460 n

end A103460

/-! ## A103460.P8386135265377884358

`∩[A076288(n+1), A094388(n)]`
-/

namespace A103460.P8386135265377884358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A103460.P8386135265377884358

namespace A103460

/-- `∩[A076288(n+1), A094388(n)]` -/
def P8386135265377884358.Spec : Prop :=
  ∀ n, (P8386135265377884358.a n : ℤ) = A103460 n

end A103460

/-!
# A103461: a(n) = (-10)^n + 1 - 0^n.

The programs for A103461, the canonical program `A103461.P2425211347882231955` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103461 has offset 0).

The definition of A103461 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-10)^n+1-0^n` (program `A103461.P2425211347882231955`, by `A103461.P2425211347882231955.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103461.P4831491220359424986

`ogf((1+10x^2)/(1+9x-10x^2))`
-/

namespace A103461.P4831491220359424986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 10] [1, 9, -10] n

end

end A103461.P4831491220359424986

namespace A103461

/-- `ogf((1+10x^2)/(1+9x-10x^2))` -/
def P4831491220359424986.Spec : Prop :=
  ∀ n, P4831491220359424986.a n = A103461 n

/-- Found by the tactic `generating_function`. -/
theorem P4831491220359424986.correct : P4831491220359424986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103461, Nat.add_sub_cancel, A103461.P4831491220359424986.a, A103461.P2425211347882231955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103461

/-! ## A103461.P2425211347882231955

`(-10)^n+1-0^n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103461

/-- `(-10)^n+1-0^n` -/
def P2425211347882231955.Spec : Prop :=
  ∀ n, P2425211347882231955.a n = A103461 n

theorem P2425211347882231955.correct : P2425211347882231955.Spec := by
  intro n
  simp only [A103461]

end A103461

/-! ## A103461.P16645134995885624755

`or(1, (-10)^n)`
-/

namespace A103461.P16645134995885624755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((-10) ^ n)

end

end A103461.P16645134995885624755

namespace A103461

/-- `or(1, (-10)^n)` -/
def P16645134995885624755.Spec : Prop :=
  ∀ n, P16645134995885624755.a n = A103461 n

end A103461

/-! ## A103461.P13891340637672058124

`∑[ogf((1+10x^2)/(1+10x))]`
-/

namespace A103461.P13891340637672058124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 10] [1, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103461.P13891340637672058124

namespace A103461

/-- `∑[ogf((1+10x^2)/(1+10x))]` -/
def P13891340637672058124.Spec : Prop :=
  ∀ n, P13891340637672058124.a n = A103461 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13891340637672058124.correct : P13891340637672058124.Spec := by
  sequence_tactic Tactics.keepers_merged [A103461] [A103461.P13891340637672058124.f1, A103461.P13891340637672058124.a, A103461.P2425211347882231955.a] []

end A103461

/-! ## A103461.P14068845596773771643

`and((-10)^n, -2)+1`
-/

namespace A103461.P14068845596773771643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-10) ^ n) (-2) + 1

end

end A103461.P14068845596773771643

namespace A103461

/-- `and((-10)^n, -2)+1` -/
def P14068845596773771643.Spec : Prop :=
  ∀ n, P14068845596773771643.a n = A103461 n

end A103461

/-! ## A103461.P7579756699128571111

`∑[10*(char[2]-a(n-1))]` with `a(0)=1`
-/

namespace A103461.P7579756699128571111
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * (((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103461.P7579756699128571111

namespace A103461

/-- `∑[10*(char[2]-a(n-1))]` -/
def P7579756699128571111.Spec : Prop :=
  ∀ n, P7579756699128571111.a n = A103461 n

end A103461

/-! ## A103461.P9497536518026461174

`xor(1, (-10)^n*ceil(sin(n)²))`
-/

namespace A103461.P9497536518026461174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((-10) ^ n * ⌈Real.sin (n : ℝ) ^ 2⌉)

end

end A103461.P9497536518026461174

namespace A103461

/-- `xor(1, (-10)^n*ceil(sin(n)²))` -/
def P9497536518026461174.Spec : Prop :=
  ∀ n, P9497536518026461174.a n = A103461 n

end A103461

/-! ## A103461.P2044094568018319240

`xor((-10)^n, a(floor(acot(n)²)))` with `a(0)=1`
-/

namespace A103461.P2044094568018319240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor ((-10) ^ n) (a ⌊SequenceMachineLib.acot (n : ℝ) ^ 2⌋.toNat)

end

end A103461.P2044094568018319240

namespace A103461

/-- `xor((-10)^n, a(floor(acot(n)²)))` -/
def P2044094568018319240.Spec : Prop :=
  ∀ n, P2044094568018319240.a n = A103461 n

end A103461

/-!
# A103462: A triangle with palindromic cubes, read by rows.

The programs for A103462, the canonical program `A103462.P8764215070307129193` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103462 has offset 0).

The definition of A103462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4773 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103462.P234011587849132013

`char[comp[∑[n-1]]]+(n-C(∑[char[∑[n]]], 2))^(C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A103462.P234011587849132013
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ) : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f7 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ)

end

end A103462.P234011587849132013

namespace A103462

/-- `char[comp[∑[n-1]]]+(n-C(∑[char[∑[n]]], 2))^(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P234011587849132013.Spec : Prop :=
  ∀ n, P234011587849132013.a n = (A103462 n : ℚ)

end A103462

/-! ## A103462.P3831463494199242455

`A004248(n)+char[comp[∑[n-1]]]`
-/

namespace A103462.P3831463494199242455
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004248 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A103462.P3831463494199242455

namespace A103462

/-- `A004248(n)+char[comp[∑[n-1]]]` -/
def P3831463494199242455.Spec : Prop :=
  ∀ n, P3831463494199242455.a n = A103462 n

end A103462

/-! ## A103462.P8764215070307129193

`A023532(n)+A004248(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103462

/-- `A023532(n)+A004248(n)` -/
def P8764215070307129193.Spec : Prop :=
  ∀ n, P8764215070307129193.a n = A103462 n

theorem P8764215070307129193.correct : P8764215070307129193.Spec := by
  intro n
  simp only [A103462]

end A103462

/-! ## A103462.P12549418844842648708

`A123110(n+1)+A004248(n)`
-/

namespace A103462.P12549418844842648708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123110 (n + 1) + A004248 n

end

end A103462.P12549418844842648708

namespace A103462

/-- `A123110(n+1)+A004248(n)` -/
def P12549418844842648708.Spec : Prop :=
  ∀ n, P12549418844842648708.a n = A103462 n

end A103462

/-! ## A103462.P16240774569551328187

`A004248(n)+1-Δ[A003056(n)]`
-/

namespace A103462.P16240774569551328187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004248 n + 1 - (f1 (n + 1) - f1 n)

end

end A103462.P16240774569551328187

namespace A103462

/-- `A004248(n)+1-Δ[A003056(n)]` -/
def P16240774569551328187.Spec : Prop :=
  ∀ n, P16240774569551328187.a n = A103462 n

/-- Found by the tactic `unfold_references`. -/
theorem P16240774569551328187.correct : P16240774569551328187.Spec := by
  intro n
  simp only [A103462, Nat.add_sub_cancel, A103462.P16240774569551328187.f1, A103462.P16240774569551328187.a, A103462.P8764215070307129193.a, A003056, A003056.P5318256527314048597.a, A004248, A004248.P16023718882041671071.a, A023532, A023532.P12646681522116481213.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A103462

/-! ## A103462.P13641709950075967289

`A003992(∑[2*n]%comp[∑[n]])+char[comp[∑[n-1]]]`
-/

namespace A103462.P13641709950075967289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f6 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f5 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003992 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) + ((if ∃ j, f4 j = n then 1 else 0 : ℕ) : ℤ)

end

end A103462.P13641709950075967289

namespace A103462

/-- `A003992(∑[2*n]%comp[∑[n]])+char[comp[∑[n-1]]]` -/
def P13641709950075967289.Spec : Prop :=
  ∀ n, P13641709950075967289.a n = A103462 n

end A103462

/-!
# A103464: Number of polyominoes consisting of n regular unit heptagons.

The programs for A103464, there is no canonical definition to state claims against.
-/

/-! ## A103464.P5268533961227902528

`A103465(n+1)+A069905(A014381(n))`
-/

namespace A103464.P5268533961227902528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103465 (n + 1) + A069905 (A014381 n).toNat

end

end A103464.P5268533961227902528

/-! ## A103464.P10630581344016088250

`A103465(n+1)+A019472(A014376(3*n))`
-/

namespace A103464.P10630581344016088250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103465 (n + 1) + A019472 (A014376 (3 * n)).toNat

end

end A103464.P10630581344016088250

/-! ## A103464.P10831032771083431746

`A069905(A014381(n))+A003074(A105484(n+4))+1`
-/

namespace A103464.P10831032771083431746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (A014381 n).toNat + (A003074 (A105484 (n + 4)).toNat + 1)

end

end A103464.P10831032771083431746

/-!
# A103465: Number of polyominoes that can be formed from n regular unit pentagons (or polypents of order n).

The programs for A103465, there is no canonical definition to state claims against.
-/

/-! ## A103465.P14476701872338318397

`A003074(A105484(n+4))+1`
-/

namespace A103465.P14476701872338318397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003074 (A105484 (n + 4)).toNat + 1

end

end A103465.P14476701872338318397

/-! ## A103465.P11460371735875192219

`A360665(A113984(n))+A356933(n)`
-/

namespace A103465.P11460371735875192219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360665 (A113984 n).toNat + A356933 n

end

end A103465.P11460371735875192219

/-! ## A103465.P5257358417630126650

`∑[A133430(A086581(n)+A045931(n))]`
-/

namespace A103465.P5257358417630126650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133430 (A086581 n + A045931 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103465.P5257358417630126650

/-!
# A103466: Number of polyominoes consisting of n regular unit octagons.

The programs for A103466, there is no canonical definition to state claims against.
-/

/-! ## A103466.P7612181184464354169

`A008619(A165489(n+2)-A098479(n))`
-/

namespace A103466.P7612181184464354169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A165489 (n + 2) - A098479 n).toNat

end

end A103466.P7612181184464354169

/-! ## A103466.P14385332678164566685

`floor(root(A005893(n^n), 3))`
-/

namespace A103466.P14385332678164566685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005893 (n ^ n) : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A103466.P14385332678164566685

/-!
# A103467: Number of polyominoes consisting of n regular unit 9-gons.

The programs for A103467, there is no canonical definition to state claims against.
-/

/-! ## A103467.P2004888887639370418

`A195072(A270229(n))`
-/

namespace A103467.P2004888887639370418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195072 (A270229 n).toNat

end

end A103467.P2004888887639370418

/-! ## A103467.P17188967242555604734

`A193231(A386452(n))`
-/

namespace A103467.P17188967242555604734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A386452 n).toNat

end

end A103467.P17188967242555604734

/-!
# A103468: Number of polyominoes consisting of n regular unit 10-gons.

The programs for A103468, there is no canonical definition to state claims against.
-/

/-! ## A103468.P1269287365878128104

`A002264(or(3, A307442(n))+n)`
-/

namespace A103468.P1269287365878128104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (Int.lor 3 (A307442 n) + (n : ℤ)).toNat

end

end A103468.P1269287365878128104

/-! ## A103468.P8424859419551749999

`A138999(∑[∑[A020063(n+4)]+1]+1)`
-/

namespace A103468.P8424859419551749999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020063 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138999 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A103468.P8424859419551749999

/-!
# A103469: Number of polyominoes consisting of 3 regular unit n-gons.

The programs for A103469, the canonical program `A103469.P5517077262006689846` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103469 has offset 3).

The definition of A103469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103469.P5517077262006689846

`floor((n+1)/2)-floor((n+2)/6)+1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103469

/-- `floor((n+1)/2)-floor((n+2)/6)+1` -/
def P5517077262006689846.Spec : Prop :=
  ∀ n, P5517077262006689846.a n = A103469 (n + 3)

theorem P5517077262006689846.correct : P5517077262006689846.Spec := by
  intro n
  simp only [A103469, Nat.add_sub_cancel]

end A103469

/-! ## A103469.P12240810875394248179

`ogf((1+x+x^3-x^4+x^5-x^6)/(1-x-x^6+x^7))`
-/

namespace A103469.P12240810875394248179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 1, -1, 1, -1] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A103469.P12240810875394248179

namespace A103469

/-- `ogf((1+x+x^3-x^4+x^5-x^6)/(1-x-x^6+x^7))` -/
def P12240810875394248179.Spec : Prop :=
  ∀ n, P12240810875394248179.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P2593961216925724687

`ceil(xor(1, 3+n)/3)`
-/

namespace A103469.P2593961216925724687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (3 + n) : ℚ) / 3⌉

end

end A103469.P2593961216925724687

namespace A103469

/-- `ceil(xor(1, 3+n)/3)` -/
def P2593961216925724687.Spec : Prop :=
  ∀ n, P2593961216925724687.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P1320139056528721720

`floor(xor(1, 5+n)/3)`
-/

namespace A103469.P1320139056528721720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (5 + n) : ℚ) / 3⌋

end

end A103469.P1320139056528721720

namespace A103469

/-- `floor(xor(1, 5+n)/3)` -/
def P1320139056528721720.Spec : Prop :=
  ∀ n, P1320139056528721720.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P14031800272181306274

`1-floor(xor(1, -n)/3)`
-/

namespace A103469.P14031800272181306274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊(Int.xor 1 (-(n : ℤ)) : ℚ) / 3⌋

end

end A103469.P14031800272181306274

namespace A103469

/-- `1-floor(xor(1, -n)/3)` -/
def P14031800272181306274.Spec : Prop :=
  ∀ n, P14031800272181306274.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P8432738959382995462

`round(xor(1, n+1)/3)+1`
-/

namespace A103469.P8432738959382995462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (n + 1) : ℚ) / 3) + 1

end

end A103469.P8432738959382995462

namespace A103469

/-- `round(xor(1, n+1)/3)+1` -/
def P8432738959382995462.Spec : Prop :=
  ∀ n, P8432738959382995462.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P8788538668003027437

`floor(∑[2-a(n-1)]/3)` with `a(0)=4, a(1)=3`
-/

namespace A103469.P8788538668003027437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 3] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A103469.P8788538668003027437

namespace A103469

/-- `floor(∑[2-a(n-1)]/3)` -/
def P8788538668003027437.Spec : Prop :=
  ∀ n, P8788538668003027437.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P192677319160644496

`ceil((2*and(1, n)+n+2)/3)`
-/

namespace A103469.P192677319160644496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * Nat.land 1 n + (n + 2) : ℚ) / 3⌉

end

end A103469.P192677319160644496

namespace A103469

/-- `ceil((2*and(1, n)+n+2)/3)` -/
def P192677319160644496.Spec : Prop :=
  ∀ n, P192677319160644496.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P11314792214065046806

`floor(n+2-2*or(1, n)/3)`
-/

namespace A103469.P11314792214065046806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) - (2 * Nat.lor 1 n : ℚ) / 3⌋

end

end A103469.P11314792214065046806

namespace A103469

/-- `floor(n+2-2*or(1, n)/3)` -/
def P11314792214065046806.Spec : Prop :=
  ∀ n, P11314792214065046806.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P3278486724085099503

`round((2*and(1, n)+n+3)/3)`
-/

namespace A103469.P3278486724085099503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * Nat.land 1 n + (n + 3) : ℚ) / 3)

end

end A103469.P3278486724085099503

namespace A103469

/-- `round((2*and(1, n)+n+3)/3)` -/
def P3278486724085099503.Spec : Prop :=
  ∀ n, P3278486724085099503.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P5457436489927988884

`n+2-ceil(2*or(1, n)/3)`
-/

namespace A103469.P5457436489927988884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ⌈(2 * Nat.lor 1 n : ℚ) / 3⌉

end

end A103469.P5457436489927988884

namespace A103469

/-- `n+2-ceil(2*or(1, n)/3)` -/
def P5457436489927988884.Spec : Prop :=
  ∀ n, P5457436489927988884.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P4259197334946410494

`round(n+2-or(3, 2*n)/3)`
-/

namespace A103469.P4259197334946410494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 2 : ℚ) - (Nat.lor 3 (2 * n) : ℚ) / 3)

end

end A103469.P4259197334946410494

namespace A103469

/-- `round(n+2-or(3, 2*n)/3)` -/
def P4259197334946410494.Spec : Prop :=
  ∀ n, P4259197334946410494.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P2005791058481370185

`floor((and(3, 2*n+1)+n+3)/3)`
-/

namespace A103469.P2005791058481370185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land 3 (2 * n + 1) + (n + 3) : ℚ) / 3⌋

end

end A103469.P2005791058481370185

namespace A103469

/-- `floor((and(3, 2*n+1)+n+3)/3)` -/
def P2005791058481370185.Spec : Prop :=
  ∀ n, P2005791058481370185.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P7207802322761262077

`A086161(xor(1, n+1))`
-/

namespace A103469.P7207802322761262077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086161 (Nat.xor 1 (n + 1))

end

end A103469.P7207802322761262077

namespace A103469

/-- `A086161(xor(1, n+1))` -/
def P7207802322761262077.Spec : Prop :=
  ∀ n, P7207802322761262077.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P3722619191777544398

`Δ[∑[A285870(n)]+n]`
-/

namespace A103469.P3722619191777544398
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285870 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A103469.P3722619191777544398

namespace A103469

/-- `Δ[∑[A285870(n)]+n]` -/
def P3722619191777544398.Spec : Prop :=
  ∀ n, P3722619191777544398.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P16235146722260377302

`A008619(A285872(n+1))`
-/

namespace A103469.P16235146722260377302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A285872 (n + 1)).toNat

end

end A103469.P16235146722260377302

namespace A103469

/-- `A008619(A285872(n+1))` -/
def P16235146722260377302.Spec : Prop :=
  ∀ n, P16235146722260377302.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P2198735105413463472

`A008620(A103889(n+2))`
-/

namespace A103469.P2198735105413463472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A103889 (n + 2)).toNat

end

end A103469.P2198735105413463472

namespace A103469

/-- `A008620(A103889(n+2))` -/
def P2198735105413463472.Spec : Prop :=
  ∀ n, P2198735105413463472.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P11598028350394928356

`A341307(n+3)`
-/

namespace A103469.P11598028350394928356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341307 (n + 3)

end

end A103469.P11598028350394928356

namespace A103469

/-- `A341307(n+3)` -/
def P11598028350394928356.Spec : Prop :=
  ∀ n, P11598028350394928356.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P3335887483469797799

`A002264(A070365(n)+n+2)`
-/

namespace A103469.P3335887483469797799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A070365 n + (n + 2 : ℤ)).toNat

end

end A103469.P3335887483469797799

namespace A103469

/-- `A002264(A070365(n)+n+2)` -/
def P3335887483469797799.Spec : Prop :=
  ∀ n, P3335887483469797799.a n = A103469 (n + 3)

end A103469

/-! ## A103469.P10086980328604520118

`A026806(A042948(n+1))`
-/

namespace A103469.P10086980328604520118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026806 (A042948 (n + 1)).toNat

end

end A103469.P10086980328604520118

namespace A103469

/-- `A026806(A042948(n+1))` -/
def P10086980328604520118.Spec : Prop :=
  ∀ n, P10086980328604520118.a n = A103469 (n + 3)

end A103469

/-!
# A103474: Numerators of the raw moments of the distribution of areas for triangles picked at random in a triangle of unit area.

The programs for A103474, there is no canonical definition to state claims against.
-/

/-! ## A103474.P1848652925817657999

`A008364(floor(n*gcd(2, n%3)/3)^∑{d}[n, #%#²])`
-/

namespace A103474.P1848652925817657999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008364 (⌊(n : ℚ) * ((Nat.gcd 2 (n % 3) : ℚ) / 3)⌋ ^ (∑ d ∈ Nat.divisors (f1 n), d % d ^ 2)).toNat

end

end A103474.P1848652925817657999

/-! ## A103474.P302544635406229088

`A284254(3*A261498(n))`
-/

namespace A103474.P302544635406229088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284254 (3 * A261498 n).toNat

end

end A103474.P302544635406229088

/-!
# A103477: Positive integers k for which 1 + 3*2^(k+2) divides the Fermat number 1 + 2^(2^k).

The programs for A103477, there is no canonical definition to state claims against.
-/

/-! ## A103477.P10365148502474669733

`A204620(A006254(n+1))-2`
-/

namespace A103477.P10365148502474669733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204620 (A006254 (n + 1)).toNat - 2

end

end A103477.P10365148502474669733

/-!
# A103478: Positive integers k for which 1 + 5*2^(k+2) divides the Fermat number 1 + 2^2^k.

The programs for A103478, there is no canonical definition to state claims against.
-/

/-! ## A103478.P14681952933141537660

`A226366(A047317(n+1))-2`
-/

namespace A103478.P14681952933141537660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226366 (A047317 (n + 1)).toNat - 2

end

end A103478.P14681952933141537660

/-!
# A103480: Row sums of A103462.

The programs for A103480, there is no canonical definition to state claims against.
-/

/-! ## A103480.P4552002222552469260

`A101494(∑[n])+n`
-/

namespace A103480.P4552002222552469260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101494 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A103480.P4552002222552469260

/-! ## A103480.P6586952599376713757

`A026898(log2(ceil(2^(n-1))))+n`
-/

namespace A103480.P6586952599376713757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026898 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat + (n : ℤ)

end

end A103480.P6586952599376713757

/-! ## A103480.P5307493520301093531

`A003101(record[lcm(2, n)/2]-n)+n+1`
-/

namespace A103480.P5307493520301093531
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003101 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℚ))).toNat + (n + 1 : ℤ)

end

end A103480.P5307493520301093531

/-! ## A103480.P4777997428290300033

`A003101(A289207(n+1))+n+1`
-/

namespace A103480.P4777997428290300033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003101 (A289207 (n + 1)).toNat + (n + 1 : ℤ)

end

end A103480.P4777997428290300033

/-! ## A103480.P8973528650780007170

`A287216(∑[n+2]-1)+n`
-/

namespace A103480.P8973528650780007170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287216 (∑ j ∈ Finset.range (n + 1), f1 j - 1) + (n : ℤ)

end

end A103480.P8973528650780007170

/-! ## A103480.P13653580822048793746

`A351339(A165157(2*n+1))+n`
-/

namespace A103480.P13653580822048793746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351339 (A165157 (2 * n + 1)).toNat + (n : ℤ)

end

end A103480.P13653580822048793746

/-!
# A103481: Diagonal sums of A103462.

The programs for A103481, the canonical program `A103481.P17143299057850597047` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103481 has offset 0).

The definition of A103481 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A103481.P17143299057850597047

`ceil(A104872(n)+n/2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103481

/-- `ceil(A104872(n)+n/2)` -/
def P17143299057850597047.Spec : Prop :=
  ∀ n, P17143299057850597047.a n = A103481 n

theorem P17143299057850597047.correct : P17143299057850597047.Spec := by
  intro n
  simp only [A103481]

end A103481

/-! ## A103481.P3378938215893010997

`A110654(n)+A104872(n)`
-/

namespace A103481.P3378938215893010997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A104872 n

end

end A103481.P3378938215893010997

namespace A103481

/-- `A110654(n)+A104872(n)` -/
def P3378938215893010997.Spec : Prop :=
  ∀ n, P3378938215893010997.a n = A103481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3378938215893010997.correct : P3378938215893010997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103481] [A103481.P3378938215893010997.a, A103481.P17143299057850597047.a] [A104872, A104872.P17419359313343843010.f1, A104872.P17419359313343843010.a, A110654, A110654.P360289776162656549.a]

end A103481

/-! ## A103481.P12104982350442575850

`A104872(n)+abs(A001057(n))`
-/

namespace A103481.P12104982350442575850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104872 n + |A001057 n|

end

end A103481.P12104982350442575850

namespace A103481

/-- `A104872(n)+abs(A001057(n))` -/
def P12104982350442575850.Spec : Prop :=
  ∀ n, P12104982350442575850.a n = A103481 n

end A103481

/-! ## A103481.P9477367368119671376

`A104872(n)+log2(A060546(n))`
-/

namespace A103481.P9477367368119671376
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A104872 n : ℝ) + Real.logb 2 (A060546 n : ℝ)

end

end A103481.P9477367368119671376

namespace A103481

/-- `A104872(n)+log2(A060546(n))` -/
def P9477367368119671376.Spec : Prop :=
  ∀ n, P9477367368119671376.a n = (A103481 n : ℝ)

end A103481

/-! ## A103481.P8989855989068261171

`A104872(n)+∑[A000035(n)]`
-/

namespace A103481.P8989855989068261171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104872 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103481.P8989855989068261171

namespace A103481

/-- `A104872(n)+∑[A000035(n)]` -/
def P8989855989068261171.Spec : Prop :=
  ∀ n, P8989855989068261171.a n = A103481 n

end A103481

/-!
# A103484: Triangle read by rows: T(n,k) is the coefficient of t^k (k >= 1) in the polynomial P[n,t] defined by P[1,t] = P[2,t] = t, P[n,t] = P[n-1,t] + P^2[n-2,t].

The programs for A103484, there is no canonical definition to state claims against.
-/

/-! ## A103484.P13217899323566496051

`A090418(A027561(n))+A047130(n)`
-/

namespace A103484.P13217899323566496051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090418 (A027561 n).toNat + A047130 n

end

end A103484.P13217899323566496051

/-! ## A103484.P15440827382210311976

`A233836(A119468(n)+A001045(n))`
-/

namespace A103484.P15440827382210311976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233836 (A119468 n + A001045 n).toNat

end

end A103484.P15440827382210311976

/-! ## A103484.P13373159002721161444

`gcd(A088975(A329141(n+1)), A153199(n))`
-/

namespace A103484.P13373159002721161444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A088975 (A329141 (n + 1)).toNat) (A153199 n)

end

end A103484.P13373159002721161444

/-! ## A103484.P5306228687504949003

`A202853(or(A202816(n+1), A202853(n+1)))`
-/

namespace A103484.P5306228687504949003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202853 (Int.lor (A202816 (n + 1)) (A202853 (n + 1))).toNat

end

end A103484.P5306228687504949003

/-!
# A103485: Expansion of (7 +4*x -5*x^2 -7*x^3) / ((1-x)*(1-x^2-x^3)).

The programs for A103485, the canonical program `A103485.P11977516538508407299` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103485 has offset 0).

The definition of A103485 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((7+4x-5x^2-7x^3)/(1-x-x^2+x^4))` (program `A103485.P11977516538508407299`, by `A103485.P11977516538508407299.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103485.P11977516538508407299

`ogf((7+4x-5x^2-7x^3)/(1-x-x^2+x^4))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103485

/-- `ogf((7+4x-5x^2-7x^3)/(1-x-x^2+x^4))` -/
def P11977516538508407299.Spec : Prop :=
  ∀ n, P11977516538508407299.a n = A103485 n

theorem P11977516538508407299.correct : P11977516538508407299.Spec := by
  intro n
  simp only [A103485]

end A103485

/-! ## A103485.P1394639557926019150

`a(n-2)+a(n-3)-1` with `a(0)=7, a(1)=11, a(2)=13`
-/

namespace A103485.P1394639557926019150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 11, 13] fun n a =>
  a (n - 2) + a (n - 3) - 1

end

end A103485.P1394639557926019150

namespace A103485

/-- `a(n-2)+a(n-3)-1` -/
def P1394639557926019150.Spec : Prop :=
  ∀ n, P1394639557926019150.a n = A103485 n

/-- Found by the tactic `generating_function`. -/
theorem P1394639557926019150.correct : P1394639557926019150.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103485, Nat.add_sub_cancel, A103485.P1394639557926019150.a, A103485.P11977516538508407299.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A103485

/-! ## A103485.P14606937127113438196

`A020720(n)+Δ[A182097(n)]+1`
-/

namespace A103485.P14606937127113438196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020720 n + (f1 (n + 1) - f1 n + 1)

end

end A103485.P14606937127113438196

namespace A103485

/-- `A020720(n)+Δ[A182097(n)]+1` -/
def P14606937127113438196.Spec : Prop :=
  ∀ n, P14606937127113438196.a n = A103485 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14606937127113438196.correct : P14606937127113438196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103485] [A103485.P14606937127113438196.f1, A103485.P14606937127113438196.a, A103485.P11977516538508407299.a] [A020720, A020720.P1303832423754234733.a, A182097, A182097.P4426029162727447789.a]

end A103485

/-! ## A103485.P15394089823415516292

`A052954(n+10)+Δ[A052954(n)]`
-/

namespace A103485.P15394089823415516292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (n + 10) + (f1 (n + 1) - f1 n)

end

end A103485.P15394089823415516292

namespace A103485

/-- `A052954(n+10)+Δ[A052954(n)]` -/
def P15394089823415516292.Spec : Prop :=
  ∀ n, P15394089823415516292.a n = A103485 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15394089823415516292.correct : P15394089823415516292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103485, Nat.add_sub_cancel, A103485.P15394089823415516292.f1, A103485.P15394089823415516292.a, A103485.P11977516538508407299.a, A052954, A052954.P2225336564007639036.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [7, 4, -5, -7] [1, -1, -1, 0, 1] [1] [1, -1, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [2, -1, -1, -1] [1, -1, -1, 0, 1] [1] [1, -1, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -1, -1, -1] [1, -1, -1, 0, 1] [1] [1, -1, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, -1, -1, -1] [1, -1, -1, 0, 1] [1] [1, -1, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A103485

/-! ## A103485.P306949937179597049

`A078027(n+1)+A020720(n)+1`
-/

namespace A103485.P306949937179597049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 1) + (A020720 n + 1)

end

end A103485.P306949937179597049

namespace A103485

/-- `A078027(n+1)+A020720(n)+1` -/
def P306949937179597049.Spec : Prop :=
  ∀ n, P306949937179597049.a n = A103485 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P306949937179597049.correct : P306949937179597049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103485] [A103485.P306949937179597049.a, A103485.P11977516538508407299.a] [A020720, A020720.P1303832423754234733.a, A078027, A078027.P18304454840992456444.a]

end A103485

/-! ## A103485.P10805313324964589633

`A001608(n+7)+1-A000931(n)`
-/

namespace A103485.P10805313324964589633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001608 (n + 7) + (1 - A000931 n)

end

end A103485.P10805313324964589633

namespace A103485

/-- `A001608(n+7)+1-A000931(n)` -/
def P10805313324964589633.Spec : Prop :=
  ∀ n, P10805313324964589633.a n = A103485 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10805313324964589633.correct : P10805313324964589633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103485] [A103485.P10805313324964589633.a, A103485.P11977516538508407299.a] [A000931, A000931.P8773435820604439870.a, A001608, A001608.P2790496269249641655.a]

end A103485

/-! ## A103485.P14472890496994010243

`A078027(n+1)+A096231(n+3)+1`
-/

namespace A103485.P14472890496994010243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 1) + (A096231 (n + 3) + 1)

end

end A103485.P14472890496994010243

namespace A103485

/-- `A078027(n+1)+A096231(n+3)+1` -/
def P14472890496994010243.Spec : Prop :=
  ∀ n, P14472890496994010243.a n = A103485 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14472890496994010243.correct : P14472890496994010243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A103485] [A103485.P14472890496994010243.a, A103485.P11977516538508407299.a] [A078027, A078027.P18304454840992456444.a, A096231, A096231.P7992843961940252193.a]

end A103485

/-!
# A103486: a(0)=7, a(1)=11, a(2)=13, a(3)=17; then a(n) = a(n-1)+a(n-3)-a(n-4).

The programs for A103486, the canonical program `A103486.P13901029985404694274` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103486 has offset 0).

The definition of A103486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)-a(n-4)` (program `A103486.P13901029985404694274`, by `A103486.P13901029985404694274.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A103486.P5282406112860955297

`ogf((7+4x+2x^2-3x^3)/(1-x-x^3+x^4))`
-/

namespace A103486.P5282406112860955297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 4, 2, -3] [1, -1, 0, -1, 1] n

end

end A103486.P5282406112860955297

namespace A103486

/-- `ogf((7+4x+2x^2-3x^3)/(1-x-x^3+x^4))` -/
def P5282406112860955297.Spec : Prop :=
  ∀ n, P5282406112860955297.a n = A103486 n

/-- Found by the tactic `generating_function`. -/
theorem P5282406112860955297.correct : P5282406112860955297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A103486, Nat.add_sub_cancel, A103486.P5282406112860955297.a, A103486.P13901029985404694274.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A103486

/-! ## A103486.P13901029985404694274

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=7, a(1)=11, a(2)=13, a(3)=17`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103486

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P13901029985404694274.Spec : Prop :=
  ∀ n, P13901029985404694274.a n = A103486 n

theorem P13901029985404694274.correct : P13901029985404694274.Spec := by
  intro n
  simp only [A103486]

end A103486

/-! ## A103486.P16249420000003799871

`10+a(n-3)` with `a(0)=7, a(1)=11, a(2)=13`
-/

namespace A103486.P16249420000003799871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7, 11, 13] fun n a =>
  10 + a (n - 3)

end

end A103486.P16249420000003799871

namespace A103486

/-- `10+a(n-3)` -/
def P16249420000003799871.Spec : Prop :=
  ∀ n, (P16249420000003799871.a n : ℤ) = A103486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16249420000003799871.correct : P16249420000003799871.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P16249420000003799871.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P14941705017120582032

`∑[4/(n%3)!]+3`
-/

namespace A103486.P14941705017120582032
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (Nat.factorial (n % 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A103486.P14941705017120582032

namespace A103486

/-- `∑[4/(n%3)!]+3` -/
def P14941705017120582032.Spec : Prop :=
  ∀ n, P14941705017120582032.a n = (A103486 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P14941705017120582032.correct : P14941705017120582032.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P14941705017120582032.f1, A103486.P14941705017120582032.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P6851172864420678760

`∑[abs(a(n-3))]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`
-/

namespace A103486.P6851172864420678760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P6851172864420678760

namespace A103486

/-- `∑[abs(a(n-3))]` -/
def P6851172864420678760.Spec : Prop :=
  ∀ n, (P6851172864420678760.a n : ℤ) = A103486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6851172864420678760.correct : P6851172864420678760.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P6851172864420678760.f1, A103486.P6851172864420678760.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P17172488233866926675

`∑[dr(a(n-3))]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`
-/

namespace A103486.P17172488233866926675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P17172488233866926675

namespace A103486

/-- `∑[dr(a(n-3))]` -/
def P17172488233866926675.Spec : Prop :=
  ∀ n, (P17172488233866926675.a n : ℤ) = A103486 n

end A103486

/-! ## A103486.P8962134993245774000

`∑[floor(a(n-3))]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A103486.P8962134993245774000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P8962134993245774000

namespace A103486

/-- `∑[floor(a(n-3))]` -/
def P8962134993245774000.Spec : Prop :=
  ∀ n, (P8962134993245774000.a n : ℤ) = A103486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8962134993245774000.correct : P8962134993245774000.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P8962134993245774000.f1, A103486.P8962134993245774000.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P8806986759522650798

`∑[ceil(a(n-3))]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`

`ceil` is left out, it is the identity on integers.
-/

namespace A103486.P8806986759522650798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P8806986759522650798

namespace A103486

/-- `∑[ceil(a(n-3))]` -/
def P8806986759522650798.Spec : Prop :=
  ∀ n, (P8806986759522650798.a n : ℤ) = A103486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8806986759522650798.correct : P8806986759522650798.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P8806986759522650798.f1, A103486.P8806986759522650798.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P1876126399559754141

`∑[5-gcd(3, n+1)]+3`
-/

namespace A103486.P1876126399559754141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (Nat.gcd 3 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A103486.P1876126399559754141

namespace A103486

/-- `∑[5-gcd(3, n+1)]+3` -/
def P1876126399559754141.Spec : Prop :=
  ∀ n, P1876126399559754141.a n = A103486 n

end A103486

/-! ## A103486.P12514785082109047689

`or(1, floor(10*(n+2)/3))`
-/

namespace A103486.P12514785082109047689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊10 * ((n + 2 : ℚ) / 3)⌋

end

end A103486.P12514785082109047689

namespace A103486

/-- `or(1, floor(10*(n+2)/3))` -/
def P12514785082109047689.Spec : Prop :=
  ∀ n, P12514785082109047689.a n = A103486 n

end A103486

/-! ## A103486.P10580135921091674924

`∑[gcd(4, a(n-3))]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`
-/

namespace A103486.P10580135921091674924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  Nat.gcd 4 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P10580135921091674924

namespace A103486

/-- `∑[gcd(4, a(n-3))]` -/
def P10580135921091674924.Spec : Prop :=
  ∀ n, (P10580135921091674924.a n : ℤ) = A103486 n

end A103486

/-! ## A103486.P13087048090791482620

`∑[a(n-3)%5]` with `a(0)=7, a(1)=4, a(2)=2, a(3)=4`
-/

namespace A103486.P13087048090791482620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4, 2, 4] fun n f1 =>
  f1 (n - 3) % 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A103486.P13087048090791482620

namespace A103486

/-- `∑[a(n-3)%5]` -/
def P13087048090791482620.Spec : Prop :=
  ∀ n, (P13087048090791482620.a n : ℤ) = A103486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13087048090791482620.correct : P13087048090791482620.Spec := by
  sequence_tactic Tactics.keepers_merged [A103486] [A103486.P13087048090791482620.f1, A103486.P13087048090791482620.a, A103486.P13901029985404694274.a] []

end A103486

/-! ## A103486.P15857436049223628954

`2*∑[((n+1)²+1)%3]+3`
-/

namespace A103486.P15857436049223628954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + 1) % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 3

end

end A103486.P15857436049223628954

namespace A103486

/-- `2*∑[((n+1)²+1)%3]+3` -/
def P15857436049223628954.Spec : Prop :=
  ∀ n, (P15857436049223628954.a n : ℤ) = A103486 n

end A103486

/-! ## A103486.P6530599022980325127

`2*(2*(n+1)-ceil((n-1)/3))+3`
-/

namespace A103486.P6530599022980325127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((2 * (n + 1) : ℤ) - ⌈((n : ℤ) - 1 : ℚ) / 3⌉) + 3

end

end A103486.P6530599022980325127

namespace A103486

/-- `2*(2*(n+1)-ceil((n-1)/3))+3` -/
def P6530599022980325127.Spec : Prop :=
  ∀ n, P6530599022980325127.a n = A103486 n

end A103486

/-! ## A103486.P13944327642143681767

`A045572(A042965(n+2)+2)`
-/

namespace A103486.P13944327642143681767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045572 (A042965 (n + 2) + 2).toNat

end

end A103486.P13944327642143681767

namespace A103486

/-- `A045572(A042965(n+2)+2)` -/
def P13944327642143681767.Spec : Prop :=
  ∀ n, P13944327642143681767.a n = A103486 n

end A103486

/-! ## A103486.P9856608456198097734

`A020742(A047222(n+1))`
-/

namespace A103486.P9856608456198097734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 (A047222 (n + 1)).toNat

end

end A103486.P9856608456198097734

namespace A103486

/-- `A020742(A047222(n+1))` -/
def P9856608456198097734.Spec : Prop :=
  ∀ n, P9856608456198097734.a n = A103486 n

end A103486

/-! ## A103486.P4770548762891033831

`A005818(A047212(n+2))`
-/

namespace A103486.P4770548762891033831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (A047212 (n + 2)).toNat

end

end A103486.P4770548762891033831

namespace A103486

/-- `A005818(A047212(n+2))` -/
def P4770548762891033831.Spec : Prop :=
  ∀ n, P4770548762891033831.a n = A103486 n

end A103486

/-! ## A103486.P2949602676303004096

`A005408(A005408(n+1)-A002264(n+1))`
-/

namespace A103486.P2949602676303004096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A005408 (n + 1) - A002264 (n + 1)).toNat

end

end A103486.P2949602676303004096

namespace A103486

/-- `A005408(A005408(n+1)-A002264(n+1))` -/
def P2949602676303004096.Spec : Prop :=
  ∀ n, P2949602676303004096.a n = A103486 n

end A103486

/-! ## A103486.P8792582676398971320

`A130773(A047399(n+2)-n)`
-/

namespace A103486.P8792582676398971320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (A047399 (n + 2) - (n : ℤ)).toNat

end

end A103486.P8792582676398971320

namespace A103486

/-- `A130773(A047399(n+2)-n)` -/
def P8792582676398971320.Spec : Prop :=
  ∀ n, P8792582676398971320.a n = A103486 n

end A103486

/-! ## A103486.P9987618786504167589

`A004273(A103517(n+1)-A002264(n+1))`
-/

namespace A103486.P9987618786504167589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A103517 (n + 1) - A002264 (n + 1)).toNat

end

end A103486.P9987618786504167589

namespace A103486

/-- `A004273(A103517(n+1)-A002264(n+1))` -/
def P9987618786504167589.Spec : Prop :=
  ∀ n, P9987618786504167589.a n = A103486 n

end A103486

/-!
# A103487: a(0)=7; a(1)=11; a(2)=13; a(3)=17; a(n) = |a(n-2)+a(n-3)-a(n-4)|.

The programs for A103487, the canonical program `A103487.P5387944213616529390` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103487 has offset 0).

The definition of A103487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103487.P5387944213616529390

`abs(a(n-2)+a(n-3)-a(n-4))` with `a(0)=7, a(1)=11, a(2)=13, a(3)=17`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A103487

/-- `abs(a(n-2)+a(n-3)-a(n-4))` -/
def P5387944213616529390.Spec : Prop :=
  ∀ n, P5387944213616529390.a n = A103487 n

theorem P5387944213616529390.correct : P5387944213616529390.Spec := by
  intro n
  simp only [A103487]

end A103487

/-!
# A103488: a(n) = 2^(n^2-1).

The programs for A103488, the canonical program `A103488.P11156896087871937604` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A103488 has offset 1).

The definition of A103488 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A103488.P13924551596896609229

`2^((n+1)²-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A103488.P13924551596896609229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (((n + 1) ^ 2 : ℤ) - 1 : ℤ)

end

end A103488.P13924551596896609229

namespace A103488

/-- `2^((n+1)²-1)` -/
def P13924551596896609229.Spec : Prop :=
  ∀ n, P13924551596896609229.a n = (A103488 (n + 1) : ℚ)

end A103488

/-! ## A103488.P11156896087871937604

`A000079(A005563(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A103488

/-- `A000079(A005563(n))` -/
def P11156896087871937604.Spec : Prop :=
  ∀ n, P11156896087871937604.a n = A103488 (n + 1)

theorem P11156896087871937604.correct : P11156896087871937604.Spec := by
  intro n
  simp only [A103488, Nat.add_sub_cancel]

end A103488

/-! ## A103488.P2590496127356672667

`A011782(A000290(n+1))`
-/

namespace A103488.P2590496127356672667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A000290 (n + 1)).toNat

end

end A103488.P2590496127356672667

namespace A103488

/-- `A011782(A000290(n+1))` -/
def P2590496127356672667.Spec : Prop :=
  ∀ n, P2590496127356672667.a n = A103488 (n + 1)

end A103488

/-! ## A103488.P9761785033469915885

`record[2*T(n-1,k)]^n` with `a(0)=4`
-/

namespace A103488.P9761785033469915885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ n

end

end A103488.P9761785033469915885

namespace A103488

/-- `record[2*T(n-1,k)]^n` -/
def P9761785033469915885.Spec : Prop :=
  ∀ n, (P9761785033469915885.a n : ℤ) = A103488 (n + 1)

end A103488

/-! ## A103488.P3408489375807618642

`record[2*T(n-1,k-1)]^n` with `a(0)=4`
-/

namespace A103488.P3408489375807618642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ n

end

end A103488.P3408489375807618642

namespace A103488

/-- `record[2*T(n-1,k-1)]^n` -/
def P3408489375807618642.Spec : Prop :=
  ∀ n, (P3408489375807618642.a n : ℤ) = A103488 (n + 1)

end A103488

/-!
# A103489: Multiplicative suborder of 3 (mod n) = sord(3, n).

The programs for A103489, there is no canonical definition to state claims against.
-/

/-! ## A103489.P5824648598211290318

`A057526(A214246(2*(n+2))^A057526(n+1))`
-/

namespace A103489.P5824648598211290318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057526 (SequenceMachineLib.roundAway ((A214246 (2 * (n + 2)) : ℚ) ^ (A057526 (n + 1) : ℤ))).toNat

end

end A103489.P5824648598211290318

/-! ## A103489.P8686641502877641660

`A005385(n+1)%A372433(A121340(n))`
-/

namespace A103489.P8686641502877641660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005385 (n + 1)) (A372433 (A121340 n).toNat)

end

end A103489.P8686641502877641660

/-!
# A103490: Smallest integer greater than or equal to imaginary part of zeros of Riemann zeta function which is prime.

The programs for A103490, there is no canonical definition to state claims against.
-/

/-! ## A103490.P17733243071330579915

`p?[A092783(n+1)]`
-/

namespace A103490.P17733243071330579915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P17733243071330579915

/-! ## A103490.P14584641645336828374

`p?[A013629(n+1)+1]`
-/

namespace A103490.P14584641645336828374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013629 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P14584641645336828374

/-! ## A103490.P5286224834992136377

`p?[A004442(A013629(n+1))]`
-/

namespace A103490.P5286224834992136377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A013629 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P5286224834992136377

/-! ## A103490.P17557043724595518483

`p?[A011760(A013629(n+2))]`
-/

namespace A103490.P17557043724595518483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A013629 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P17557043724595518483

/-! ## A103490.P12879388850505558555

`p?[A139693(A013629(n+3))]`
-/

namespace A103490.P12879388850505558555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139693 (A013629 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P12879388850505558555

/-! ## A103490.P2314569918745641032

`filter[A092783(n+1), A010051(#)]`
-/

namespace A103490.P2314569918745641032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A103490.P2314569918745641032

/-! ## A103490.P17256053622454464425

`filter[A092783(n+1), A080339(#)]`
-/

namespace A103490.P17256053622454464425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A103490.P17256053622454464425

/-! ## A103490.P15428941525926767010

`filter[A092783(n+1), A080545(#)]`
-/

namespace A103490.P15428941525926767010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A103490.P15428941525926767010

/-! ## A103490.P17689365240084357527

`filter[A092783(n+1), A171387(#)]`
-/

namespace A103490.P17689365240084357527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A103490.P17689365240084357527

/-! ## A103490.P1279460991096222027

`p?[floor(A342756(n+1)/A000040(n+1))+1]`
-/

namespace A103490.P1279460991096222027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A342756 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A103490.P1279460991096222027

/-!
# A103491: Multiplicative suborder of 5 (mod n) = sord(5, n).

The programs for A103491, there is no canonical definition to state claims against.
-/

/-! ## A103491.P7066354588709275038

`A277171(A003959(n+1))%A008619(n)`
-/

namespace A103491.P7066354588709275038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277171 (A003959 (n + 1)).toNat) (A008619 n)

end

end A103491.P7066354588709275038

/-! ## A103491.P8368766423165705590

`A000267(A296273(n))%A008619(n)`
-/

namespace A103491.P8368766423165705590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000267 (A296273 n).toNat) (A008619 n)

end

end A103491.P8368766423165705590

/-! ## A103491.P17232688840890282619

`A194784(A067330(n))%A122765(n+1)`
-/

namespace A103491.P17232688840890282619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194784 (A067330 n).toNat) (A122765 (n + 1))

end

end A103491.P17232688840890282619

/-! ## A103491.P12505793973034951690

`A293810(A110536(n+1))%A005378(n)`
-/

namespace A103491.P12505793973034951690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A293810 (A110536 (n + 1)).toNat) (A005378 n)

end

end A103491.P12505793973034951690

/-!
# A103492: Multiplicative suborder of 6 (mod 2n+1) = sord(6, 2n+1).

The programs for A103492, there is no canonical definition to state claims against.
-/

/-! ## A103492.P3145395429302306097

`A000265(2^n)*A026741(A070681(n))`
-/

namespace A103492.P3145395429302306097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (2 ^ n) * A026741 (A070681 n).toNat

end

end A103492.P3145395429302306097

/-! ## A103492.P1026441541108910166

`and(A000203(2^(n+1)), A026741(A070681(n)))`
-/

namespace A103492.P1026441541108910166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000203 (2 ^ (n + 1))) (A026741 (A070681 n).toNat)

end

end A103492.P1026441541108910166

/-! ## A103492.P10682537300844569002

`A026741(A070681(n))%A000040(A003407(n))`
-/

namespace A103492.P10682537300844569002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026741 (A070681 n).toNat) (A000040 (A003407 n).toNat)

end

end A103492.P10682537300844569002

/-!
# A103493: Multiplicative suborder of 7 (mod n) = sord(7, n).

The programs for A103493, there is no canonical definition to state claims against.
-/

/-! ## A103493.P931345995374196576

`floor(A253624(2^n+2)%(n+1)/2)`
-/

namespace A103493.P931345995374196576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.tmod (A253624 (2 ^ n + 2)) (n + 1 : ℤ) : ℚ) / 2⌋

end

end A103493.P931345995374196576

/-! ## A103493.P8082635500777874803

`A356225(A325393(n)+A088314(n))`
-/

namespace A103493.P8082635500777874803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356225 (A325393 n + A088314 n).toNat

end

end A103493.P8082635500777874803

/-! ## A103493.P5168392313061125532

`A139351(lcm(A056960(n), A059927(n)))`
-/

namespace A103493.P5168392313061125532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (Int.lcm (A056960 n) (A059927 n))

end

end A103493.P5168392313061125532

/-! ## A103493.P17177766273131152633

`A163351(∑[A002262(A051885(2*n))])`
-/

namespace A103493.P17177766273131152633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A051885 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163351 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A103493.P17177766273131152633

/-! ## A103493.P2557599611703194809

`A217308(n)%A046799(A319908(n+1))`
-/

namespace A103493.P2557599611703194809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A217308 n) (A046799 (A319908 (n + 1)).toNat)

end

end A103493.P2557599611703194809

/-!
# A103495: Multiplicative suborder of 9 (mod n) = sord(9, n).

The programs for A103495, there is no canonical definition to state claims against.
-/

/-! ## A103495.P7046379802508460678

`lcm(2, A103489(n))/2`
-/

namespace A103495.P7046379802508460678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A103489 n) : ℚ) / 2

end

end A103495.P7046379802508460678

/-! ## A103495.P12507746509491193474

`A026741(A103489(n))`
-/

namespace A103495.P12507746509491193474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A103489 n).toNat

end

end A103495.P12507746509491193474

/-! ## A103495.P11369717737523320484

`A026730(4*A103489(n))`
-/

namespace A103495.P11369717737523320484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026730 (4 * A103489 n).toNat

end

end A103495.P11369717737523320484

/-! ## A103495.P62435724849246323

`A106609(4*A103489(n))`
-/

namespace A103495.P62435724849246323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (4 * A103489 n).toNat

end

end A103495.P62435724849246323

/-! ## A103495.P14830448053650324176

`A051724(6*A103489(n))`
-/

namespace A103495.P14830448053650324176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (6 * A103489 n).toNat

end

end A103495.P14830448053650324176

/-! ## A103495.P2785771225406558082

`A001281(lcm(2, A103489(n)))`
-/

namespace A103495.P2785771225406558082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (Int.lcm 2 (A103489 n))

end

end A103495.P2785771225406558082

/-! ## A103495.P16771388526130826108

`A103489(n)/A040001(A103489(n)²)`
-/

namespace A103495.P16771388526130826108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103489 n : ℚ) / (A040001 (A103489 n ^ 2).toNat : ℚ)

end

end A103495.P16771388526130826108

/-! ## A103495.P6926772873825124583

`A103489(n)/gcd(A040000(n), A103489(n))`
-/

namespace A103495.P6926772873825124583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103489 n : ℚ) / (Int.gcd (A040000 n) (A103489 n) : ℚ)

end

end A103495.P6926772873825124583

/-!
# A103496: Multiplicative suborder of 10 (mod 2n+1) = sord(10, 2n+1).

The programs for A103496, there is no canonical definition to state claims against.
-/

/-! ## A103496.P18314348441752552841

`A216415(1+n)-A216416(n+1)`
-/

namespace A103496.P18314348441752552841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216415 (1 + n) - A216416 (n + 1)

end

end A103496.P18314348441752552841

/-! ## A103496.P1550022548852685008

`A216415(1+n)-A069531(Δ[n²])`
-/

namespace A103496.P1550022548852685008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216415 (1 + n) - A069531 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A103496.P1550022548852685008

/-! ## A103496.P3090250391524416370

`A084680(Δ[n²])-A216416(n+1)`
-/

namespace A103496.P3090250391524416370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084680 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A216416 (n + 1)

end

end A103496.P3090250391524416370

/-! ## A103496.P11323263020296258669

`A084680(2*n+1)-A069531(Δ[n²])`
-/

namespace A103496.P11323263020296258669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084680 (2 * n + 1) - A069531 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A103496.P11323263020296258669

/-! ## A103496.P2032830672266488586

`abs(A216416(n+1)-A084680(2*n+1))`
-/

namespace A103496.P2032830672266488586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A216416 (n + 1) - A084680 (2 * n + 1)|

end

end A103496.P2032830672266488586

/-! ## A103496.P13381503861294908441

`A216415(n+1)-A069531(2*n+1)%99`
-/

namespace A103496.P13381503861294908441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216415 (n + 1) - Int.tmod (A069531 (2 * n + 1)) 99

end

end A103496.P13381503861294908441

/-! ## A103496.P6843119098323214983

`gcd(A216415(n+1), A216416(n+1))%A005728(n)`
-/

namespace A103496.P6843119098323214983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.gcd (A216415 (n + 1)) (A216416 (n + 1)) : ℤ) (A005728 n)

end

end A103496.P6843119098323214983

/-!
# A103498: Multiplicative suborder of 12 (mod 2n+1) = sord(12, 2n+1).

The programs for A103498, there is no canonical definition to state claims against.
-/

/-! ## A103498.P7578696163905766078

`A070683(n)/A128269(A001223(A120477(n)))`
-/

namespace A103498.P7578696163905766078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070683 n : ℚ) / (A128269 (A001223 (A120477 n).toNat).toNat : ℚ)

end

end A103498.P7578696163905766078

/-! ## A103498.P17509761159817957210

`A070683(n)/A000034(A306847(n+2))`
-/

namespace A103498.P17509761159817957210
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070683 n : ℚ) / (A000034 (A306847 (n + 2)).toNat : ℚ)

end

end A103498.P17509761159817957210

