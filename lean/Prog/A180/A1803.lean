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
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A180300: Number of arrangements of n indistinguishable balls in n boxes with the maximum number of balls in any box equal to n-10.

The programs for A180300, there is no canonical definition to state claims against.
-/

/-! ## A180300.P7777975560062162845

`A180281(A056000(n+7))`
-/

namespace A180300.P7777975560062162845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180281 (A056000 (n + 7)).toNat

end

end A180300.P7777975560062162845

/-!
# A180302: Sequence of primes separated by [sequence of prime] elements. 2, [find 2nd prime after 2 = ] 5, [find 3rd prime after 5 =] 13, [find 5th prime after 13 =] 61, ..., etc.

The programs for A180302, there is no canonical definition to state claims against.
-/

/-! ## A180302.P2937573194826807834

`p?[A084410(n+1)]`
-/

namespace A180302.P2937573194826807834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A180302.P2937573194826807834

/-! ## A180302.P7487246425066148130

`A008578(∑[p?[floor(2*n/3)]])`
-/

namespace A180302.P7487246425066148130
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((n : ℚ) / 3)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A180302.P7487246425066148130

/-! ## A180302.P3853965488969492124

`A000040(∑[p?[floor(2*n/3)]]-1)`
-/

namespace A180302.P3853965488969492124
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((n : ℚ) / 3)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A180302.P3853965488969492124

/-! ## A180302.P3273719269613173328

`A182986(∑[p?[a(n-1)+2]])` with `a(0)=2, a(1)=2, a(2)=1`
-/

namespace A180302.P3273719269613173328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180302.P3273719269613173328

/-! ## A180302.P14813097222139801995

`A158611(∑[p?[a(n-1)+2]])` with `a(0)=3, a(1)=2, a(2)=1`
-/

namespace A180302.P14813097222139801995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180302.P14813097222139801995

/-!
# A180303: a(n) = smallest number such that 3^n-2^a(n) is prime, or -1 if no such number exists.

The programs for A180303, there is no canonical definition to state claims against.
-/

/-! ## A180303.P251047600082021994

`A351465(A013604(n+1))`
-/

namespace A180303.P251047600082021994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351465 (A013604 (n + 1)).toNat

end

end A180303.P251047600082021994

/-!
# A180304: Sum of consecutive equal values of floor(sqrt(A000040(n))).

The programs for A180304, the canonical program `A180304.P14450088933568604660` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180304 has offset 1).

The definition of A180304 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180304.P5609415298009019646

`(n+1)*A014085(n+1)`
-/

namespace A180304.P5609415298009019646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A014085 (n + 1)

end

end A180304.P5609415298009019646

namespace A180304

/-- `(n+1)*A014085(n+1)` -/
def P5609415298009019646.Spec : Prop :=
  ∀ n, P5609415298009019646.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P17249372860793891927

`(n+1)*(A104481(n+1)+1)`
-/

namespace A180304.P17249372860793891927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A104481 (n + 1) + 1)

end

end A180304.P17249372860793891927

namespace A180304

/-- `(n+1)*(A104481(n+1)+1)` -/
def P17249372860793891927.Spec : Prop :=
  ∀ n, P17249372860793891927.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P14450088933568604660

`(n+1)*Δ[A161187(n+1)-n]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A180304

/-- `(n+1)*Δ[A161187(n+1)-n]` -/
def P14450088933568604660.Spec : Prop :=
  ∀ n, P14450088933568604660.a n = A180304 (n + 1)

theorem P14450088933568604660.correct : P14450088933568604660.Spec := by
  intro n
  simp only [A180304, Nat.add_sub_cancel]

end A180304

/-! ## A180304.P1317718947001277685

`(1+n)*Δ[A038107(1+n)]`
-/

namespace A180304.P1317718947001277685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038107 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (f1 (n + 1) - f1 n)

end

end A180304.P1317718947001277685

namespace A180304

/-- `(1+n)*Δ[A038107(1+n)]` -/
def P1317718947001277685.Spec : Prop :=
  ∀ n, P1317718947001277685.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P14615094209779830750

`(A104477(2*n+1)+1)*(n+1)`
-/

namespace A180304.P14615094209779830750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A104477 (2 * n + 1) + 1) * (n + 1 : ℤ)

end

end A180304.P14615094209779830750

namespace A180304

/-- `(A104477(2*n+1)+1)*(n+1)` -/
def P14615094209779830750.Spec : Prop :=
  ∀ n, P14615094209779830750.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P7288720582032155813

`(n+1)*Δ[A000720((n+1)²)]`
-/

namespace A180304.P7288720582032155813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A180304.P7288720582032155813

namespace A180304

/-- `(n+1)*Δ[A000720((n+1)²)]` -/
def P7288720582032155813.Spec : Prop :=
  ∀ n, P7288720582032155813.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P16638054706133429562

`(n+1)*A213649(A000720(A007491(n+1)))`
-/

namespace A180304.P16638054706133429562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A213649 (A000720 (A007491 (n + 1)).toNat).toNat

end

end A180304.P16638054706133429562

namespace A180304

/-- `(n+1)*A213649(A000720(A007491(n+1)))` -/
def P16638054706133429562.Spec : Prop :=
  ∀ n, P16638054706133429562.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P8520746166571968608

`(n+1)*A189025((n+2)²)`
-/

namespace A180304.P8520746166571968608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A189025 ((n + 2) ^ 2)

end

end A180304.P8520746166571968608

namespace A180304

/-- `(n+1)*A189025((n+2)²)` -/
def P8520746166571968608.Spec : Prop :=
  ∀ n, P8520746166571968608.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P10117890198432327198

`(n+1)*Δ[A036234((n+1)²)]`
-/

namespace A180304.P10117890198432327198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A180304.P10117890198432327198

namespace A180304

/-- `(n+1)*Δ[A036234((n+1)²)]` -/
def P10117890198432327198.Spec : Prop :=
  ∀ n, P10117890198432327198.a n = A180304 (n + 1)

end A180304

/-! ## A180304.P4107737336986283375

`(n+1)*Δ[A063084((n+1)²)]`
-/

namespace A180304.P4107737336986283375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063084 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A180304.P4107737336986283375

namespace A180304

/-- `(n+1)*Δ[A063084((n+1)²)]` -/
def P4107737336986283375.Spec : Prop :=
  ∀ n, P4107737336986283375.a n = A180304 (n + 1)

end A180304

/-!
# A180305: G.f.: 1/(1 + x*d/dx log(eta(x))), where eta(x) is Dedekind's eta(q) function without the q^(1/24) factor.

The programs for A180305, there is no canonical definition to state claims against.
-/

/-! ## A180305.P2554209161961544399

`A368094(n+4)-floor(A000010(n+1)/2)`
-/

namespace A180305.P2554209161961544399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368094 (n + 4) - ⌊(A000010 (n + 1) : ℚ) / 2⌋

end

end A180305.P2554209161961544399

/-! ## A180305.P286638767843054959

`A157271(A279215(n)+floor(n/(xor(n, n+1)+1))+1)`
-/

namespace A180305.P286638767843054959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A279215 n + (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1)).toNat

end

end A180305.P286638767843054959

/-!
# A180306: a(n) is the largest integer k for which the Frobenius equation a_1*x_1 + a_2*x_2 + ... + a_n*x_n == k has no nonnegative integer solutions, where the a_i are consecutive primes beginning with the n-th prime.

The programs for A180306, there is no canonical definition to state claims against.
-/

/-! ## A180306.P15366291703993250167

`A333266(n+1)-A008864(n+1)`
-/

namespace A180306.P15366291703993250167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - A008864 (n + 1)

end

end A180306.P15366291703993250167

/-! ## A180306.P7039572962825422458

`A333266(1+n)-A028815(n+1)`
-/

namespace A180306.P7039572962825422458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (1 + n) - A028815 (n + 1)

end

end A180306.P7039572962825422458

/-! ## A180306.P7677751537860560444

`A333266(1+n)-(A000040(n+1)+1)`
-/

namespace A180306.P7677751537860560444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (1 + n) - (A000040 (n + 1) + 1)

end

end A180306.P7677751537860560444

/-! ## A180306.P5181074078215173621

`A333266(n+1)-(A006093(n+1)+2)`
-/

namespace A180306.P5181074078215173621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - (A006093 (n + 1) + 2)

end

end A180306.P5181074078215173621

/-! ## A180306.P15358874414678173124

`A333266(n+1)-record[A000010(n+1)+2]`
-/

namespace A180306.P15358874414678173124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180306.P15358874414678173124

/-! ## A180306.P2362661289480048226

`A333266(n+1)-(record[A006530(n+2)]+1)`
-/

namespace A180306.P2362661289480048226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1)

end

end A180306.P2362661289480048226

/-! ## A180306.P5012274306606715424

`A333266(n+1)-(record[A020639(n+2)]+1)`
-/

namespace A180306.P5012274306606715424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1)

end

end A180306.P5012274306606715424

/-! ## A180306.P1499456465387312253

`A333266(n+1)-A000203(Δ[A007504(n)])`
-/

namespace A180306.P1499456465387312253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - A000203 (f1 (n + 1) - f1 n).toNat

end

end A180306.P1499456465387312253

/-! ## A180306.P12992354983860111259

`A333266(n+1)-A033634(A000040(n+1))`
-/

namespace A180306.P12992354983860111259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - A033634 (A000040 (n + 1)).toNat

end

end A180306.P12992354983860111259

/-! ## A180306.P797788927744676112

`A333266(n+1)-A000203(A008578(n+2))`
-/

namespace A180306.P797788927744676112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333266 (n + 1) - A000203 (A008578 (n + 2)).toNat

end

end A180306.P797788927744676112

/-!
# A180312: Number of solutions to n = x + 4*y + 4*z in triangular numbers.

The programs for A180312, there is no canonical definition to state claims against.
-/

/-! ## A180312.P2438742652715488430

`A226253(n)%A123932(A000048(n))`
-/

namespace A180312.P2438742652715488430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A226253 n) (A123932 (A000048 n).toNat)

end

end A180312.P2438742652715488430

/-! ## A180312.P2203464086201265007

`and(A103947(A157447(n+1)), A226253(n))`
-/

namespace A180312.P2203464086201265007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A103947 (A157447 (n + 1)).toNat) (A226253 n)

end

end A180312.P2203464086201265007

/-! ## A180312.P17933053710676761970

`and(A103947(A157475(n+1)), A226253(n))`
-/

namespace A180312.P17933053710676761970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A103947 (A157475 (n + 1)).toNat) (A226253 n)

end

end A180312.P17933053710676761970

/-! ## A180312.P14070385973319309101

`and(A165024(A008585(n+4)), A226253(n))`
-/

namespace A180312.P14070385973319309101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165024 (A008585 (n + 4)).toNat) (A226253 n)

end

end A180312.P14070385973319309101

/-! ## A180312.P4473455283942656735

`and(A226253(n), A276858(A003376(2*(n+2))))`
-/

namespace A180312.P4473455283942656735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A226253 n) (A276858 (A003376 (2 * (n + 2))).toNat)

end

end A180312.P4473455283942656735

/-!
# A180313: A sequence a(n) such that a(n+1)^2 - a(n)^2 are perfect squares.

The programs for A180313, there is no canonical definition to state claims against.
-/

/-! ## A180313.P6897814184348710514

`17*a(n-2)` with `a(0)=3, a(1)=5, a(2)=13`
-/

namespace A180313.P6897814184348710514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 5, 13] fun n a =>
  17 * a (n - 2)

end

end A180313.P6897814184348710514

/-!
# A180315: AbsoluteValue(Numerator(Bernoulli(2n))) mod denominator(Bernoulli(2n)).

The programs for A180315, there is no canonical definition to state claims against.
-/

/-! ## A180315.P17634060530992594309

`abs(A000367(n)%A002445(n))`
-/

namespace A180315.P17634060530992594309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A000367 n) (A002445 n)|

end

end A180315.P17634060530992594309

/-! ## A180315.P7347434116527001353

`abs(A027641(2*n)%A002445(n))`
-/

namespace A180315.P7347434116527001353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A027641 (2 * n)) (A002445 n)|

end

end A180315.P7347434116527001353

/-! ## A180315.P12319114065861625488

`abs(A164555(2*n)%A002445(n))`
-/

namespace A180315.P12319114065861625488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A164555 (2 * n)) (A002445 n)|

end

end A180315.P12319114065861625488

/-! ## A180315.P8661302459643471560

`abs(A176327(2*n)%A002445(n))`
-/

namespace A180315.P8661302459643471560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A176327 (2 * n)) (A002445 n)|

end

end A180315.P8661302459643471560

/-! ## A180315.P7769254621255091453

`abs(A051716(2*n+1)%A002445(n))`
-/

namespace A180315.P7769254621255091453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A051716 (2 * n + 1)) (A002445 n)|

end

end A180315.P7769254621255091453

/-! ## A180315.P13330324525786732590

`abs(A027641(2*n))%A027642(2*n)`
-/

namespace A180315.P13330324525786732590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |A027641 (2 * n)| (A027642 (2 * n))

end

end A180315.P13330324525786732590

/-! ## A180315.P17395893611346509922

`abs(A164555(2*n))%A027642(2*n)`
-/

namespace A180315.P17395893611346509922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |A164555 (2 * n)| (A027642 (2 * n))

end

end A180315.P17395893611346509922

/-! ## A180315.P3214317977521999074

`abs(A000367(n))%A027642(A005843(n))`
-/

namespace A180315.P3214317977521999074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |A000367 n| (A027642 (A005843 n).toNat)

end

end A180315.P3214317977521999074

/-!
# A180316: Concatenation of n and A008954(n).

The programs for A180316, the canonical program `A180316.P16574413024367403363` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180316 has offset 0).

The definition of A180316 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180316.P16574413024367403363

`∑[n]%10+10*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180316

/-- `∑[n]%10+10*n` -/
def P16574413024367403363.Spec : Prop :=
  ∀ n, (P16574413024367403363.a n : ℤ) = A180316 n

theorem P16574413024367403363.correct : P16574413024367403363.Spec := by
  intro n
  simp only [A180316]

end A180316

/-! ## A180316.P5607068523126282510

`10*n+A008954(n)`
-/

namespace A180316.P5607068523126282510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * n : ℤ) + A008954 n

end

end A180316.P5607068523126282510

namespace A180316

/-- `10*n+A008954(n)` -/
def P5607068523126282510.Spec : Prop :=
  ∀ n, P5607068523126282510.a n = A180316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5607068523126282510.correct : P5607068523126282510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180316] [A180316.P5607068523126282510.a, A180316.P16574413024367403363.f1, A180316.P16574413024367403363.a] [A008954, A008954.P2244665883226884460.a]

end A180316

/-! ## A180316.P12452241096609815941

`A008592(n)+∑[n]%10`
-/

namespace A180316.P12452241096609815941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n + (((∑ j ∈ Finset.range (n + 1), f1 j) % 10 : ℕ) : ℤ)

end

end A180316.P12452241096609815941

namespace A180316

/-- `A008592(n)+∑[n]%10` -/
def P12452241096609815941.Spec : Prop :=
  ∀ n, P12452241096609815941.a n = A180316 n

/-- Found by the tactic `unfold_references`. -/
theorem P12452241096609815941.correct : P12452241096609815941.Spec := by
  intro n
  simp only [A180316, Nat.add_sub_cancel, A180316.P12452241096609815941.f1, A180316.P12452241096609815941.a, A180316.P16574413024367403363.f1, A180316.P16574413024367403363.a, A008592, A008592.P4981059802862696142.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180316

/-! ## A180316.P3839009080638538620

`A008954(n)+A008592(n)`
-/

namespace A180316.P3839009080638538620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008954 n + A008592 n

end

end A180316.P3839009080638538620

namespace A180316

/-- `A008954(n)+A008592(n)` -/
def P3839009080638538620.Spec : Prop :=
  ∀ n, P3839009080638538620.a n = A180316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3839009080638538620.correct : P3839009080638538620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180316] [A180316.P3839009080638538620.a, A180316.P16574413024367403363.f1, A180316.P16574413024367403363.a] [A008592, A008592.P4981059802862696142.a, A008954, A008954.P2244665883226884460.a]

end A180316

/-! ## A180316.P10493770667191684403

`A010879(A130488(n))+10*n`
-/

namespace A180316.P10493770667191684403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A130488 n).toNat + (10 * n : ℤ)

end

end A180316.P10493770667191684403

namespace A180316

/-- `A010879(A130488(n))+10*n` -/
def P10493770667191684403.Spec : Prop :=
  ∀ n, P10493770667191684403.a n = A180316 n

end A180316

/-! ## A180316.P12266100762273492831

`A010879(∑[A010879(n)])+A008592(n)`
-/

namespace A180316.P12266100762273492831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A008592 n

end

end A180316.P12266100762273492831

namespace A180316

/-- `A010879(∑[A010879(n)])+A008592(n)` -/
def P12266100762273492831.Spec : Prop :=
  ∀ n, P12266100762273492831.a n = A180316 n

end A180316

/-! ## A180316.P5418405393520044106

`A038608(10*n)+A010879(∑[A010879(n)])`
-/

namespace A180316.P5418405393520044106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (10 * n) + A010879 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A180316.P5418405393520044106

namespace A180316

/-- `A038608(10*n)+A010879(∑[A010879(n)])` -/
def P5418405393520044106.Spec : Prop :=
  ∀ n, P5418405393520044106.a n = A180316 n

end A180316

/-! ## A180316.P4918818786145819989

`10*n+A010879(∑[n])`
-/

namespace A180316.P4918818786145819989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * n : ℤ) + A010879 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180316.P4918818786145819989

namespace A180316

/-- `10*n+A010879(∑[n])` -/
def P4918818786145819989.Spec : Prop :=
  ∀ n, P4918818786145819989.a n = A180316 n

/-- Found by the tactic `unfold_references`. -/
theorem P4918818786145819989.correct : P4918818786145819989.Spec := by
  intro n
  simp only [A180316, Nat.add_sub_cancel, A180316.P4918818786145819989.f1, A180316.P4918818786145819989.a, A180316.P16574413024367403363.f1, A180316.P16574413024367403363.a, A010879, A010879.P10561743211919002802.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180316

/-! ## A180316.P5084674839340412920

`A010879(∑[n])+A008592(n)`
-/

namespace A180316.P5084674839340412920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (∑ j ∈ Finset.range (n + 1), f1 j) + A008592 n

end

end A180316.P5084674839340412920

namespace A180316

/-- `A010879(∑[n])+A008592(n)` -/
def P5084674839340412920.Spec : Prop :=
  ∀ n, P5084674839340412920.a n = A180316 n

/-- Found by the tactic `unfold_references`. -/
theorem P5084674839340412920.correct : P5084674839340412920.Spec := by
  intro n
  simp only [A180316, Nat.add_sub_cancel, A180316.P5084674839340412920.f1, A180316.P5084674839340412920.a, A180316.P16574413024367403363.f1, A180316.P16574413024367403363.a, A008592, A008592.P4981059802862696142.a, A010879, A010879.P10561743211919002802.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180316

/-!
# A180318: Expansion of a(-q) in powers of q where a(q) is a cubic AGM function.

The programs for A180318, there is no canonical definition to state claims against.
-/

/-! ## A180318.P13005861518695175122

`(-1)^n*A004016(n)`
-/

namespace A180318.P13005861518695175122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A004016 n

end

end A180318.P13005861518695175122

/-! ## A180318.P10213345208135394352

`A004016(n)/(-1)^n`
-/

namespace A180318.P10213345208135394352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004016 n : ℚ) / ((-1) ^ n : ℚ)

end

end A180318.P10213345208135394352

/-! ## A180318.P11441111536195407870

`A004016(n)*A033999(n)`
-/

namespace A180318.P11441111536195407870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n * A033999 n

end

end A180318.P11441111536195407870

/-! ## A180318.P17545425989132843947

`A005928(n)*A057079(n)`
-/

namespace A180318.P17545425989132843947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n * A057079 n

end

end A180318.P17545425989132843947

/-! ## A180318.P10667173537531634460

`A033716(n)*A078070(n)`
-/

namespace A180318.P10667173537531634460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n * A078070 n

end

end A180318.P10667173537531634460

/-! ## A180318.P18201071733487710070

`A010684(n)*A115978(n)`
-/

namespace A180318.P18201071733487710070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A115978 n

end

end A180318.P18201071733487710070

/-! ## A180318.P5041859240116492652

`A005928(n)*A132954(n)`
-/

namespace A180318.P5041859240116492652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n * A132954 n

end

end A180318.P5041859240116492652

/-! ## A180318.P13918171380046944278

`A113062(n)*A117373(n)`
-/

namespace A180318.P13918171380046944278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A117373 n

end

end A180318.P13918171380046944278

/-! ## A180318.P6327353714361191233

`A113062(n)*A131556(n)`
-/

namespace A180318.P6327353714361191233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A131556 n

end

end A180318.P6327353714361191233

/-! ## A180318.P762027523419458194

`A113062(n)*A131714(n)`
-/

namespace A180318.P762027523419458194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A131714 n

end

end A180318.P762027523419458194

/-! ## A180318.P18227794662037421563

`A115978(n)*A167817(n)`
-/

namespace A180318.P18227794662037421563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115978 n * A167817 n

end

end A180318.P18227794662037421563

/-! ## A180318.P14941522723761438502

`A131713(n)*A226535(n)`
-/

namespace A180318.P14941522723761438502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131713 n * A226535 n

end

end A180318.P14941522723761438502

/-! ## A180318.P11019152252540469714

`A115978(n)*A254745(n)`
-/

namespace A180318.P11019152252540469714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115978 n * A254745 n

end

end A180318.P11019152252540469714

/-! ## A180318.P18014150685395999655

`A073575(n+1)*A115978(n)`
-/

namespace A180318.P18014150685395999655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073575 (n + 1) * A115978 n

end

end A180318.P18014150685395999655

/-! ## A180318.P4398727871335100763

`A115978(n)*A287765(n+1)`
-/

namespace A180318.P4398727871335100763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115978 n * A287765 (n + 1)

end

end A180318.P4398727871335100763

/-! ## A180318.P4557332638007398659

`2*A115978(n)-A033716(n)`
-/

namespace A180318.P4557332638007398659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A115978 n - A033716 n

end

end A180318.P4557332638007398659

/-! ## A180318.P7800351393464333564

`(2-A033999(n))*A115978(n)`
-/

namespace A180318.P7800351393464333564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A033999 n) * A115978 n

end

end A180318.P7800351393464333564

/-! ## A180318.P16670705734128017514

`A004016(n)-2*A217221(n)`
-/

namespace A180318.P16670705734128017514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n - 2 * A217221 n

end

end A180318.P16670705734128017514

/-! ## A180318.P11247096741822978500

`2*A253625(n)-A253623(n)`
-/

namespace A180318.P11247096741822978500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A253625 n - A253623 n

end

end A180318.P11247096741822978500

/-! ## A180318.P4946242709295548997

`(2-A057079(n)²)*A226535(n)`
-/

namespace A180318.P4946242709295548997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A057079 n ^ 2) * A226535 n

end

end A180318.P4946242709295548997

/-!
# A180319: Total number of possible standard knight moves on an n X 2n chessboard, if the knight is placed anywhere.

The programs for A180319, the canonical program `A180319.P10471591161870611553` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180319 has offset 1).

The definition of A180319 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180319.P3459465541142289212

`ogf((8x+28x^2-4x^3)/(1-3x+3x^2-x^3))`
-/

namespace A180319.P3459465541142289212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 28, -4] [1, -3, 3, -1] n

end

end A180319.P3459465541142289212

namespace A180319

/-- `ogf((8x+28x^2-4x^3)/(1-3x+3x^2-x^3))` -/
def P3459465541142289212.Spec : Prop :=
  ∀ n, P3459465541142289212.a n = A180319 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3459465541142289212.correct : P3459465541142289212.Spec := by
  sequence_tactic Tactics.keepers_merged [A180319] [A180319.P3459465541142289212.a, A180319.P10471591161870611553.f1, A180319.P10471591161870611553.a] []

end A180319

/-! ## A180319.P950690680964793888

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=8, a(2)=52, a(3)=128`
-/

namespace A180319.P950690680964793888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 8, 52, 128] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A180319.P950690680964793888

namespace A180319

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P950690680964793888.Spec : Prop :=
  ∀ n, P950690680964793888.a n = A180319 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P950690680964793888.correct : P950690680964793888.Spec := by
  sequence_tactic Tactics.keepers_merged [A180319] [A180319.P950690680964793888.a, A180319.P10471591161870611553.f1, A180319.P10471591161870611553.a] []

end A180319

/-! ## A180319.P10471591161870611553

`∑[a(n-1)+32]` with `a(0)=0, a(1)=8, a(2)=44`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180319

/-- `∑[a(n-1)+32]` -/
def P10471591161870611553.Spec : Prop :=
  ∀ n, (P10471591161870611553.a n : ℤ) = A180319 (n + 1)

theorem P10471591161870611553.correct : P10471591161870611553.Spec := by
  intro n
  simp only [A180319, Nat.add_sub_cancel]

end A180319

/-! ## A180319.P4396131150618522114

`2*(abs(C(4*n, 2)-1)-1)`
-/

namespace A180319.P4396131150618522114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (|(Nat.choose (4 * n) 2 : ℤ) - 1| - 1)

end

end A180319.P4396131150618522114

namespace A180319

/-- `2*(abs(C(4*n, 2)-1)-1)` -/
def P4396131150618522114.Spec : Prop :=
  ∀ n, P4396131150618522114.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P12497787099337636055

`record[lcm(4, n*(n+2))]-4*n`
-/

namespace A180319.P12497787099337636055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (4 * n : ℤ)

end

end A180319.P12497787099337636055

namespace A180319

/-- `record[lcm(4, n*(n+2))]-4*n` -/
def P12497787099337636055.Spec : Prop :=
  ∀ n, P12497787099337636055.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P2953835198620653037

`4*(record[xor(1, -n)²]-(n+1))`
-/

namespace A180319.P2953835198620653037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n + 1 : ℤ))

end

end A180319.P2953835198620653037

namespace A180319

/-- `4*(record[xor(1, -n)²]-(n+1))` -/
def P2953835198620653037.Spec : Prop :=
  ∀ n, P2953835198620653037.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P2117931584264154915

`4*(floor(2/acot(n))²-(n+1))`
-/

namespace A180319.P2117931584264154915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2 - (n + 1 : ℤ))

end

end A180319.P2117931584264154915

namespace A180319

/-- `4*(floor(2/acot(n))²-(n+1))` -/
def P2117931584264154915.Spec : Prop :=
  ∀ n, P2117931584264154915.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P5519712660041766863

`A008586(n)²-A008586(A087156(n+1))`
-/

namespace A180319.P5519712660041766863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n ^ 2 - A008586 (A087156 (n + 1)).toNat

end

end A180319.P5519712660041766863

namespace A180319

/-- `A008586(n)²-A008586(A087156(n+1))` -/
def P5519712660041766863.Spec : Prop :=
  ∀ n, P5519712660041766863.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P2680087806067332278

`A118239(2*n+1)-A123932(n)`
-/

namespace A180319.P2680087806067332278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118239 (2 * n + 1) - A123932 n

end

end A180319.P2680087806067332278

namespace A180319

/-- `A118239(2*n+1)-A123932(n)` -/
def P2680087806067332278.Spec : Prop :=
  ∀ n, P2680087806067332278.a n = A180319 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2680087806067332278.correct : P2680087806067332278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180319] [A180319.P2680087806067332278.a, A180319.P10471591161870611553.f1, A180319.P10471591161870611553.a] [A118239, A118239.P11152262223240854010.a, A123932, A123932.P13081665394005273002.a]

end A180319

/-! ## A180319.P6557690422909491547

`A004278(2*(n+1))²-A026491(2*n+1)`
-/

namespace A180319.P6557690422909491547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (2 * (n + 1)) ^ 2 - A026491 (2 * n + 1)

end

end A180319.P6557690422909491547

namespace A180319

/-- `A004278(2*(n+1))²-A026491(2*n+1)` -/
def P6557690422909491547.Spec : Prop :=
  ∀ n, P6557690422909491547.a n = A180319 (n + 1)

end A180319

/-! ## A180319.P13000647592565614099

`A267874(A004273(2*n))-A004273(2*n+1)`
-/

namespace A180319.P13000647592565614099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267874 (A004273 (2 * n)).toNat - A004273 (2 * n + 1)

end

end A180319.P13000647592565614099

namespace A180319

/-- `A267874(A004273(2*n))-A004273(2*n+1)` -/
def P13000647592565614099.Spec : Prop :=
  ∀ n, P13000647592565614099.a n = A180319 (n + 1)

end A180319

/-!
# A180320: AbsoluteValue(Numerator(Bernoulli(4n))) - Numerator(Bernoulli(4n)) mod denominator(Bernoulli(4n)) divided by two.

The programs for A180320, there is no canonical definition to state claims against.
-/

/-! ## A180320.P4733965052823733951

`A180315(2*n)`
-/

namespace A180320.P4733965052823733951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180315 (2 * n)

end

end A180320.P4733965052823733951

/-! ## A180320.P15390848299495416390

`A180315(A004277(n))-floor(acot(n))`
-/

namespace A180320.P15390848299495416390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180315 (A004277 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A180320.P15390848299495416390

/-! ## A180320.P3269386968109397235

`A166306(2*n+1)-A002445(2*n)`
-/

namespace A180320.P3269386968109397235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166306 (2 * n + 1) - A002445 (2 * n)

end

end A180320.P3269386968109397235

/-! ## A180320.P15640530148998230204

`A180315(A004277(n))-A000007(n)`
-/

namespace A180320.P15640530148998230204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180315 (A004277 n).toNat - A000007 n

end

end A180320.P15640530148998230204

/-!
# A180321: (Numerator(Bernoulli(4n)) mod denominator(Bernoulli(4n)) - AbsoluteValue(Numerator(Bernoulli(4n))) mod denominator(Bernoulli(4n)))/4.

The programs for A180321, there is no canonical definition to state claims against.
-/

/-! ## A180321.P5108486267388681396

`A127382(lcm(2*n², A329432(n+3)))`
-/

namespace A180321.P5108486267388681396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127382 (Int.lcm (2 * n ^ 2 : ℤ) (A329432 (n + 3)))

end

end A180321.P5108486267388681396

/-!
# A180322: a(n) = AR(n) is the total number of aperiodic k-reverses of n.

The programs for A180322, the canonical program `A180322.P10246016222357682006` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180322 has offset 1).

The definition of A180322 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056493, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A180322.P10246016222357682006

`(n+1)*A056493(n+1)/2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A180322

/-- `(n+1)*A056493(n+1)/2` -/
def P10246016222357682006.Spec : Prop :=
  ∀ n, P10246016222357682006.a n = (A180322 (n + 1) : ℚ)

end A180322

/-! ## A180322.P5320605766170489948

`(n+1)/2*A056493(n+1)`
-/

namespace A180322.P5320605766170489948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A056493 (n + 1) : ℚ)

end

end A180322.P5320605766170489948

namespace A180322

/-- `(n+1)/2*A056493(n+1)` -/
def P5320605766170489948.Spec : Prop :=
  ∀ n, P5320605766170489948.a n = (A180322 (n + 1) : ℚ)

end A180322

/-! ## A180322.P2360620427220423008

`A181135(1+n)+A179781(n+1)`
-/

namespace A180322.P2360620427220423008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181135 (1 + n) + A179781 (n + 1)

end

end A180322.P2360620427220423008

namespace A180322

/-- `A181135(1+n)+A179781(n+1)` -/
def P2360620427220423008.Spec : Prop :=
  ∀ n, P2360620427220423008.a n = A180322 (n + 1)

end A180322

/-! ## A180322.P3123285695302557437

`∑{d}[n+1, A008683(#)*A180249((n+1)/#)]`
-/

namespace A180322.P3123285695302557437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A180249 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A180322.P3123285695302557437

namespace A180322

/-- `∑{d}[n+1, A008683(#)*A180249((n+1)/#)]` -/
def P3123285695302557437.Spec : Prop :=
  ∀ n, P3123285695302557437.a n = A180322 (n + 1)

end A180322

/-! ## A180322.P8283306767019030555

`A181135(n+1)+A056493(n+1)-A056458(n+1)/2`
-/

namespace A180322.P8283306767019030555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181135 (n + 1) : ℚ) + ((A056493 (n + 1) : ℚ) - (A056458 (n + 1) : ℚ) / 2)

end

end A180322.P8283306767019030555

namespace A180322

/-- `A181135(n+1)+A056493(n+1)-A056458(n+1)/2` -/
def P8283306767019030555.Spec : Prop :=
  ∀ n, P8283306767019030555.a n = (A180322 (n + 1) : ℚ)

end A180322

/-! ## A180322.P7646045362359349726

`A181135(n+1)+∑{d}[n+1, A008683(#)*A060546((n+1)/#-1)]`
-/

namespace A180322.P7646045362359349726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181135 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A008683 d * A060546 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A180322.P7646045362359349726

namespace A180322

/-- `A181135(n+1)+∑{d}[n+1, A008683(#)*A060546((n+1)/#-1)]` -/
def P7646045362359349726.Spec : Prop :=
  ∀ n, P7646045362359349726.a n = A180322 (n + 1)

end A180322

/-!
# A180323: Positive numbers l of the form l = A007913(k^4 - 4*k*m^3), where 1 <= k <= 5*l, 1 <= |m| <= 5*l.

The programs for A180323, there is no canonical definition to state claims against.
-/

/-! ## A180323.P18274356701420483628

`∩[A026179(n+1), A296818(n+1)]`
-/

namespace A180323.P18274356701420483628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180323.P18274356701420483628

/-! ## A180323.P17117596541556063626

`∩[A230902(n+1), A296818(n+1)]`
-/

namespace A180323.P17117596541556063626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230902 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180323.P17117596541556063626

/-! ## A180323.P11376727323475700483

`∩[A296818(n+1), A383048(n+1)]`
-/

namespace A180323.P11376727323475700483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180323.P11376727323475700483

/-!
# A180324: Vassiliev invariant of fourth order for the torus knots.

The programs for A180324, the canonical program `A180324.P13906964173912128798` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180324 has offset 0).

The definition of A180324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180324.P1447462385862232093

`ogf((3x+10x^2+3x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A180324.P1447462385862232093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 10, 3] [1, -5, 10, -10, 5, -1] n

end

end A180324.P1447462385862232093

namespace A180324

/-- `ogf((3x+10x^2+3x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1447462385862232093.Spec : Prop :=
  ∀ n, P1447462385862232093.a n = A180324 n

/-- Found by the tactic `generating_function`. -/
theorem P1447462385862232093.correct : P1447462385862232093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180324, Nat.add_sub_cancel, A180324.P1447462385862232093.a, A180324.P13906964173912128798.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A180324

/-! ## A180324.P16849698641064564483

`n*(n+1)*(2*n+1)²/6`
-/

namespace A180324.P16849698641064564483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (2 * n + 1) ^ 2 : ℚ) / 6

end

end A180324.P16849698641064564483

namespace A180324

/-- `n*(n+1)*(2*n+1)²/6` -/
def P16849698641064564483.Spec : Prop :=
  ∀ n, P16849698641064564483.a n = (A180324 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16849698641064564483.correct : P16849698641064564483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A180324, Nat.add_sub_cancel, A180324.P16849698641064564483.a, A180324.P13906964173912128798.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A180324, Nat.add_sub_cancel, A180324.P16849698641064564483.a, A180324.P13906964173912128798.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A180324

/-! ## A180324.P16503158137289523372

`C(2*n+2, 4)+C(2*n+2, 3)/2`
-/

namespace A180324.P16503158137289523372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 2) 4 : ℚ) + (Nat.choose (2 * n + 2) 3 : ℚ) / 2

end

end A180324.P16503158137289523372

namespace A180324

/-- `C(2*n+2, 4)+C(2*n+2, 3)/2` -/
def P16503158137289523372.Spec : Prop :=
  ∀ n, P16503158137289523372.a n = (A180324 n : ℚ)

end A180324

/-! ## A180324.P13906964173912128798

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=25, a(3)=98, a(4)=270`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180324

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P13906964173912128798.Spec : Prop :=
  ∀ n, P13906964173912128798.a n = A180324 n

theorem P13906964173912128798.correct : P13906964173912128798.Spec := by
  intro n
  simp only [A180324]

end A180324

/-! ## A180324.P5358738773252198911

`(2*n+1)*A000330(n)`
-/

namespace A180324.P5358738773252198911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A000330 n

end

end A180324.P5358738773252198911

namespace A180324

/-- `(2*n+1)*A000330(n)` -/
def P5358738773252198911.Spec : Prop :=
  ∀ n, P5358738773252198911.a n = A180324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5358738773252198911.correct : P5358738773252198911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180324] [A180324.P5358738773252198911.a, A180324.P13906964173912128798.a] [A000330, A000330.P6574240937923917945.a]

end A180324

/-! ## A180324.P14644380262250580869

`Δ[C(2*(n+1), 5)/2]`
-/

namespace A180324.P14644380262250580869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 1)) 5 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180324.P14644380262250580869

namespace A180324

/-- `Δ[C(2*(n+1), 5)/2]` -/
def P14644380262250580869.Spec : Prop :=
  ∀ n, P14644380262250580869.a n = (A180324 n : ℚ)

end A180324

/-! ## A180324.P31063169746335397

`lcm((2*n+1)², ∑[n])/3`
-/

namespace A180324.P31063169746335397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm ((2 * n + 1) ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 3

end

end A180324.P31063169746335397

namespace A180324

/-- `lcm((2*n+1)², ∑[n])/3` -/
def P31063169746335397.Spec : Prop :=
  ∀ n, P31063169746335397.a n = (A180324 n : ℚ)

end A180324

/-! ## A180324.P3988471648365869381

`∑[2*C(2*n+1, 3)+n]`
-/

namespace A180324.P3988471648365869381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (2 * n + 1) 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180324.P3988471648365869381

namespace A180324

/-- `∑[2*C(2*n+1, 3)+n]` -/
def P3988471648365869381.Spec : Prop :=
  ∀ n, (P3988471648365869381.a n : ℤ) = A180324 n

end A180324

/-! ## A180324.P12891773449750267253

`lcm((2*n+1)*∑[n²], ∑[n²])`
-/

namespace A180324.P12891773449750267253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A180324.P12891773449750267253

namespace A180324

/-- `lcm((2*n+1)*∑[n²], ∑[n²])` -/
def P12891773449750267253.Spec : Prop :=
  ∀ n, (P12891773449750267253.a n : ℤ) = A180324 n

end A180324

/-! ## A180324.P11600421918647482626

`(2*n+1)²*C(n+1, 2)/3`
-/

namespace A180324.P11600421918647482626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 * Nat.choose (n + 1) 2 : ℚ) / 3

end

end A180324.P11600421918647482626

namespace A180324

/-- `(2*n+1)²*C(n+1, 2)/3` -/
def P11600421918647482626.Spec : Prop :=
  ∀ n, P11600421918647482626.a n = (A180324 n : ℚ)

end A180324

/-! ## A180324.P3476746057415675006

`and(1, 2*n)+(2*n+1)*∑[n²]`
-/

namespace A180324.P3476746057415675006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (2 * n) + (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180324.P3476746057415675006

namespace A180324

/-- `and(1, 2*n)+(2*n+1)*∑[n²]` -/
def P3476746057415675006.Spec : Prop :=
  ∀ n, (P3476746057415675006.a n : ℤ) = A180324 n

end A180324

/-! ## A180324.P12048514726643537806

`(2*n+1)*∑[∑[a(n-1)+2]]` with `a(0)=0, a(1)=1`
-/

namespace A180324.P12048514726643537806
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180324.P12048514726643537806

namespace A180324

/-- `(2*n+1)*∑[∑[a(n-1)+2]]` -/
def P12048514726643537806.Spec : Prop :=
  ∀ n, (P12048514726643537806.a n : ℤ) = A180324 n

end A180324

/-! ## A180324.P3878615880064920572

`C(2*n+1, 4)+(2*n+1)*n²`
-/

namespace A180324.P3878615880064920572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 4 + (2 * n + 1) * n ^ 2

end

end A180324.P3878615880064920572

namespace A180324

/-- `C(2*n+1, 4)+(2*n+1)*n²` -/
def P3878615880064920572.Spec : Prop :=
  ∀ n, (P3878615880064920572.a n : ℤ) = A180324 n

end A180324

/-! ## A180324.P2550836335888028452

`∑[A143166(n)]`
-/

namespace A180324.P2550836335888028452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180324.P2550836335888028452

namespace A180324

/-- `∑[A143166(n)]` -/
def P2550836335888028452.Spec : Prop :=
  ∀ n, P2550836335888028452.a n = A180324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2550836335888028452.correct : P2550836335888028452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180324] [A180324.P2550836335888028452.f1, A180324.P2550836335888028452.a, A180324.P13906964173912128798.a] [A143166, A143166.P18077000197895037110.a]

end A180324

/-! ## A180324.P3558939269540509535

`∑[A118465(n)/3]`
-/

namespace A180324.P3558939269540509535
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A118465 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180324.P3558939269540509535

namespace A180324

/-- `∑[A118465(n)/3]` -/
def P3558939269540509535.Spec : Prop :=
  ∀ n, P3558939269540509535.a n = (A180324 n : ℚ)

end A180324

/-! ## A180324.P9193375905926408092

`∑[A259110(n)+n]`
-/

namespace A180324.P9193375905926408092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259110 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180324.P9193375905926408092

namespace A180324

/-- `∑[A259110(n)+n]` -/
def P9193375905926408092.Spec : Prop :=
  ∀ n, P9193375905926408092.a n = A180324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9193375905926408092.correct : P9193375905926408092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180324] [A180324.P9193375905926408092.f1, A180324.P9193375905926408092.a, A180324.P13906964173912128798.a] [A259110, A259110.P15097758536881816686.a, A000447, A000447.P17250821094733215500.a]

end A180324

/-! ## A180324.P12282015222189230426

`A345897(n+1)-n²`
-/

namespace A180324.P12282015222189230426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345897 (n + 1) - (n ^ 2 : ℤ)

end

end A180324.P12282015222189230426

namespace A180324

/-- `A345897(n+1)-n²` -/
def P12282015222189230426.Spec : Prop :=
  ∀ n, P12282015222189230426.a n = A180324 n

end A180324

/-! ## A180324.P1284790049254217215

`∑[A171272(n)-(n+1)]`
-/

namespace A180324.P1284790049254217215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171272 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180324.P1284790049254217215

namespace A180324

/-- `∑[A171272(n)-(n+1)]` -/
def P1284790049254217215.Spec : Prop :=
  ∀ n, P1284790049254217215.a n = A180324 n

end A180324

/-! ## A180324.P4976024895580214419

`∑[A385730(n)]-(n+1)²`
-/

namespace A180324.P4976024895580214419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A180324.P4976024895580214419

namespace A180324

/-- `∑[A385730(n)]-(n+1)²` -/
def P4976024895580214419.Spec : Prop :=
  ∀ n, P4976024895580214419.a n = A180324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4976024895580214419.correct : P4976024895580214419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180324] [A180324.P4976024895580214419.f1, A180324.P4976024895580214419.a, A180324.P13906964173912128798.a] [A385730, A385730.P16131876395834638151.a]

end A180324

/-! ## A180324.P5048663055130425525

`A132124(n)+A072819(n)`
-/

namespace A180324.P5048663055130425525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132124 n + A072819 n

end

end A180324.P5048663055130425525

namespace A180324

/-- `A132124(n)+A072819(n)` -/
def P5048663055130425525.Spec : Prop :=
  ∀ n, P5048663055130425525.a n = A180324 n

end A180324

/-!
# A180326: The non-common part of the smaller number of an amicable pair.

The programs for A180326, there is no canonical definition to state claims against.
-/

/-! ## A180326.P8700499064345815304

`A002025(n+1)/A061469(n+1)`
-/

namespace A180326.P8700499064345815304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002025 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180326.P8700499064345815304

/-! ## A180326.P15227352202592500454

`A002025(n+1)/gcd(A002025(n+1), A002046(n+1))`
-/

namespace A180326.P15227352202592500454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002025 (n + 1) : ℚ) / (Int.gcd (A002025 (n + 1)) (A002046 (n + 1)) : ℚ)

end

end A180326.P15227352202592500454

/-! ## A180326.P11618599535733190011

`(A002046(n+1)-A066539(n+1))/A061469(n+1)`
-/

namespace A180326.P11618599535733190011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002046 (n + 1) - A066539 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180326.P11618599535733190011

/-! ## A180326.P6983101675273496206

`(A180164(n+1)-A002046(n+1))/A061469(n+1)`
-/

namespace A180326.P6983101675273496206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180164 (n + 1) - A002046 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180326.P6983101675273496206

/-! ## A180326.P16964823271361366276

`A180164(n+1)/A061469(n+1)-A180327(n+1)`
-/

namespace A180326.P16964823271361366276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180164 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ) - (A180327 (n + 1) : ℚ)

end

end A180326.P16964823271361366276

/-! ## A180326.P17459572580201570157

`A002025(n+1)/A002046(n+1)*A180327(n+1)`
-/

namespace A180326.P17459572580201570157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002025 (n + 1) : ℚ) / (A002046 (n + 1) : ℚ) * (A180327 (n + 1) : ℚ)

end

end A180326.P17459572580201570157

/-! ## A180326.P10844215490287485484

`A180202(n+1)/(A002046(n+1)*A061469(n+1))`
-/

namespace A180326.P10844215490287485484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180202 (n + 1) : ℚ) / (A002046 (n + 1) * A061469 (n + 1) : ℚ)

end

end A180326.P10844215490287485484

/-! ## A180326.P3160540073399208485

`lcm(A002025(n+1), A180164(n+1))/A180164(n+1)`
-/

namespace A180326.P3160540073399208485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002025 (n + 1)) (A180164 (n + 1)) : ℚ) / (A180164 (n + 1) : ℚ)

end

end A180326.P3160540073399208485

/-! ## A180326.P13682032497810750063

`A259180(2*n+1)/A061469(n+1)`
-/

namespace A180326.P13682032497810750063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259180 (2 * n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180326.P13682032497810750063

/-! ## A180326.P1564072336563539867

`A389097(n+1)/A259180(2*(n+1))`
-/

namespace A180326.P1564072336563539867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389097 (n + 1) : ℚ) / (A259180 (2 * (n + 1)) : ℚ)

end

end A180326.P1564072336563539867

/-!
# A180327: The non-common part of the larger number of an amicable pair.

The programs for A180327, there is no canonical definition to state claims against.
-/

/-! ## A180327.P8678465909471001955

`A002046(n+1)/A061469(n+1)`
-/

namespace A180327.P8678465909471001955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002046 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180327.P8678465909471001955

/-! ## A180327.P8686523283930025152

`A002046(n+1)/gcd(A002025(n+1), A002046(n+1))`
-/

namespace A180327.P8686523283930025152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002046 (n + 1) : ℚ) / (Int.gcd (A002025 (n + 1)) (A002046 (n + 1)) : ℚ)

end

end A180327.P8686523283930025152

/-! ## A180327.P10386106916191698973

`(A066539(n+1)+A002025(n+1))/A061469(n+1)`
-/

namespace A180327.P10386106916191698973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066539 (n + 1) + A002025 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180327.P10386106916191698973

/-! ## A180327.P16829500463402601312

`(A180164(n+1)-A002025(n+1))/A061469(n+1)`
-/

namespace A180327.P16829500463402601312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180164 (n + 1) - A002025 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180327.P16829500463402601312

/-! ## A180327.P1712737150911696716

`A180164(n+1)/A061469(n+1)-A180326(n+1)`
-/

namespace A180327.P1712737150911696716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180164 (n + 1) : ℚ) / (A061469 (n + 1) : ℚ) - (A180326 (n + 1) : ℚ)

end

end A180327.P1712737150911696716

/-! ## A180327.P7224265535490456765

`A002046(n+1)/A002025(n+1)*A180326(n+1)`
-/

namespace A180327.P7224265535490456765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002046 (n + 1) : ℚ) / (A002025 (n + 1) : ℚ) * (A180326 (n + 1) : ℚ)

end

end A180327.P7224265535490456765

/-! ## A180327.P12594234492115424515

`A180202(n+1)/(A002025(n+1)*A061469(n+1))`
-/

namespace A180327.P12594234492115424515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180202 (n + 1) : ℚ) / (A002025 (n + 1) * A061469 (n + 1) : ℚ)

end

end A180327.P12594234492115424515

/-! ## A180327.P17929599961508234102

`lcm(A002046(n+1), A180164(n+1))/A180164(n+1)`
-/

namespace A180327.P17929599961508234102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002046 (n + 1)) (A180164 (n + 1)) : ℚ) / (A180164 (n + 1) : ℚ)

end

end A180327.P17929599961508234102

/-! ## A180327.P3013893371746979765

`A259180(2*(n+1))/A061469(n+1)`
-/

namespace A180327.P3013893371746979765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259180 (2 * (n + 1)) : ℚ) / (A061469 (n + 1) : ℚ)

end

end A180327.P3013893371746979765

/-! ## A180327.P425970594097634335

`A389097(n+1)/A259180(2*n+1)`
-/

namespace A180327.P425970594097634335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389097 (n + 1) : ℚ) / (A259180 (2 * n + 1) : ℚ)

end

end A180327.P425970594097634335

/-!
# A180328: Semiprimes pq such that there is another semiprime rs with (p+1)(q+1)=(r+1)(s+1) and p, q, r, and s distinct primes.

The programs for A180328, there is no canonical definition to state claims against.
-/

/-! ## A180328.P12055385479174770599

`record[A055615(A162283(n+1))]`
-/

namespace A180328.P12055385479174770599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (A162283 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180328.P12055385479174770599

/-! ## A180328.P10349980089738318151

`filter[A162283(n+1), A064911(#)]`
-/

namespace A180328.P10349980089738318151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A180328.P10349980089738318151

/-! ## A180328.P16433266276736026855

`filter[A162283(n+1), A101040(#)]`
-/

namespace A180328.P16433266276736026855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A180328.P16433266276736026855

/-! ## A180328.P16336348974074107376

`filter[A162283(n+1), A123927(#)]`
-/

namespace A180328.P16336348974074107376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123927 (f1 j).toNat = 1) n)

end

end A180328.P16336348974074107376

/-! ## A180328.P13924072508075965395

`filter[A162283(n+1), A280710(#)]`
-/

namespace A180328.P13924072508075965395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A180328.P13924072508075965395

/-!
# A180329: Odd semiprimes pq such that there is another odd semiprime rs with (p+1)(q+1)=(r+1)(s+1) and p, q, r, and s distinct primes.

The programs for A180329, there is no canonical definition to state claims against.
-/

/-! ## A180329.P15118646353413361838

`∩[A096603(n+1), A162283(n+1)]`
-/

namespace A180329.P15118646353413361838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180329.P15118646353413361838

/-! ## A180329.P6920857897466608210

`∩[A096603(n+1), A180328(n+1)]`
-/

namespace A180329.P6920857897466608210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180329.P6920857897466608210

/-!
# A180330: Smallest amicable number of the form 2^n * p * q for which the larger member of the amicable pair has the same form, where p and q are distinct odd primes.

The programs for A180330, there is no canonical definition to state claims against.
-/

/-! ## A180330.P3062314666763462737

`A180650(∑[A180335(n+1)]+2)`
-/

namespace A180330.P3062314666763462737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180650 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A180330.P3062314666763462737

/-!
# A180331: The larger amicable number corresponding to A180330(n).

The programs for A180331, there is no canonical definition to state claims against.
-/

/-! ## A180331.P4519309294048346256

`A180651(∑[A180335(n+1)]+2)`
-/

namespace A180331.P4519309294048346256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180651 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A180331.P4519309294048346256

/-!
# A180332: Primitive Zumkeller numbers.

The programs for A180332, there is no canonical definition to state claims against.
-/

/-! ## A180332.P2375853791339588398

`filter[A094229(n+1), A378537(#)]`
-/

namespace A180332.P2375853791339588398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P2375853791339588398

/-! ## A180332.P13345127553163309328

`filter[A376881(n+1), A378537(#)]`
-/

namespace A180332.P13345127553163309328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P13345127553163309328

/-! ## A180332.P2730726029642612323

`filter[A326133(n+1), A378537(#)]`
-/

namespace A180332.P2730726029642612323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P2730726029642612323

/-! ## A180332.P8851942599069346211

`filter[A344180(n), A378537(#)]`
-/

namespace A180332.P8851942599069346211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P8851942599069346211

/-! ## A180332.P5619467254257442626

`filter[A067290(n+1), A378537(#)]`
-/

namespace A180332.P5619467254257442626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067290 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P5619467254257442626

/-! ## A180332.P4672832335761810817

`eq[1, A378537(n+1)]+1`
-/

namespace A180332.P4672832335761810817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378537 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A180332.P4672832335761810817

/-! ## A180332.P16439604620009816177

`filter[A204829(n+1), A378537(#)]`
-/

namespace A180332.P16439604620009816177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P16439604620009816177

/-! ## A180332.P11440088233990383065

`filter[A083207(n+1), A378537(#)]`
-/

namespace A180332.P11440088233990383065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P11440088233990383065

/-! ## A180332.P1970496655211566419

`∩[A083207(n+1), A376881(n+1)]`
-/

namespace A180332.P1970496655211566419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A180332.P1970496655211566419

/-! ## A180332.P5111720988074452376

`filter[A337381(n+1), A378537(#)]`
-/

namespace A180332.P5111720988074452376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337381 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P5111720988074452376

/-! ## A180332.P2602130978143844981

`filter[A363227(n+1), A378537(#)]`
-/

namespace A180332.P2602130978143844981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P2602130978143844981

/-! ## A180332.P11078338669033101869

`filter[A023196(n+1), A378537(#)]`
-/

namespace A180332.P11078338669033101869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023196 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P11078338669033101869

/-! ## A180332.P10160144628920038977

`filter[A103288(n+1), A378537(#)]`
-/

namespace A180332.P10160144628920038977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P10160144628920038977

/-! ## A180332.P12769843703919337777

`filter[A177052(n+1), A378537(#)]`
-/

namespace A180332.P12769843703919337777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177052 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P12769843703919337777

/-! ## A180332.P5507398751715644568

`filter[A177085(n+1), A378537(#)]`
-/

namespace A180332.P5507398751715644568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P5507398751715644568

/-! ## A180332.P7409075748864343030

`filter[A376880(n+1), A378537(#)]`
-/

namespace A180332.P7409075748864343030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376880 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P7409075748864343030

/-! ## A180332.P17797122545302543498

`filter[A175495(n+1), A378537(#)]`
-/

namespace A180332.P17797122545302543498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P17797122545302543498

/-! ## A180332.P10300384735908404113

`filter[A068354(n+1), A378537(#)]`
-/

namespace A180332.P10300384735908404113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P10300384735908404113

/-! ## A180332.P10922961302479228838

`filter[A363171(n+1), A378537(#)]`
-/

namespace A180332.P10922961302479228838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363171 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P10922961302479228838

/-! ## A180332.P13763393346676284310

`filter[A387941(n+1), A378537(#)]`
-/

namespace A180332.P13763393346676284310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378537 (f1 j).toNat = 1) n)

end

end A180332.P13763393346676284310

/-!
# A180334: a(n) is the least number such that there are n semiprimes pq such that (p+1)(q+1) = a(n) for each semiprime.

The programs for A180334, there is no canonical definition to state claims against.
-/

/-! ## A180334.P372980697428916340

`A205546(A027375(2*(n+1)))*A278486(n+1)`
-/

namespace A180334.P372980697428916340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205546 (A027375 (2 * (n + 1))).toNat * A278486 (n + 1)

end

end A180334.P372980697428916340

/-!
# A180336: Positive numbers l of the form l = A007913(4*k*m^3 - k^4), where 1 <= k <= 5*l, 1 <= m <= 5*l.

The programs for A180336, there is no canonical definition to state claims against.
-/

/-! ## A180336.P6165665162030950113

`record[A000005(5*n²+1)+A004442(n)-n]`
-/

namespace A180336.P6165665162030950113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (5 * n ^ 2 + 1) + (A004442 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180336.P6165665162030950113

/-! ## A180336.P8110566915840215442

`record[A033999(n)+A000005(A212656(n))]`
-/

namespace A180336.P8110566915840215442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A000005 (A212656 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180336.P8110566915840215442

/-! ## A180336.P5247875229683342521

`A147703(n)+A001223(A279571(n+1))`
-/

namespace A180336.P5247875229683342521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147703 n + A001223 (A279571 (n + 1)).toNat

end

end A180336.P5247875229683342521

/-! ## A180336.P2182306252743760743

`eq[A122287(A052304(3*n+5)), A299203(3*n+4)]`
-/

namespace A180336.P2182306252743760743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122287 (A052304 (3 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299203 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A180336.P2182306252743760743

/-!
# A180337: Numbers which cannot be expressed as a sum 1 + p1 + p1*p2 + p1*p2*p3 + ... for some collection of primes {p1, p2, p3, ...}.

The programs for A180337, there is no canonical definition to state claims against.
-/

/-! ## A180337.P12099494192018979

`A392459(n+1)+1`
-/

namespace A180337.P12099494192018979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392459 (n + 1) + 1

end

end A180337.P12099494192018979

/-! ## A180337.P13412450991462623012

`eq[0, A317240(n+1)]+1`
-/

namespace A180337.P13412450991462623012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317240 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A180337.P13412450991462623012

/-! ## A180337.P9512875546318220937

`lt[A317240(round(sqrt(n²+1))), 1]`
-/

namespace A180337.P9512875546318220937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317240 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A180337.P9512875546318220937

/-! ## A180337.P4945850444708545834

`eq[0, A317240(A028310(n))]`
-/

namespace A180337.P4945850444708545834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317240 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A180337.P4945850444708545834

/-! ## A180337.P8556892362114853791

`A020725(eq[0, A317240(n+1)])`
-/

namespace A180337.P8556892362114853791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A180337.P8556892362114853791

/-!
# A180340: Numbers with x digits such that the first x multiples are cyclic permutations of the number, leading 0's omitted (or cyclic numbers).

The programs for A180340, there is no canonical definition to state claims against.
-/

/-! ## A180340.P4292313471613441277

`record[A178505(n+2)]`
-/

namespace A180340.P4292313471613441277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178505 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180340.P4292313471613441277

/-! ## A180340.P9298405357312642764

`A060284(A001913(n+1))`
-/

namespace A180340.P9298405357312642764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060284 (A001913 (n + 1)).toNat

end

end A180340.P9298405357312642764

/-!
# A180341: a(n) = k is the smallest number such that n is the number of distinct primes dividing k^k + 1.

The programs for A180341, there is no canonical definition to state claims against.
-/

/-! ## A180341.P18057437021828286372

`fo[A344869(n)-1]`
-/

namespace A180341.P18057437021828286372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344869 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A180341.P18057437021828286372

/-!
# A180343: a(0)=-4; a(n+1) = 2*a(n) + period 4: repeat 6,1,2,5.

The programs for A180343, the canonical program `A180343.P7415557290983709127` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180343 has offset 0).

The definition of A180343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180343.P15914336275095545423

`ogf((-4+6x+x^2+2x^3+9x^4)/(1-2x-x^4+2x^5))`
-/

namespace A180343.P15914336275095545423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-4, 6, 1, 2, 9] [1, -2, 0, 0, -1, 2] n

end

end A180343.P15914336275095545423

namespace A180343

/-- `ogf((-4+6x+x^2+2x^3+9x^4)/(1-2x-x^4+2x^5))` -/
def P15914336275095545423.Spec : Prop :=
  ∀ n, P15914336275095545423.a n = A180343 n

/-- Found by the tactic `generating_function`. -/
theorem P15914336275095545423.correct : P15914336275095545423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180343, Nat.add_sub_cancel, A180343.P15914336275095545423.a, A180343.P7415557290983709127.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A180343

/-! ## A180343.P7415557290983709127

`2*a(n-1)+a(n-4)-2*a(n-5)` with `a(0)=-4, a(1)=-2, a(2)=-3, a(3)=-4, a(4)=-3`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180343

/-- `2*a(n-1)+a(n-4)-2*a(n-5)` -/
def P7415557290983709127.Spec : Prop :=
  ∀ n, P7415557290983709127.a n = A180343 n

theorem P7415557290983709127.correct : P7415557290983709127.Spec := by
  intro n
  simp only [A180343]

end A180343

/-! ## A180343.P6509893137589971534

`2*a(n-1)+A131800(n+2)` with `a(0)=-4`
-/

namespace A180343.P6509893137589971534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n a =>
  2 * a (n - 1) + A131800 (n + 2)

end

end A180343.P6509893137589971534

namespace A180343

/-- `2*a(n-1)+A131800(n+2)` -/
def P6509893137589971534.Spec : Prop :=
  ∀ n, P6509893137589971534.a n = A180343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6509893137589971534.correct : P6509893137589971534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180343] [A180343.P6509893137589971534.a, A180343.P7415557290983709127.a] [A131800, A131800.P15183140047121067424.a]

end A180343

/-! ## A180343.P9105259628370403834

`A161204(n)-A131800(n+3)`
-/

namespace A180343.P9105259628370403834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161204 n - A131800 (n + 3)

end

end A180343.P9105259628370403834

namespace A180343

/-- `A161204(n)-A131800(n+3)` -/
def P9105259628370403834.Spec : Prop :=
  ∀ n, P9105259628370403834.a n = A180343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9105259628370403834.correct : P9105259628370403834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180343] [A180343.P9105259628370403834.a, A180343.P7415557290983709127.a] [A131800, A131800.P15183140047121067424.a, A161204, A161204.P7572225781243277688.a]

end A180343

/-! ## A180343.P5521944263154001655

`Δ[A161204(n)]-A131800(n)`
-/

namespace A180343.P5521944263154001655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161204 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131800 n

end

end A180343.P5521944263154001655

namespace A180343

/-- `Δ[A161204(n)]-A131800(n)` -/
def P5521944263154001655.Spec : Prop :=
  ∀ n, P5521944263154001655.a n = A180343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5521944263154001655.correct : P5521944263154001655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180343] [A180343.P5521944263154001655.f1, A180343.P5521944263154001655.a, A180343.P7415557290983709127.a] [A131800, A131800.P15183140047121067424.a, A161204, A161204.P7572225781243277688.a]

end A180343

/-! ## A180343.P4580010485887746952

`Δ[A139800(n)+A087960(n)]-(or(1, n)+n)%8`
-/

namespace A180343.P4580010485887746952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139800 n + A087960 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (((Nat.lor 1 n + n) % 8 : ℕ) : ℤ)

end

end A180343.P4580010485887746952

namespace A180343

/-- `Δ[A139800(n)+A087960(n)]-(or(1, n)+n)%8` -/
def P4580010485887746952.Spec : Prop :=
  ∀ n, P4580010485887746952.a n = A180343 n

end A180343

/-! ## A180343.P1000761500172285456

`Δ[A115851(n)]-A010702(A028242(n))`
-/

namespace A180343.P1000761500172285456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A010702 (A028242 n).toNat

end

end A180343.P1000761500172285456

namespace A180343

/-- `Δ[A115851(n)]-A010702(A028242(n))` -/
def P1000761500172285456.Spec : Prop :=
  ∀ n, P1000761500172285456.a n = A180343 n

end A180343

/-! ## A180343.P6609760713057814864

`Δ[A139800(n)+A087960(n)]-A131800(n)`
-/

namespace A180343.P6609760713057814864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139800 n + A087960 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131800 n

end

end A180343.P6609760713057814864

namespace A180343

/-- `Δ[A139800(n)+A087960(n)]-A131800(n)` -/
def P6609760713057814864.Spec : Prop :=
  ∀ n, P6609760713057814864.a n = A180343 n

end A180343

/-! ## A180343.P13412398769268954508

`Δ[A228826(n)+A181586(n)]-A131800(n)`
-/

namespace A180343.P13412398769268954508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228826 n + A181586 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131800 n

end

end A180343.P13412398769268954508

namespace A180343

/-- `Δ[A228826(n)+A181586(n)]-A131800(n)` -/
def P13412398769268954508.Spec : Prop :=
  ∀ n, P13412398769268954508.a n = A180343 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13412398769268954508.correct : P13412398769268954508.Spec := by
  sequence_tactic Tactics.window7_closers_references [A180343] [A180343.P13412398769268954508.f1, A180343.P13412398769268954508.a, A180343.P7415557290983709127.a] [A131800, A131800.P15183140047121067424.a, A181586, A181586.P18149457714210898442.a, A228826, A228826.P12349353285794542265.a]

end A180343

/-!
# A180344: Four-digit semiprimes that are concatenation and product of two 2-digit primes.

The programs for A180344, there is no canonical definition to state claims against.
-/

/-! ## A180344.P7614603112320027836

`A243749(n+3)^A327366(A098743(n))`
-/

namespace A180344.P7614603112320027836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243749 (n + 3) : ℚ) ^ (A327366 (A098743 n).toNat : ℤ)

end

end A180344.P7614603112320027836

/-! ## A180344.P11690963892059884689

`A243749(n+3)^A243753(A243745(n))`
-/

namespace A180344.P11690963892059884689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243749 (n + 3) : ℚ) ^ (A243753 (A243745 (n + 10)).toNat : ℤ)

end

end A180344.P11690963892059884689

/-! ## A180344.P1953457423082418793

`A243749(n+3)%A153406(A000991(n))`
-/

namespace A180344.P1953457423082418793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243749 (n + 3)) (A153406 (A000991 n).toNat)

end

end A180344.P1953457423082418793

/-! ## A180344.P12642616526681413179

`A089608(A195278(n+1))*A243749(n+3)`
-/

namespace A180344.P12642616526681413179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089608 (A195278 (n + 1)).toNat * A243749 (n + 3)

end

end A180344.P12642616526681413179

/-! ## A180344.P11266301204869271826

`A243749(n+3)*A277790(A072982(n+1))`
-/

namespace A180344.P11266301204869271826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243749 (n + 3) * A277790 (A072982 (n + 1)).toNat

end

end A180344.P11266301204869271826

/-!
# A180346: Primes that divide every circular permutation of the digits of at least one number of the form 123...(k-1)(k) (see A007908), where k is 3 digits long (that is, for some k in the range 99 < k < 1000).

The programs for A180346, there is no canonical definition to state claims against.
-/

/-! ## A180346.P12214302910940020794

`A000040(lt[A201268(n+1), A201300(n+1)])`
-/

namespace A180346.P12214302910940020794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201300 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A180346.P12214302910940020794

/-! ## A180346.P6998993249431330162

`p?[A007401(n+1)*A339047(n+1)]`
-/

namespace A180346.P6998993249431330162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007401 (n + 1) * A339047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A180346.P6998993249431330162

/-! ## A180346.P2198582835938400344

`p?[lcm(A007401(n+2), A339047(n+2))]`
-/

namespace A180346.P2198582835938400344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007401 (n + 2)) (A339047 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A180346.P2198582835938400344

/-! ## A180346.P10505095567681573984

`A000040(∑[(A007376(2^n+1-n)%3)!])`
-/

namespace A180346.P10505095567681573984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.tmod (A007376 (2 ^ n + 1 - n)) 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180346.P10505095567681573984

/-! ## A180346.P693621436949675208

`eq[A064722(n+1), A329504(A329504(n+4))]`
-/

namespace A180346.P693621436949675208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329504 (A329504 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A180346.P693621436949675208

/-!
# A180347: The number of n-digit numbers requiring 4 nonzero squares in their representation as sum of squares.

The programs for A180347, there is no canonical definition to state claims against.
-/

/-! ## A180347.P7997648829335140256

`A327125(n)+A014682(10^n-1)`
-/

namespace A180347.P7997648829335140256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327125 n + A014682 (10 ^ n - 1)

end

end A180347.P7997648829335140256

/-! ## A180347.P2188189129351982263

`A128174(n+1)+A014682(10^n-1)`
-/

namespace A180347.P2188189129351982263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128174 (n + 1) + A014682 (10 ^ n - 1)

end

end A180347.P2188189129351982263

/-!
# A180349: Gog words avoiding the subpattern 312.

The programs for A180349, there is no canonical definition to state claims against.
-/

/-! ## A180349.P912990209635352341

`∑[A241816(∏[A054428(n+1)])]`
-/

namespace A180349.P912990209635352341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054428 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180349.P912990209635352341

/-! ## A180349.P16944106367603708322

`∑[A241816(∏[A348018(n+1)])]`
-/

namespace A180349.P16944106367603708322
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348018 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241816 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A180349.P16944106367603708322

/-!
# A180350: G.f.: Sum_{n>=0} a(n)*x^n/n!^5 = [ Sum_{n>=0} x^n/n!^5 ]^3.

The programs for A180350, the canonical program `A180350.P8175380425348657160` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180350 has offset 0).

The definition of A180350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180350.P8175380425348657160

`∑{#}[n, C(n, #)^5*A005261(#)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180350

/-- `∑{#}[n, C(n, #)^5*A005261(#)]` -/
def P8175380425348657160.Spec : Prop :=
  ∀ n, P8175380425348657160.a n = A180350 n

theorem P8175380425348657160.correct : P8175380425348657160.Spec := by
  intro n
  simp only [A180350]

end A180350

/-!
# A180351: Smallest m such that tau(m!) > 10^(10^n).

The programs for A180351, there is no canonical definition to state claims against.
-/

/-! ## A180351.P14778923673907028795

`A098109(10^n)`
-/

namespace A180351.P14778923673907028795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098109 (10 ^ n)

end

end A180351.P14778923673907028795

/-!
# A180352: A permutation of Motzkin numbers by reversal of indices in blocks of length 7.

The programs for A180352, the canonical program `A180352.P10272901100519998822` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180352 has offset 1).

The definition of A180352 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180352.P10272901100519998822

`A001006(7-(2*n%7-n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180352

/-- `A001006(7-(2*n%7-n))` -/
def P10272901100519998822.Spec : Prop :=
  ∀ n, P10272901100519998822.a n = A180352 (n + 1)

theorem P10272901100519998822.correct : P10272901100519998822.Spec := by
  intro n
  simp only [A180352, Nat.add_sub_cancel]

end A180352

/-! ## A180352.P7646524671071711009

`A086246(9-(A010876(n)+A010876(n)-n))`
-/

namespace A180352.P7646524671071711009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086246 (9 - (A010876 n + (A010876 n - (n : ℤ)))).toNat

end

end A180352.P7646524671071711009

namespace A180352

/-- `A086246(9-(A010876(n)+A010876(n)-n))` -/
def P7646524671071711009.Spec : Prop :=
  ∀ n, P7646524671071711009.a n = A180352 (n + 1)

end A180352

/-!
# A180353: a(n) = n^n * prime(n).

The programs for A180353, the canonical program `A180353.P17594568052291493863` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180353 has offset 1).

The definition of A180353 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^(n+1)*A000040(n+1)` (program `A180353.P17594568052291493863`, by `A180353.P17594568052291493863.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180353.P17594568052291493863

`(n+1)^(n+1)*A000040(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180353

/-- `(n+1)^(n+1)*A000040(n+1)` -/
def P17594568052291493863.Spec : Prop :=
  ∀ n, P17594568052291493863.a n = A180353 (n + 1)

theorem P17594568052291493863.correct : P17594568052291493863.Spec := by
  intro n
  simp only [A180353, Nat.add_sub_cancel]

end A180353

/-! ## A180353.P7499144306880481257

`(n+1)^(n+1)*p?[comp[n²]]`
-/

namespace A180353.P7499144306880481257
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ (n + 1) * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A180353.P7499144306880481257

namespace A180353

/-- `(n+1)^(n+1)*p?[comp[n²]]` -/
def P7499144306880481257.Spec : Prop :=
  ∀ n, (P7499144306880481257.a n : ℤ) = A180353 (n + 1)

end A180353

/-! ## A180353.P6099407400649507214

`eq[1, ∑{e}[n, #]]*(n+1)^(n+1)`
-/

namespace A180353.P6099407400649507214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n * (n + 1) ^ (n + 1)

end

end A180353.P6099407400649507214

namespace A180353

/-- `eq[1, ∑{e}[n, #]]*(n+1)^(n+1)` -/
def P6099407400649507214.Spec : Prop :=
  ∀ n, (P6099407400649507214.a n : ℤ) = A180353 (n + 1)

end A180353

/-! ## A180353.P3973495514861266121

`(n+1)^(n+1)*record[∑{p}[n+2, #]]`
-/

namespace A180353.P3973495514861266121
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ (n + 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180353.P3973495514861266121

namespace A180353

/-- `(n+1)^(n+1)*record[∑{p}[n+2, #]]` -/
def P3973495514861266121.Spec : Prop :=
  ∀ n, (P3973495514861266121.a n : ℤ) = A180353 (n + 1)

end A180353

/-! ## A180353.P12856272846201653840

`A033286(1+n)*(n+1)^n`
-/

namespace A180353.P12856272846201653840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033286 (1 + n) * ((n + 1) ^ n : ℤ)

end

end A180353.P12856272846201653840

namespace A180353

/-- `A033286(1+n)*(n+1)^n` -/
def P12856272846201653840.Spec : Prop :=
  ∀ n, P12856272846201653840.a n = A180353 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12856272846201653840.correct : P12856272846201653840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180353] [A180353.P12856272846201653840.a, A180353.P17594568052291493863.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A033286, A033286.P2794343547372572705.a]

end A180353

/-! ## A180353.P3011254111270300158

`(1+n)^n*∑[A090942(n+1)]`
-/

namespace A180353.P3011254111270300158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180353.P3011254111270300158

namespace A180353

/-- `(1+n)^n*∑[A090942(n+1)]` -/
def P3011254111270300158.Spec : Prop :=
  ∀ n, P3011254111270300158.a n = A180353 (n + 1)

end A180353

/-! ## A180353.P3627884943881253148

`(1+n)^(n+1)*Δ[A007504(n)]`
-/

namespace A180353.P3627884943881253148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ (n + 1) : ℤ) * (f1 (n + 1) - f1 n)

end

end A180353.P3627884943881253148

namespace A180353

/-- `(1+n)^(n+1)*Δ[A007504(n)]` -/
def P3627884943881253148.Spec : Prop :=
  ∀ n, P3627884943881253148.a n = A180353 (n + 1)

end A180353

/-! ## A180353.P3300337004922588470

`(n+1)^(n+1)*A216884(n+1)`
-/

namespace A180353.P3300337004922588470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (n + 1) : ℤ) * A216884 (n + 1)

end

end A180353.P3300337004922588470

namespace A180353

/-- `(n+1)^(n+1)*A216884(n+1)` -/
def P3300337004922588470.Spec : Prop :=
  ∀ n, P3300337004922588470.a n = A180353 (n + 1)

end A180353

/-! ## A180353.P9372129092863020012

`(n+1)^(n+1)*∑[A054541(n+1)]`
-/

namespace A180353.P9372129092863020012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180353.P9372129092863020012

namespace A180353

/-- `(n+1)^(n+1)*∑[A054541(n+1)]` -/
def P9372129092863020012.Spec : Prop :=
  ∀ n, P9372129092863020012.a n = A180353 (n + 1)

end A180353

/-! ## A180353.P331530018921937925

`(∑[A075526(n)]+1)*(n+1)^(n+1)`
-/

namespace A180353.P331530018921937925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * ((n + 1) ^ (n + 1) : ℤ)

end

end A180353.P331530018921937925

namespace A180353

/-- `(∑[A075526(n)]+1)*(n+1)^(n+1)` -/
def P331530018921937925.Spec : Prop :=
  ∀ n, P331530018921937925.a n = A180353 (n + 1)

end A180353

/-!
# A180354: a(n) = n^4 + 4*n.

The programs for A180354, the canonical program `A180354.P5694400749555281173` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180354 has offset 0).

The definition of A180354 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4+4*n` (program `A180354.P5694400749555281173`, by `A180354.P5694400749555281173.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180354.P5694400749555281173

`n^4+4*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180354

/-- `n^4+4*n` -/
def P5694400749555281173.Spec : Prop :=
  ∀ n, (P5694400749555281173.a n : ℤ) = A180354 n

theorem P5694400749555281173.correct : P5694400749555281173.Spec := by
  intro n
  simp only [A180354]

end A180354

/-! ## A180354.P9324999810523601294

`ogf((5x-x^2+23x^3-3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A180354.P9324999810523601294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -1, 23, -3] [1, -5, 10, -10, 5, -1] n

end

end A180354.P9324999810523601294

namespace A180354

/-- `ogf((5x-x^2+23x^3-3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P9324999810523601294.Spec : Prop :=
  ∀ n, P9324999810523601294.a n = A180354 n

/-- Found by the tactic `generating_function`. -/
theorem P9324999810523601294.correct : P9324999810523601294.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180354, Nat.add_sub_cancel, A180354.P9324999810523601294.a, A180354.P5694400749555281173.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A180354

/-! ## A180354.P16341963685601389285

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=5, a(2)=24, a(3)=93, a(4)=272`
-/

namespace A180354.P16341963685601389285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 24, 93, 272] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A180354.P16341963685601389285

namespace A180354

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P16341963685601389285.Spec : Prop :=
  ∀ n, P16341963685601389285.a n = A180354 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16341963685601389285.correct : P16341963685601389285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A180354, Nat.add_sub_cancel, A180354.P16341963685601389285.a, A180354.P5694400749555281173.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A180354, Nat.add_sub_cancel, A180354.P16341963685601389285.a, A180354.P5694400749555281173.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A180354

/-! ## A180354.P2432816671306428350

`n*(gcd(n, n)²*n+4)`
-/

namespace A180354.P2432816671306428350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.gcd n n ^ 2 * n + 4)

end

end A180354.P2432816671306428350

namespace A180354

/-- `n*(gcd(n, n)²*n+4)` -/
def P2432816671306428350.Spec : Prop :=
  ∀ n, (P2432816671306428350.a n : ℤ) = A180354 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P2432816671306428350.correct : P2432816671306428350.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P2432816671306428350.a, A180354.P5694400749555281173.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A180354

/-! ## A180354.P37795036942639152

`(lcm(n*n², n)+4)*n`
-/

namespace A180354.P37795036942639152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n * n ^ 2) n + 4) * n

end

end A180354.P37795036942639152

namespace A180354

/-- `(lcm(n*n², n)+4)*n` -/
def P37795036942639152.Spec : Prop :=
  ∀ n, (P37795036942639152.a n : ℤ) = A180354 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P37795036942639152.correct : P37795036942639152.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P37795036942639152.a, A180354.P5694400749555281173.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A180354

/-! ## A180354.P6378752114113687536

`(4+n%comp[∑[n]]*n²)*n`
-/

namespace A180354.P6378752114113687536
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 + n % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n * n ^ 2) * n

end

end A180354.P6378752114113687536

namespace A180354

/-- `(4+n%comp[∑[n]]*n²)*n` -/
def P6378752114113687536.Spec : Prop :=
  ∀ n, (P6378752114113687536.a n : ℤ) = A180354 n

end A180354

/-! ## A180354.P5132044708655253103

`n*A274077(n)`
-/

namespace A180354.P5132044708655253103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A274077 n

end

end A180354.P5132044708655253103

namespace A180354

/-- `n*A274077(n)` -/
def P5132044708655253103.Spec : Prop :=
  ∀ n, P5132044708655253103.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P5132044708655253103.correct : P5132044708655253103.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P5132044708655253103.a, A180354.P5694400749555281173.a, A274077, A274077.P15358951018328832752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P13055737721607959540

`n*(A084378(n)+1)`
-/

namespace A180354.P13055737721607959540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084378 n + 1)

end

end A180354.P13055737721607959540

namespace A180354

/-- `n*(A084378(n)+1)` -/
def P13055737721607959540.Spec : Prop :=
  ∀ n, P13055737721607959540.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P13055737721607959540.correct : P13055737721607959540.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P13055737721607959540.a, A180354.P5694400749555281173.a, A084378, A084378.P12410888067211315786.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P4421803546248835101

`n*(A084380(n)+2)`
-/

namespace A180354.P4421803546248835101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084380 n + 2)

end

end A180354.P4421803546248835101

namespace A180354

/-- `n*(A084380(n)+2)` -/
def P4421803546248835101.Spec : Prop :=
  ∀ n, P4421803546248835101.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P4421803546248835101.correct : P4421803546248835101.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P4421803546248835101.a, A180354.P5694400749555281173.a, A084380, A084380.P6829574100812521440.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P5610250011090862076

`n*(A084381(n)-1)`
-/

namespace A180354.P5610250011090862076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084381 n - 1)

end

end A180354.P5610250011090862076

namespace A180354

/-- `n*(A084381(n)-1)` -/
def P5610250011090862076.Spec : Prop :=
  ∀ n, P5610250011090862076.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P5610250011090862076.correct : P5610250011090862076.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P5610250011090862076.a, A180354.P5694400749555281173.a, A084381, A084381.P13489523062464461301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P12649657116323236652

`n*(A084382(n)-2)`
-/

namespace A180354.P12649657116323236652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084382 n - 2)

end

end A180354.P12649657116323236652

namespace A180354

/-- `n*(A084382(n)-2)` -/
def P12649657116323236652.Spec : Prop :=
  ∀ n, P12649657116323236652.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P12649657116323236652.correct : P12649657116323236652.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P12649657116323236652.a, A180354.P5694400749555281173.a, A084382, A084382.P5802453322173886620.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P9725336615507749285

`n*(A000578(n)+4)`
-/

namespace A180354.P9725336615507749285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000578 n + 4)

end

end A180354.P9725336615507749285

namespace A180354

/-- `n*(A000578(n)+4)` -/
def P9725336615507749285.Spec : Prop :=
  ∀ n, P9725336615507749285.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P9725336615507749285.correct : P9725336615507749285.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P9725336615507749285.a, A180354.P5694400749555281173.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P2046130384586784139

`n*(A084377(n)-3)`
-/

namespace A180354.P2046130384586784139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084377 n - 3)

end

end A180354.P2046130384586784139

namespace A180354

/-- `n*(A084377(n)-3)` -/
def P2046130384586784139.Spec : Prop :=
  ∀ n, P2046130384586784139.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P2046130384586784139.correct : P2046130384586784139.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P2046130384586784139.a, A180354.P5694400749555281173.a, A084377, A084377.P14432466081675126345.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P3115689260146747717

`n*(5-A024001(n))`
-/

namespace A180354.P3115689260146747717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (5 - A024001 n)

end

end A180354.P3115689260146747717

namespace A180354

/-- `n*(5-A024001(n))` -/
def P3115689260146747717.Spec : Prop :=
  ∀ n, P3115689260146747717.a n = A180354 n

/-- Found by the tactic `unfold_references`. -/
theorem P3115689260146747717.correct : P3115689260146747717.Spec := by
  intro n
  simp only [A180354, Nat.add_sub_cancel, A180354.P3115689260146747717.a, A180354.P5694400749555281173.a, A024001, A024001.P5407789940977000596.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180354

/-! ## A180354.P5268177736091706609

`lcm(A195161(n), A274077(n))`
-/

namespace A180354.P5268177736091706609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A195161 n) (A274077 n)

end

end A180354.P5268177736091706609

namespace A180354

/-- `lcm(A195161(n), A274077(n))` -/
def P5268177736091706609.Spec : Prop :=
  ∀ n, (P5268177736091706609.a n : ℤ) = A180354 n

end A180354

/-!
# A180355: a(n) = n^5 + 5n.

The programs for A180355, the canonical program `A180355.P15220514206579301927` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180355 has offset 0).

The definition of A180355 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^5+5*n` (program `A180355.P15220514206579301927`, by `A180355.P15220514206579301927.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180355.P15220514206579301927

`n^5+5*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180355

/-- `n^5+5*n` -/
def P15220514206579301927.Spec : Prop :=
  ∀ n, (P15220514206579301927.a n : ℤ) = A180355 n

theorem P15220514206579301927.correct : P15220514206579301927.Spec := by
  intro n
  simp only [A180355]

end A180355

/-! ## A180355.P16359849320568832059

`ogf((6x+6x^2+96x^3+6x^4+6x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A180355.P16359849320568832059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 6, 96, 6, 6] [1, -6, 15, -20, 15, -6, 1] n

end

end A180355.P16359849320568832059

namespace A180355

/-- `ogf((6x+6x^2+96x^3+6x^4+6x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P16359849320568832059.Spec : Prop :=
  ∀ n, P16359849320568832059.a n = A180355 n

/-- Found by the tactic `generating_function`. -/
theorem P16359849320568832059.correct : P16359849320568832059.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180355, Nat.add_sub_cancel, A180355.P16359849320568832059.a, A180355.P15220514206579301927.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A180355

/-! ## A180355.P5881064995297943772

`(or(6, n^4)-1)*n`
-/

namespace A180355.P5881064995297943772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 6 (n ^ 4) : ℤ) - 1) * (n : ℤ)

end

end A180355.P5881064995297943772

namespace A180355

/-- `(or(6, n^4)-1)*n` -/
def P5881064995297943772.Spec : Prop :=
  ∀ n, P5881064995297943772.a n = A180355 n

end A180355

/-! ## A180355.P17590120683633851052

`lcm(2, n*(n²²+5))`
-/

namespace A180355.P17590120683633851052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n * ((n ^ 2) ^ 2 + 5))

end

end A180355.P17590120683633851052

namespace A180355

/-- `lcm(2, n*(n²²+5))` -/
def P17590120683633851052.Spec : Prop :=
  ∀ n, (P17590120683633851052.a n : ℤ) = A180355 n

end A180355

/-! ## A180355.P9631878972271259307

`n*(Δ[C(n, 2)²]*n+5)`
-/

namespace A180355.P9631878972271259307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * (n : ℤ) + 5)

end

end A180355.P9631878972271259307

namespace A180355

/-- `n*(Δ[C(n, 2)²]*n+5)` -/
def P9631878972271259307.Spec : Prop :=
  ∀ n, P9631878972271259307.a n = A180355 n

/-- Found by the tactic `unfold_references`. -/
theorem P9631878972271259307.correct : P9631878972271259307.Spec := by
  intro n
  simp only [A180355, Nat.add_sub_cancel, A180355.P9631878972271259307.f1, A180355.P9631878972271259307.a, A180355.P15220514206579301927.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A180355

/-! ## A180355.P6006831676851707110

`n*(A057781(n)+1)`
-/

namespace A180355.P6006831676851707110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A057781 n + 1)

end

end A180355.P6006831676851707110

namespace A180355

/-- `n*(A057781(n)+1)` -/
def P6006831676851707110.Spec : Prop :=
  ∀ n, P6006831676851707110.a n = A180355 n

/-- Found by the tactic `unfold_references`. -/
theorem P6006831676851707110.correct : P6006831676851707110.Spec := by
  intro n
  simp only [A180355, Nat.add_sub_cancel, A180355.P6006831676851707110.a, A180355.P15220514206579301927.a, A057781, A057781.P5803759320674587886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180355

/-! ## A180355.P13409773079809699057

`n*(A002523(n)+4)`
-/

namespace A180355.P13409773079809699057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A002523 n + 4)

end

end A180355.P13409773079809699057

namespace A180355

/-- `n*(A002523(n)+4)` -/
def P13409773079809699057.Spec : Prop :=
  ∀ n, P13409773079809699057.a n = A180355 n

/-- Found by the tactic `unfold_references`. -/
theorem P13409773079809699057.correct : P13409773079809699057.Spec := by
  intro n
  simp only [A180355, Nat.add_sub_cancel, A180355.P13409773079809699057.a, A180355.P15220514206579301927.a, A002523, A002523.P178649398705969946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180355

/-! ## A180355.P10648171051024480633

`n*(A000583(n)+5)`
-/

namespace A180355.P10648171051024480633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000583 n + 5)

end

end A180355.P10648171051024480633

namespace A180355

/-- `n*(A000583(n)+5)` -/
def P10648171051024480633.Spec : Prop :=
  ∀ n, P10648171051024480633.a n = A180355 n

/-- Found by the tactic `unfold_references`. -/
theorem P10648171051024480633.correct : P10648171051024480633.Spec := by
  intro n
  simp only [A180355, Nat.add_sub_cancel, A180355.P10648171051024480633.a, A180355.P15220514206579301927.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180355

/-! ## A180355.P16923044728178256054

`n*(fp[sqrt(n+1)]²+5)`
-/

namespace A180355.P16923044728178256054
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 ^ 2 + 5)

end

end A180355.P16923044728178256054

namespace A180355

/-- `n*(fp[sqrt(n+1)]²+5)` -/
def P16923044728178256054.Spec : Prop :=
  ∀ n, (P16923044728178256054.a n : ℤ) = A180355 n

end A180355

/-! ## A180355.P17481997061555893492

`n*A117951(n²)`
-/

namespace A180355.P17481997061555893492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A117951 (n ^ 2)

end

end A180355.P17481997061555893492

namespace A180355

/-- `n*A117951(n²)` -/
def P17481997061555893492.Spec : Prop :=
  ∀ n, P17481997061555893492.a n = A180355 n

/-- Found by the tactic `unfold_references`. -/
theorem P17481997061555893492.correct : P17481997061555893492.Spec := by
  intro n
  simp only [A180355, Nat.add_sub_cancel, A180355.P17481997061555893492.a, A180355.P15220514206579301927.a, A117951, A117951.P4672434833455775897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180355

/-!
# A180356: a(n) = n^6 + 6n.

The programs for A180356, the canonical program `A180356.P12617326361927608292` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180356 has offset 0).

The definition of A180356 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^6+6*n` (program `A180356.P12617326361927608292`, by `A180356.P12617326361927608292.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180356.P12617326361927608292

`n^6+6*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180356

/-- `n^6+6*n` -/
def P12617326361927608292.Spec : Prop :=
  ∀ n, (P12617326361927608292.a n : ℤ) = A180356 n

theorem P12617326361927608292.correct : P12617326361927608292.Spec := by
  intro n
  simp only [A180356]

end A180356

/-! ## A180356.P13287392956018522973

`ogf((7x+27x^2+362x^3+242x^4+87x^5-5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A180356.P13287392956018522973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 27, 362, 242, 87, -5] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A180356.P13287392956018522973

namespace A180356

/-- `ogf((7x+27x^2+362x^3+242x^4+87x^5-5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13287392956018522973.Spec : Prop :=
  ∀ n, P13287392956018522973.a n = A180356 n

/-- Found by the tactic `generating_function`. -/
theorem P13287392956018522973.correct : P13287392956018522973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A180356, Nat.add_sub_cancel, A180356.P13287392956018522973.a, A180356.P12617326361927608292.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A180356

/-! ## A180356.P5044037133451105833

`(6+A000584(n))*n`
-/

namespace A180356.P5044037133451105833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 + A000584 n) * (n : ℤ)

end

end A180356.P5044037133451105833

namespace A180356

/-- `(6+A000584(n))*n` -/
def P5044037133451105833.Spec : Prop :=
  ∀ n, P5044037133451105833.a n = A180356 n

/-- Found by the tactic `unfold_references`. -/
theorem P5044037133451105833.correct : P5044037133451105833.Spec := by
  intro n
  simp only [A180356, Nat.add_sub_cancel, A180356.P5044037133451105833.a, A180356.P12617326361927608292.a, A000584, A000584.P5477385692209315495.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180356

/-! ## A180356.P8008265930910962092

`n*(7-A024003(n))`
-/

namespace A180356.P8008265930910962092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (7 - A024003 n)

end

end A180356.P8008265930910962092

namespace A180356

/-- `n*(7-A024003(n))` -/
def P8008265930910962092.Spec : Prop :=
  ∀ n, P8008265930910962092.a n = A180356 n

/-- Found by the tactic `unfold_references`. -/
theorem P8008265930910962092.correct : P8008265930910962092.Spec := by
  intro n
  simp only [A180356, Nat.add_sub_cancel, A180356.P8008265930910962092.a, A180356.P12617326361927608292.a, A024003, A024003.P9184774219160180946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180356

/-! ## A180356.P17785182056077699113

`n*(n*A000583(n)+6)`
-/

namespace A180356.P17785182056077699113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A000583 n + 6)

end

end A180356.P17785182056077699113

namespace A180356

/-- `n*(n*A000583(n)+6)` -/
def P17785182056077699113.Spec : Prop :=
  ∀ n, P17785182056077699113.a n = A180356 n

/-- Found by the tactic `unfold_references`. -/
theorem P17785182056077699113.correct : P17785182056077699113.Spec := by
  intro n
  simp only [A180356, Nat.add_sub_cancel, A180356.P17785182056077699113.a, A180356.P12617326361927608292.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180356

/-!
# A180357: a(n) = n^7 + 7*n.

The programs for A180357, the canonical program `A180357.P1929126124502109508` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180357 has offset 0).

The definition of A180357 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^7+7*n` (program `A180357.P1929126124502109508`, by `A180357.P1929126124502109508.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180357.P1929126124502109508

`n^7+7*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180357

/-- `n^7+7*n` -/
def P1929126124502109508.Spec : Prop :=
  ∀ n, (P1929126124502109508.a n : ℤ) = A180357 n

theorem P1929126124502109508.correct : P1929126124502109508.Spec := by
  intro n
  simp only [A180357]

end A180357

/-! ## A180357.P14213508660160409722

`(A002604(n)+6)*n`
-/

namespace A180357.P14213508660160409722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002604 n + 6) * (n : ℤ)

end

end A180357.P14213508660160409722

namespace A180357

/-- `(A002604(n)+6)*n` -/
def P14213508660160409722.Spec : Prop :=
  ∀ n, P14213508660160409722.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P14213508660160409722.correct : P14213508660160409722.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P14213508660160409722.a, A180357.P1929126124502109508.a, A002604, A002604.P7413616626921950618.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-! ## A180357.P12740519117519447003

`n*(A001014(n)+7)`
-/

namespace A180357.P12740519117519447003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A001014 n + 7)

end

end A180357.P12740519117519447003

namespace A180357

/-- `n*(A001014(n)+7)` -/
def P12740519117519447003.Spec : Prop :=
  ∀ n, P12740519117519447003.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P12740519117519447003.correct : P12740519117519447003.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P12740519117519447003.a, A180357.P1929126124502109508.a, A001014, A001014.P10270364271630987481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-! ## A180357.P17778582401561432610

`(7+A000578(n)²)*n`
-/

namespace A180357.P17778582401561432610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 + A000578 n ^ 2) * (n : ℤ)

end

end A180357.P17778582401561432610

namespace A180357

/-- `(7+A000578(n)²)*n` -/
def P17778582401561432610.Spec : Prop :=
  ∀ n, P17778582401561432610.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P17778582401561432610.correct : P17778582401561432610.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P17778582401561432610.a, A180357.P1929126124502109508.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-! ## A180357.P15993693206902728595

`n*(n*A000584(n)+7)`
-/

namespace A180357.P15993693206902728595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A000584 n + 7)

end

end A180357.P15993693206902728595

namespace A180357

/-- `n*(n*A000584(n)+7)` -/
def P15993693206902728595.Spec : Prop :=
  ∀ n, P15993693206902728595.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P15993693206902728595.correct : P15993693206902728595.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P15993693206902728595.a, A180357.P1929126124502109508.a, A000584, A000584.P5477385692209315495.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-! ## A180357.P17367186491033339121

`(A000583(n)*n²+7)*n`
-/

namespace A180357.P17367186491033339121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000583 n * (n ^ 2 : ℤ) + 7) * (n : ℤ)

end

end A180357.P17367186491033339121

namespace A180357

/-- `(A000583(n)*n²+7)*n` -/
def P17367186491033339121.Spec : Prop :=
  ∀ n, P17367186491033339121.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P17367186491033339121.correct : P17367186491033339121.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P17367186491033339121.a, A180357.P1929126124502109508.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-! ## A180357.P9720569210285884365

`n*A084377(n²)`
-/

namespace A180357.P9720569210285884365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A084377 (n ^ 2)

end

end A180357.P9720569210285884365

namespace A180357

/-- `n*A084377(n²)` -/
def P9720569210285884365.Spec : Prop :=
  ∀ n, P9720569210285884365.a n = A180357 n

/-- Found by the tactic `unfold_references`. -/
theorem P9720569210285884365.correct : P9720569210285884365.Spec := by
  intro n
  simp only [A180357, Nat.add_sub_cancel, A180357.P9720569210285884365.a, A180357.P1929126124502109508.a, A084377, A084377.P14432466081675126345.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180357

/-!
# A180358: a(n) = n^8+8n.

The programs for A180358, the canonical program `A180358.P15322960870990214232` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180358 has offset 0).

The definition of A180358 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8+8*n` (program `A180358.P15322960870990214232`, by `A180358.P15322960870990214232.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180358.P15322960870990214232

`n^8+8*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180358

/-- `n^8+8*n` -/
def P15322960870990214232.Spec : Prop :=
  ∀ n, (P15322960870990214232.a n : ℤ) = A180358 n

theorem P15322960870990214232.correct : P15322960870990214232.Spec := by
  intro n
  simp only [A180358]

end A180358

/-! ## A180358.P1842034074969724697

`n*(A001015(n)+8)`
-/

namespace A180358.P1842034074969724697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A001015 n + 8)

end

end A180358.P1842034074969724697

namespace A180358

/-- `n*(A001015(n)+8)` -/
def P1842034074969724697.Spec : Prop :=
  ∀ n, P1842034074969724697.a n = A180358 n

/-- Found by the tactic `unfold_references`. -/
theorem P1842034074969724697.correct : P1842034074969724697.Spec := by
  intro n
  simp only [A180358, Nat.add_sub_cancel, A180358.P1842034074969724697.a, A180358.P15322960870990214232.a, A001015, A001015.P16876498052081657174.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180358

/-! ## A180358.P3078816071356393517

`(9-A024005(n))*n`
-/

namespace A180358.P3078816071356393517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 - A024005 n) * (n : ℤ)

end

end A180358.P3078816071356393517

namespace A180358

/-- `(9-A024005(n))*n` -/
def P3078816071356393517.Spec : Prop :=
  ∀ n, P3078816071356393517.a n = A180358 n

/-- Found by the tactic `unfold_references`. -/
theorem P3078816071356393517.correct : P3078816071356393517.Spec := by
  intro n
  simp only [A180358, Nat.add_sub_cancel, A180358.P3078816071356393517.a, A180358.P15322960870990214232.a, A024005, A024005.P8923362675459539356.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180358

/-! ## A180358.P10882066530447113419

`(n*A001014(n)+8)*n`
-/

namespace A180358.P10882066530447113419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A001014 n + 8) * (n : ℤ)

end

end A180358.P10882066530447113419

namespace A180358

/-- `(n*A001014(n)+8)*n` -/
def P10882066530447113419.Spec : Prop :=
  ∀ n, P10882066530447113419.a n = A180358 n

/-- Found by the tactic `unfold_references`. -/
theorem P10882066530447113419.correct : P10882066530447113419.Spec := by
  intro n
  simp only [A180358, Nat.add_sub_cancel, A180358.P10882066530447113419.a, A180358.P15322960870990214232.a, A001014, A001014.P10270364271630987481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A180358

/-!
# A180359: a(n) = n^9 + 9*n.

The programs for A180359, the canonical program `A180359.P8240663572446577110` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180359 has offset 0).

The definition of A180359 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^9+9*n` (program `A180359.P8240663572446577110`, by `A180359.P8240663572446577110.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180359.P8930715780032602725

`n*(n^8+9)`
-/

namespace A180359.P8930715780032602725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n ^ 8 + 9)

end

end A180359.P8930715780032602725

namespace A180359

/-- `n*(n^8+9)` -/
def P8930715780032602725.Spec : Prop :=
  ∀ n, (P8930715780032602725.a n : ℤ) = A180359 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8930715780032602725.correct : P8930715780032602725.Spec := by
  intro n
  simp only [A180359, Nat.add_sub_cancel, A180359.P8930715780032602725.a, A180359.P8240663572446577110.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A180359

/-! ## A180359.P8240663572446577110

`n^9+9*n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180359

/-- `n^9+9*n` -/
def P8240663572446577110.Spec : Prop :=
  ∀ n, (P8240663572446577110.a n : ℤ) = A180359 n

theorem P8240663572446577110.correct : P8240663572446577110.Spec := by
  intro n
  simp only [A180359]

end A180359

/-! ## A180359.P9636303941522819541

`lcm(2, n*(n²²²+9))`
-/

namespace A180359.P9636303941522819541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n * (((n ^ 2) ^ 2) ^ 2 + 9))

end

end A180359.P9636303941522819541

namespace A180359

/-- `lcm(2, n*(n²²²+9))` -/
def P9636303941522819541.Spec : Prop :=
  ∀ n, (P9636303941522819541.a n : ℤ) = A180359 n

end A180359

/-!
# A180360: Table t(n,k) is the number of ways to partition 1 into k fractions using the Farey fractions of order n, read row by row.

The programs for A180360, there is no canonical definition to state claims against.
-/

/-! ## A180360.P17780407875991398334

`A372433(A144510(n+1)+1)`
-/

namespace A180360.P17780407875991398334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372433 (A144510 (n + 1) + 1).toNat

end

end A180360.P17780407875991398334

/-! ## A180360.P2682139036783269315

`A401895(A113370(n))`
-/

namespace A180360.P2682139036783269315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401895 (A113370 n).toNat

end

end A180360.P2682139036783269315

/-! ## A180360.P6209438133018770620

`A186189(A143953(n+1))`
-/

namespace A180360.P6209438133018770620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186189 (A143953 (n + 1)).toNat

end

end A180360.P6209438133018770620

/-! ## A180360.P3323050939229460830

`A342739(A355996(n+1))`
-/

namespace A180360.P3323050939229460830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342739 (A355996 (n + 1)).toNat

end

end A180360.P3323050939229460830

/-!
# A180361: Sum of number of unitary divisors (A034444) from 1 to 10^n.

The programs for A180361, the canonical program `A180361.P8296616344209829482` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180361 has offset 0).

The definition of A180361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180361.P8296616344209829482

`A064608(10^n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A180361

/-- `A064608(10^n)` -/
def P8296616344209829482.Spec : Prop :=
  ∀ n, P8296616344209829482.a n = A180361 n

theorem P8296616344209829482.correct : P8296616344209829482.Spec := by
  intro n
  simp only [A180361]

end A180361

/-!
# A180363: a(n) = Lucas(prime(n)).

The programs for A180363, the canonical program `A180363.P17041838073704525923` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180363 has offset 1).

The definition of A180363 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(A000040(n+1))` (program `A180363.P17041838073704525923`, by `A180363.P17041838073704525923.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180363.P17041838073704525923

`A000032(A000040(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180363

/-- `A000032(A000040(n+1))` -/
def P17041838073704525923.Spec : Prop :=
  ∀ n, P17041838073704525923.a n = A180363 (n + 1)

theorem P17041838073704525923.correct : P17041838073704525923.Spec := by
  intro n
  simp only [A180363, Nat.add_sub_cancel]

end A180363

/-! ## A180363.P14706921607851754587

`A000032(p?[comp[n²]])`
-/

namespace A180363.P14706921607851754587
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A180363.P14706921607851754587

namespace A180363

/-- `A000032(p?[comp[n²]])` -/
def P14706921607851754587.Spec : Prop :=
  ∀ n, P14706921607851754587.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P17685409065095853240

`A160909(1+n)+1`
-/

namespace A180363.P17685409065095853240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160909 (1 + n) + 1

end

end A180363.P17685409065095853240

namespace A180363

/-- `A160909(1+n)+1` -/
def P17685409065095853240.Spec : Prop :=
  ∀ n, P17685409065095853240.a n = A180363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17685409065095853240.correct : P17685409065095853240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180363] [A180363.P17685409065095853240.a, A180363.P17041838073704525923.a] [A000032, A000032.P8352177345629330861.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A160909, A160909.P12070970668350231880.a]

end A180363

/-! ## A180363.P5913599439922140392

`record[A000032(p?[∑{p}[n, #]])]`
-/

namespace A180363.P5913599439922140392
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180363.P5913599439922140392

namespace A180363

/-- `record[A000032(p?[∑{p}[n, #]])]` -/
def P5913599439922140392.Spec : Prop :=
  ∀ n, P5913599439922140392.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P4003181128991545679

`record[A000032(p?[∏{p}[n, #]])]`
-/

namespace A180363.P4003181128991545679
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180363.P4003181128991545679

namespace A180363

/-- `record[A000032(p?[∏{p}[n, #]])]` -/
def P4003181128991545679.Spec : Prop :=
  ∀ n, P4003181128991545679.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P14056516081845560798

`record[∑{p}[n+2, A000032(#)]]`
-/

namespace A180363.P14056516081845560798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), A000032 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180363.P14056516081845560798

namespace A180363

/-- `record[∑{p}[n+2, A000032(#)]]` -/
def P14056516081845560798.Spec : Prop :=
  ∀ n, P14056516081845560798.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P630745199533144047

`record[A000032(∑{p}[2-n, #])]`
-/

namespace A180363.P630745199533144047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (∑ p ∈ Nat.primeFactors (f2 n).natAbs, p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180363.P630745199533144047

namespace A180363

/-- `record[A000032(∑{p}[2-n, #])]` -/
def P630745199533144047.Spec : Prop :=
  ∀ n, P630745199533144047.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P17419942160514079342

`A090244(A037168(n+1))`
-/

namespace A180363.P17419942160514079342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090244 (A037168 (n + 1)).toNat

end

end A180363.P17419942160514079342

namespace A180363

/-- `A090244(A037168(n+1))` -/
def P17419942160514079342.Spec : Prop :=
  ∀ n, P17419942160514079342.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P8718202193776038728

`A115339(A100484(n+1))`
-/

namespace A180363.P8718202193776038728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115339 (A100484 (n + 1)).toNat

end

end A180363.P8718202193776038728

namespace A180363

/-- `A115339(A100484(n+1))` -/
def P8718202193776038728.Spec : Prop :=
  ∀ n, P8718202193776038728.a n = A180363 (n + 1)

end A180363

/-! ## A180363.P9541660314152605515

`A082587(A140777(n+1))`
-/

namespace A180363.P9541660314152605515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082587 (A140777 (n + 1)).toNat

end

end A180363.P9541660314152605515

namespace A180363

/-- `A082587(A140777(n+1))` -/
def P9541660314152605515.Spec : Prop :=
  ∀ n, P9541660314152605515.a n = A180363 (n + 1)

end A180363

/-!
# A180364: a(n) = sum_{k=0..n} C(n,k)*C(n+k,k)*(2*k+1)^2, where C(m,k) denotes the binomial coefficient m!/(k!*(m-k)!).

The programs for A180364, the canonical program `A180364.P14119916382975507660` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180364 has offset 0).

The definition of A180364 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(n+#, #)*(2*#+1)²]` (program `A180364.P14119916382975507660`, by `A180364.P14119916382975507660.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180364.P14119916382975507660

`∑{#}[n, C(n, #)*C(n+#, #)*(2*#+1)²]`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180364

/-- `∑{#}[n, C(n, #)*C(n+#, #)*(2*#+1)²]` -/
def P14119916382975507660.Spec : Prop :=
  ∀ n, (P14119916382975507660.a n : ℤ) = A180364 n

theorem P14119916382975507660.correct : P14119916382975507660.Spec := by
  intro n
  simp only [A180364]

end A180364

/-! ## A180364.P12544978778859971724

`Δ[n²*A002002(n)]`
-/

namespace A180364.P12544978778859971724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A002002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P12544978778859971724

namespace A180364

/-- `Δ[n²*A002002(n)]` -/
def P12544978778859971724.Spec : Prop :=
  ∀ n, P12544978778859971724.a n = A180364 n

end A180364

/-! ## A180364.P11665304397383302304

`Δ[abs(n²*A182626(n))]`
-/

namespace A180364.P11665304397383302304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) * A182626 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P11665304397383302304

namespace A180364

/-- `Δ[abs(n²*A182626(n))]` -/
def P11665304397383302304.Spec : Prop :=
  ∀ n, P11665304397383302304.a n = A180364 n

end A180364

/-! ## A180364.P2446784826422871233

`Δ[A110170(n)/2*n²]`
-/

namespace A180364.P2446784826422871233
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110170 n : ℚ) / 2 * (n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P2446784826422871233

namespace A180364

/-- `Δ[A110170(n)/2*n²]` -/
def P2446784826422871233.Spec : Prop :=
  ∀ n, P2446784826422871233.a n = (A180364 n : ℚ)

end A180364

/-! ## A180364.P2424475385107060428

`Δ[A247630(2*n)/2*n²]`
-/

namespace A180364.P2424475385107060428
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247630 (2 * n) : ℚ) / 2 * (n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P2424475385107060428

namespace A180364

/-- `Δ[A247630(2*n)/2*n²]` -/
def P2424475385107060428.Spec : Prop :=
  ∀ n, P2424475385107060428.a n = (A180364 n : ℚ)

end A180364

/-! ## A180364.P4764386025568945958

`Δ[A002002(n)*A253909(n)]`
-/

namespace A180364.P4764386025568945958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002002 n * A253909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P4764386025568945958

namespace A180364

/-- `Δ[A002002(n)*A253909(n)]` -/
def P4764386025568945958.Spec : Prop :=
  ∀ n, P4764386025568945958.a n = A180364 n

end A180364

/-! ## A180364.P8818042379848242893

`Δ[abs(A182626(n))*A000290(n)]`
-/

namespace A180364.P8818042379848242893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A182626 n| * A000290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P8818042379848242893

namespace A180364

/-- `Δ[abs(A182626(n))*A000290(n)]` -/
def P8818042379848242893.Spec : Prop :=
  ∀ n, P8818042379848242893.a n = A180364 n

end A180364

/-! ## A180364.P3821976107599665031

`Δ[n²*A026003(A004273(n))]`
-/

namespace A180364.P3821976107599665031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A026003 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P3821976107599665031

namespace A180364

/-- `Δ[n²*A026003(A004273(n))]` -/
def P3821976107599665031.Spec : Prop :=
  ∀ n, P3821976107599665031.a n = A180364 n

end A180364

/-! ## A180364.P9740343197926786705

`Δ[(A176479(n)-A047781(n))*n²]`
-/

namespace A180364.P9740343197926786705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A176479 n - A047781 n) * (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P9740343197926786705

namespace A180364

/-- `Δ[(A176479(n)-A047781(n))*n²]` -/
def P9740343197926786705.Spec : Prop :=
  ∀ n, P9740343197926786705.a n = A180364 n

end A180364

/-! ## A180364.P7934383172005561489

`Δ[n²*A008288(2*n²)]`
-/

namespace A180364.P7934383172005561489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A008288 (2 * n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A180364.P7934383172005561489

namespace A180364

/-- `Δ[n²*A008288(2*n²)]` -/
def P7934383172005561489.Spec : Prop :=
  ∀ n, P7934383172005561489.a n = A180364 n

end A180364

/-!
# A180365: Partial sums up to 10^n of A007425.

The programs for A180365, the canonical program `A180365.P9491354516201512416` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180365 has offset 0).

The definition of A180365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180365.P9491354516201512416

`A061201(10^n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A180365

/-- `A061201(10^n)` -/
def P9491354516201512416.Spec : Prop :=
  ∀ n, P9491354516201512416.a n = A180365 n

theorem P9491354516201512416.correct : P9491354516201512416.Spec := by
  intro n
  simp only [A180365]

end A180365

/-!
# A180366: Numbers k such that 0 < A000203(k)-k-1 < k.

The programs for A180366, there is no canonical definition to state claims against.
-/

/-! ## A180366.P12400381465166001179

`lt[n+1, A393359(n+1)]+1`
-/

namespace A180366.P12400381465166001179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393359 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A180366.P12400381465166001179

/-! ## A180366.P1887063613354114874

`lt[1, xor(A033879(n+1), n)]+1`
-/

namespace A180366.P1887063613354114874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A033879 (n + 1)) (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A180366.P1887063613354114874

/-! ## A180366.P12523519989172270872

`lt[1, n/(A039653(n)-(n+1))]`
-/

namespace A180366.P12523519989172270872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A039653 n - (n + 1 : ℤ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A180366.P12523519989172270872

/-! ## A180366.P14102493188812745673

`lt[abs(n+1-A064947(n+1)), n]+1`
-/

namespace A180366.P14102493188812745673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) - A064947 (n + 1)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A180366.P14102493188812745673

/-! ## A180366.P14724418764661660809

`lt[(2*(n+1))%A000203(n+1), n]+1`
-/

namespace A180366.P14724418764661660809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * (n + 1) : ℤ) (A000203 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A180366.P14724418764661660809

/-! ## A180366.P176945915758114055

`record[A378665(A002808(n+1))]`
-/

namespace A180366.P176945915758114055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378665 (A002808 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A180366.P176945915758114055

/-! ## A180366.P17693054250714556792

`filter[A002808(n+1), A294935(#)]`
-/

namespace A180366.P17693054250714556792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294935 (f1 j).toNat = 1) n)

end

end A180366.P17693054250714556792

/-! ## A180366.P8638496427570798106

`filter[A263837(n+1), A066247(#)]`
-/

namespace A180366.P8638496427570798106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A180366.P8638496427570798106

/-! ## A180366.P12871081253492833900

`filter[A263837(n+2), A005171(#)]`
-/

namespace A180366.P12871081253492833900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263837 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A180366.P12871081253492833900

/-! ## A180366.P241176943615929436

`filter[A018252(n+2), A294935(#)]`
-/

namespace A180366.P241176943615929436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294935 (f1 j).toNat = 1) n)

end

end A180366.P241176943615929436

/-!
# A180367: a(n) = Lucas(prime(n+1)) - prime(Lucas(n)), for Lucas numbers beginning at 2.

The programs for A180367, the canonical program `A180367.P339973783888919613` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180367 has offset 0).

The definition of A180367 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(A000040(n+1))-A000040(A000032(n))` (program `A180367.P339973783888919613`, by `A180367.P339973783888919613.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180367.P15385341568531694124

`A180363(n+1)-A094894(n)`
-/

namespace A180367.P15385341568531694124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180363 (n + 1) - A094894 n

end

end A180367.P15385341568531694124

namespace A180367

/-- `A180363(n+1)-A094894(n)` -/
def P15385341568531694124.Spec : Prop :=
  ∀ n, P15385341568531694124.a n = A180367 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15385341568531694124.correct : P15385341568531694124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180367] [A180367.P15385341568531694124.a, A180367.P339973783888919613.a] [A000032, A000032.P8352177345629330861.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A094894, A094894.P10948820553726470902.a, A180363, A180363.P17041838073704525923.a]

end A180367

/-! ## A180367.P339973783888919613

`A000032(A000040(n+1))-A000040(A000032(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A180367

/-- `A000032(A000040(n+1))-A000040(A000032(n))` -/
def P339973783888919613.Spec : Prop :=
  ∀ n, P339973783888919613.a n = A180367 n

theorem P339973783888919613.correct : P339973783888919613.Spec := by
  intro n
  simp only [A180367]

end A180367

/-! ## A180367.P15970063231042681647

`A000032(A000040(n+1))-A094894(n)`
-/

namespace A180367.P15970063231042681647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A000040 (n + 1)).toNat - A094894 n

end

end A180367.P15970063231042681647

namespace A180367

/-- `A000032(A000040(n+1))-A094894(n)` -/
def P15970063231042681647.Spec : Prop :=
  ∀ n, P15970063231042681647.a n = A180367 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15970063231042681647.correct : P15970063231042681647.Spec := by
  sequence_tactic Tactics.offset_window_closers [A180367] [A180367.P15970063231042681647.a, A180367.P339973783888919613.a] []

end A180367

/-! ## A180367.P12691956149409142930

`A000032(record[A006530(n+2)])-A094894(n)`
-/

namespace A180367.P12691956149409142930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A094894 n

end

end A180367.P12691956149409142930

namespace A180367

/-- `A000032(record[A006530(n+2)])-A094894(n)` -/
def P12691956149409142930.Spec : Prop :=
  ∀ n, P12691956149409142930.a n = A180367 n

end A180367

/-! ## A180367.P3007992648428397208

`A000032(record[A014963(n+2)])-A094894(n)`
-/

namespace A180367.P3007992648428397208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A094894 n

end

end A180367.P3007992648428397208

namespace A180367

/-- `A000032(record[A014963(n+2)])-A094894(n)` -/
def P3007992648428397208.Spec : Prop :=
  ∀ n, P3007992648428397208.a n = A180367 n

end A180367

/-!
# A180368: Number of steps of the one-sided hydra process for a linear tree of length n.

The programs for A180368, there is no canonical definition to state claims against.
-/

/-! ## A180368.P6875053538406549389

`A372594(A014138(n))`
-/

namespace A180368.P6875053538406549389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372594 (A014138 n).toNat

end

end A180368.P6875053538406549389

/-!
# A180369: A177771(n+3)/6! .

The programs for A180369, the canonical program `A180369.P16186270396045805095` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180369 has offset 1).

The definition of A180369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A180369.P16186270396045805095

`A177771(n+4)/6!`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A180369

/-- `A177771(n+4)/6!` -/
def P16186270396045805095.Spec : Prop :=
  ∀ n, P16186270396045805095.a n = (A180369 (n + 1) : ℚ)

end A180369

/-! ## A180369.P18078922580548991281

`A001730(A090417(n+1)-1)`
-/

namespace A180369.P18078922580548991281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001730 (A090417 (n + 1) - 1).toNat

end

end A180369.P18078922580548991281

namespace A180369

/-- `A001730(A090417(n+1)-1)` -/
def P18078922580548991281.Spec : Prop :=
  ∀ n, P18078922580548991281.a n = A180369 (n + 1)

end A180369

/-!
# A180370: Number of triangular nXnXn arrays with each row k a permutation of 0..k-1 and no element having neighbors with sum mod 3 = 2.

The programs for A180370, there is no canonical definition to state claims against.
-/

/-! ## A180370.P16847475866984799131

`A257609(n)*A328673(A059838(n))`
-/

namespace A180370.P16847475866984799131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257609 n * A328673 (A059838 n).toNat

end

end A180370.P16847475866984799131

/-! ## A180370.P7157634297313150894

`A048991(A001187(n)*A085313(n+1))`
-/

namespace A180370.P7157634297313150894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048991 (A001187 n * A085313 (n + 1)).toNat

end

end A180370.P7157634297313150894

/-!
# A180374: 1/120 the number of n X 3 arrays of integers in 1..6 with no element or any of its neighbors having the same value.

The programs for A180374, the canonical program `A180374.P14052222826550105565` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180374 has offset 1).

The definition of A180374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A180374.P14052222826550105565

`ogf((1+15x+12x^2-46x^3)/(1-6x-18x^2+32x^3))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180374

/-- `ogf((1+15x+12x^2-46x^3)/(1-6x-18x^2+32x^3))` -/
def P14052222826550105565.Spec : Prop :=
  ∀ n, P14052222826550105565.a n = A180374 (n + 1)

theorem P14052222826550105565.correct : P14052222826550105565.Spec := by
  intro n
  simp only [A180374, Nat.add_sub_cancel]

end A180374

/-!
# A180378: T(n,k)=number of increasing sequences of n integers x(1),...,x(n) with values in 1..k*n such that x(j) divides x(k) iff j divides k.

The programs for A180378, there is no canonical definition to state claims against.
-/

/-! ## A180378.P6767194648320848214

`A082429(A013610(n+1))`
-/

namespace A180378.P6767194648320848214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082429 (A013610 (n + 1)).toNat

end

end A180378.P6767194648320848214

/-! ## A180378.P14833278541127606297

`A113609(A098473(n+1))`
-/

namespace A180378.P14833278541127606297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113609 (A098473 (n + 1)).toNat

end

end A180378.P14833278541127606297

/-! ## A180378.P4540268772548823762

`A196176(A193635(n+1))`
-/

namespace A180378.P4540268772548823762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196176 (A193635 (n + 1)).toNat

end

end A180378.P4540268772548823762

/-! ## A180378.P456119377855650619

`A225644(A182042(n+1))`
-/

namespace A180378.P456119377855650619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225644 (A182042 (n + 1)).toNat

end

end A180378.P456119377855650619

/-! ## A180378.P8995388177729498372

`A095161(A382045(n+1))`
-/

namespace A180378.P8995388177729498372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095161 (A382045 (n + 1)).toNat

end

end A180378.P8995388177729498372

/-!
# A180379: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..2*n such that x(j) divides x(k) iff j divides k.

The programs for A180379, there is no canonical definition to state claims against.
-/

/-! ## A180379.P18426382036953256768

`A180378(∑[n+2])`
-/

namespace A180379.P18426382036953256768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180378 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180379.P18426382036953256768

/-!
# A180380: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..3*n such that x(j) divides x(k) iff j divides k.

The programs for A180380, there is no canonical definition to state claims against.
-/

/-! ## A180380.P14139618919462418639

`A180378(∑[n+3]+1)`
-/

namespace A180380.P14139618919462418639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180378 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180380.P14139618919462418639

/-!
# A180381: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..4*n such that x(j) divides x(k) iff j divides k.

The programs for A180381, there is no canonical definition to state claims against.
-/

/-! ## A180381.P9972708749323095902

`A180378(∑[n+4]+3)`
-/

namespace A180381.P9972708749323095902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180378 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A180381.P9972708749323095902

/-!
# A180382: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..5*n such that x(j) divides x(k) iff j divides k.

The programs for A180382, there is no canonical definition to state claims against.
-/

/-! ## A180382.P7703325922881517813

`A180378(Δ[A264443(n)])`
-/

namespace A180382.P7703325922881517813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180378 (f1 (n + 1) - f1 n).toNat

end

end A180382.P7703325922881517813

/-!
# A180383: T(n,k)=number of increasing sequences of n integers x(1),...,x(n) with values in 1..k*n such that x(j) divides x(k) if j divides k.

The programs for A180383, there is no canonical definition to state claims against.
-/

/-! ## A180383.P2917619565224359587

`A213718(A059369(n+2))`
-/

namespace A180383.P2917619565224359587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213718 (A059369 (n + 2)).toNat

end

end A180383.P2917619565224359587

/-! ## A180383.P9327900580668754376

`A354522(A087644(n+3))`
-/

namespace A180383.P9327900580668754376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354522 (A087644 (n + 3)).toNat

end

end A180383.P9327900580668754376

/-! ## A180383.P12614639482799491641

`A172263(A297192(n+1)+1)`
-/

namespace A180383.P12614639482799491641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172263 (A297192 (n + 1) + 1).toNat

end

end A180383.P12614639482799491641

/-!
# A180384: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..2*n such that x(j) divides x(k) if j divides k.

The programs for A180384, there is no canonical definition to state claims against.
-/

/-! ## A180384.P7902936224430976737

`A180383(∑[n+2])`
-/

namespace A180384.P7902936224430976737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180383 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A180384.P7902936224430976737

/-!
# A180385: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..3*n such that x(j) divides x(k) if j divides k.

The programs for A180385, there is no canonical definition to state claims against.
-/

/-! ## A180385.P8119664953279919567

`A180383(∑[n+3]+1)`
-/

namespace A180385.P8119664953279919567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180383 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A180385.P8119664953279919567

/-!
# A180386: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..4*n such that x(j) divides x(k) if j divides k.

The programs for A180386, there is no canonical definition to state claims against.
-/

/-! ## A180386.P2911040907832954823

`A180383(∑[n+3]+n+4)`
-/

namespace A180386.P2911040907832954823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180383 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 4))

end

end A180386.P2911040907832954823

/-!
# A180387: Number of increasing sequences of n integers x(1),...,x(n) with values in 1..5*n such that x(j) divides x(k) if j divides k.

The programs for A180387, there is no canonical definition to state claims against.
-/

/-! ## A180387.P9062006437447864409

`A180383(Δ[A264443(n)])`
-/

namespace A180387.P9062006437447864409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180383 (f1 (n + 1) - f1 n).toNat

end

end A180387.P9062006437447864409

/-!
# A180388: Number of permutations of 1..n with number of rises (p(i+1)>p(i)) different from number of rises in the inverse permutation.

The programs for A180388, there is no canonical definition to state claims against.
-/

/-! ## A180388.P10795927515760412595

`n!-A180389(n)`
-/

namespace A180388.P10795927515760412595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A180389 n

end

end A180388.P10795927515760412595

/-! ## A180388.P4226925134126850471

`A000142(n)-A180389(n)`
-/

namespace A180388.P4226925134126850471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A180389 n

end

end A180388.P4226925134126850471

/-! ## A180388.P6616974860723837779

`A047920(∑[n])-A180389(n)`
-/

namespace A180388.P6616974860723837779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (∑ j ∈ Finset.range (n + 1), f1 j) - A180389 n

end

end A180388.P6616974860723837779

/-! ## A180388.P4143249081342403988

`A126064(∑[n])-A180389(n)`
-/

namespace A180388.P4143249081342403988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126064 (∑ j ∈ Finset.range (n + 1), f1 j) - A180389 n

end

end A180388.P4143249081342403988

/-! ## A180388.P7069108582359454951

`Δ[A003422(n)]-A180389(n)`
-/

namespace A180388.P7069108582359454951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A180389 n

end

end A180388.P7069108582359454951

/-!
# A180389: Number of permutations of 1..n with number of rises (p(i+1)>p(i)) the same as number of rises in the inverse permutation.

The programs for A180389, there is no canonical definition to state claims against.
-/

/-! ## A180389.P5380952903857830434

`n!-A180388(n)`
-/

namespace A180389.P5380952903857830434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A180388 n

end

end A180389.P5380952903857830434

/-! ## A180389.P1069003468336921801

`A000142(n)-A180388(n)`
-/

namespace A180389.P1069003468336921801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A180388 n

end

end A180389.P1069003468336921801

/-! ## A180389.P8915499424810836184

`A047920(∑[n])-A180388(n)`
-/

namespace A180389.P8915499424810836184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (∑ j ∈ Finset.range (n + 1), f1 j) - A180388 n

end

end A180389.P8915499424810836184

/-! ## A180389.P4513468993529451129

`A126064(∑[n])-A180388(n)`
-/

namespace A180389.P4513468993529451129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126064 (∑ j ∈ Finset.range (n + 1), f1 j) - A180388 n

end

end A180389.P4513468993529451129

/-! ## A180389.P6171806748377221557

`Δ[A003422(n)]-A180388(n)`
-/

namespace A180389.P6171806748377221557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A180388 n

end

end A180389.P6171806748377221557

/-!
# A180390: Number of permutations of 1..n with the permutation and its inverse having a different number of maxima.

The programs for A180390, there is no canonical definition to state claims against.
-/

/-! ## A180390.P9080369025426613854

`(n+1)!-A180391(n+1)`
-/

namespace A180390.P9080369025426613854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) - A180391 (n + 1)

end

end A180390.P9080369025426613854

/-! ## A180390.P14247825080393356301

`record[A084938(n)]-A180391(n+1)`
-/

namespace A180390.P14247825080393356301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180391 (n + 1)

end

end A180390.P14247825080393356301

/-! ## A180390.P9501005484977196703

`record[A132159(n)]-A180391(n+1)`
-/

namespace A180390.P9501005484977196703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132159 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180391 (n + 1)

end

end A180390.P9501005484977196703

/-! ## A180390.P8034608721034964561

`record[A233543(n)]-A180391(n+1)`
-/

namespace A180390.P8034608721034964561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180391 (n + 1)

end

end A180390.P8034608721034964561

/-!
# A180391: Number of permutations of 1..n with the permutation and its inverse having the same number of maxima.

The programs for A180391, there is no canonical definition to state claims against.
-/

/-! ## A180391.P6040697227854890398

`(n+1)!-A180390(n+1)`
-/

namespace A180391.P6040697227854890398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) - A180390 (n + 1)

end

end A180391.P6040697227854890398

/-! ## A180391.P7835289682216445093

`record[A084938(n)]-A180390(n+1)`
-/

namespace A180391.P7835289682216445093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180390 (n + 1)

end

end A180391.P7835289682216445093

/-! ## A180391.P7545636043144398850

`record[A132159(n)]-A180390(n+1)`
-/

namespace A180391.P7545636043144398850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132159 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180390 (n + 1)

end

end A180391.P7545636043144398850

/-! ## A180391.P17025262732382644532

`record[A233543(n)]-A180390(n+1)`
-/

namespace A180391.P17025262732382644532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A180390 (n + 1)

end

end A180391.P17025262732382644532

/-!
# A180392: Number of permutations of 1..n with both permutation and its inverse having exactly 2 maxima.

The programs for A180392, there is no canonical definition to state claims against.
-/

/-! ## A180392.P12764665291232466719

`(n-1)*A186709(∑[(1-n)²])`
-/

namespace A180392.P12764665291232466719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A186709 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A180392.P12764665291232466719

/-! ## A180392.P9330779188557179309

`A210716(record[abs(A099605(n+4)-5*n)])`
-/

namespace A180392.P9330779188557179309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A099605 (n + 4) - (5 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210716 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A180392.P9330779188557179309

/-!
# A180393: Number of permutations of 1..n with both permutation and its inverse having exactly 3 maxima.

The programs for A180393, there is no canonical definition to state claims against.
-/

/-! ## A180393.P15164338972386500291

`A023980(A000332(n)^3)`
-/

namespace A180393.P15164338972386500291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023980 (A000332 n ^ 3).toNat

end

end A180393.P15164338972386500291

/-! ## A180393.P4895835814187325191

`A025428(C(3*n, 10))`
-/

namespace A180393.P4895835814187325191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 (Nat.choose (3 * n) 10)

end

end A180393.P4895835814187325191

/-!
# A180394: Number of permutations of 1..n with both permutation and its inverse having exactly 4 maxima.

The programs for A180394, there is no canonical definition to state claims against.
-/

/-! ## A180394.P14672307743499340468

`A298187(A061639(n+1))`
-/

namespace A180394.P14672307743499340468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298187 (A061639 (n + 1)).toNat

end

end A180394.P14672307743499340468

/-! ## A180394.P5205693041834269766

`A061579(A011814(n)*A073107(n))`
-/

namespace A180394.P5205693041834269766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 (A011814 n * A073107 n).toNat

end

end A180394.P5205693041834269766

/-! ## A180394.P1639617342365556760

`A322978(n+1)*A360242(A332641(2*n))`
-/

namespace A180394.P1639617342365556760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322978 (n + 1) * A360242 (A332641 (2 * n)).toNat

end

end A180394.P1639617342365556760

/-! ## A180394.P490390830806468951

`A276837(2*n+3)*A360242(A332641(2*n))`
-/

namespace A180394.P490390830806468951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276837 (2 * n + 3) * A360242 (A332641 (2 * n)).toNat

end

end A180394.P490390830806468951

/-!
# A180397: T(n,m) = binomial(m!,n).

The programs for A180397, the canonical program `A180397.P8276688373711265627` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A180397 has offset 1).

The definition of A180397 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C((row(n)-col(n)+1)!, col(n)+1)` (program `A180397.P8276688373711265627`, by `A180397.P8276688373711265627.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A180397.P8276688373711265627

`C((row(n)-col(n)+1)!, col(n)+1)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A180397

/-- `C((row(n)-col(n)+1)!, col(n)+1)` -/
def P8276688373711265627.Spec : Prop :=
  ∀ n, (P8276688373711265627.a n : ℤ) = A180397 (n + 1)

theorem P8276688373711265627.correct : P8276688373711265627.Spec := by
  intro n
  simp only [A180397, Nat.add_sub_cancel]

end A180397

/-! ## A180397.P16163096444392367855

`C(A004736(n+1)!, A002260(n+1))`
-/

namespace A180397.P16163096444392367855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A002260 (n + 1)).toNat

end

end A180397.P16163096444392367855

namespace A180397

/-- `C(A004736(n+1)!, A002260(n+1))` -/
def P16163096444392367855.Spec : Prop :=
  ∀ n, (P16163096444392367855.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P17833413006802527444

`C(A004736(n+1)!, A002262(n)+1)`
-/

namespace A180397.P17833413006802527444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A002262 n + 1).toNat

end

end A180397.P17833413006802527444

namespace A180397

/-- `C(A004736(n+1)!, A002262(n)+1)` -/
def P17833413006802527444.Spec : Prop :=
  ∀ n, (P17833413006802527444.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P5697883521551234508

`C((A025581(n)+1)!, A002260(n+1))`
-/

namespace A180397.P5697883521551234508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A025581 n + 1).toNat) (A002260 (n + 1)).toNat

end

end A180397.P5697883521551234508

namespace A180397

/-- `C((A025581(n)+1)!, A002260(n+1))` -/
def P5697883521551234508.Spec : Prop :=
  ∀ n, (P5697883521551234508.a n : ℤ) = A180397 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5697883521551234508.correct : P5697883521551234508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A180397] [A180397.P5697883521551234508.a, A180397.P8276688373711265627.a] [A002260, A002260.P9170571874073898642.a, A025581, A025581.P16112744757063613497.a]

end A180397

/-! ## A180397.P11208652454421497621

`C(A004736(n+1)!, A285730(n+1))`
-/

namespace A180397.P11208652454421497621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A285730 (n + 1)).toNat

end

end A180397.P11208652454421497621

namespace A180397

/-- `C(A004736(n+1)!, A285730(n+1))` -/
def P11208652454421497621.Spec : Prop :=
  ∀ n, (P11208652454421497621.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P10335427105201225099

`C(A004736(n+1)!, sqrt(A133819(n+1)))`
-/

namespace A180397.P10335427105201225099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat

end

end A180397.P10335427105201225099

namespace A180397

/-- `C(A004736(n+1)!, sqrt(A133819(n+1)))` -/
def P10335427105201225099.Spec : Prop :=
  ∀ n, (P10335427105201225099.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P11900991019787576892

`C(A004736(n+1)!, log2(A059268(n))+1)`
-/

namespace A180397.P11900991019787576892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ) + 1)).toNat

end

end A180397.P11900991019787576892

namespace A180397

/-- `C(A004736(n+1)!, log2(A059268(n))+1)` -/
def P11900991019787576892.Spec : Prop :=
  ∀ n, (P11900991019787576892.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P11193614323731111942

`C((A025581(n)+1)!, log2(A059268(n))+1)`
-/

namespace A180397.P11193614323731111942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A025581 n + 1).toNat) (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ) + 1)).toNat

end

end A180397.P11193614323731111942

namespace A180397

/-- `C((A025581(n)+1)!, log2(A059268(n))+1)` -/
def P11193614323731111942.Spec : Prop :=
  ∀ n, (P11193614323731111942.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P9544541852426178591

`C(log2(A090988(n+1))!, A002260(n+1))`
-/

namespace A180397.P9544541852426178591
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A090988 (n + 1) : ℝ))).toNat) (A002260 (n + 1)).toNat

end

end A180397.P9544541852426178591

namespace A180397

/-- `C(log2(A090988(n+1))!, A002260(n+1))` -/
def P9544541852426178591.Spec : Prop :=
  ∀ n, (P9544541852426178591.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P13678530890970414957

`C(ceil(A099375(n)/2)!, A002260(n+1))`
-/

namespace A180397.P13678530890970414957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial ⌈(A099375 n : ℚ) / 2⌉.toNat) (A002260 (n + 1)).toNat

end

end A180397.P13678530890970414957

namespace A180397

/-- `C(ceil(A099375(n)/2)!, A002260(n+1))` -/
def P13678530890970414957.Spec : Prop :=
  ∀ n, (P13678530890970414957.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P12769215354300505680

`C(A057555(2*(n+1))!, A002260(n+1))`
-/

namespace A180397.P12769215354300505680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A057555 (2 * (n + 1))).toNat) (A002260 (n + 1)).toNat

end

end A180397.P12769215354300505680

namespace A180397

/-- `C(A057555(2*(n+1))!, A002260(n+1))` -/
def P12769215354300505680.Spec : Prop :=
  ∀ n, (P12769215354300505680.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P18316839319393041912

`C(A004736(n+1)!, A057555(2*n+1))`
-/

namespace A180397.P18316839319393041912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A057555 (2 * n + 1)).toNat

end

end A180397.P18316839319393041912

namespace A180397

/-- `C(A004736(n+1)!, A057555(2*n+1))` -/
def P18316839319393041912.Spec : Prop :=
  ∀ n, (P18316839319393041912.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P6533304303742984614

`C(A004736(n+1)!, 1-A057944(n)+n)`
-/

namespace A180397.P6533304303742984614
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (1 - A057944 n + (n : ℤ)).toNat

end

end A180397.P6533304303742984614

namespace A180397

/-- `C(A004736(n+1)!, 1-A057944(n)+n)` -/
def P6533304303742984614.Spec : Prop :=
  ∀ n, (P6533304303742984614.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P15085208376537100049

`C((A127739(n+1)-n)!, A002260(n+1))`
-/

namespace A180397.P15085208376537100049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A127739 (n + 1) - (n : ℤ)).toNat) (A002260 (n + 1)).toNat

end

end A180397.P15085208376537100049

namespace A180397

/-- `C((A127739(n+1)-n)!, A002260(n+1))` -/
def P15085208376537100049.Spec : Prop :=
  ∀ n, (P15085208376537100049.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P12406291320862535229

`C((A127739(n+1)-n)!, log2(A059268(n))+1)`
-/

namespace A180397.P12406291320862535229
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A127739 (n + 1) - (n : ℤ)).toNat) (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ) + 1)).toNat

end

end A180397.P12406291320862535229

namespace A180397

/-- `C((A127739(n+1)-n)!, log2(A059268(n))+1)` -/
def P12406291320862535229.Spec : Prop :=
  ∀ n, (P12406291320862535229.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P18233951284746236626

`C((A057554(2*(n+1))+1)!, A002260(n+1))`
-/

namespace A180397.P18233951284746236626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A057554 (2 * (n + 1)) + 1).toNat) (A002260 (n + 1)).toNat

end

end A180397.P18233951284746236626

namespace A180397

/-- `C((A057554(2*(n+1))+1)!, A002260(n+1))` -/
def P18233951284746236626.Spec : Prop :=
  ∀ n, (P18233951284746236626.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P4726642476472664191

`C(A166350(A038722(n+1)), A002260(n+1))`
-/

namespace A180397.P4726642476472664191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A166350 (A038722 (n + 1)).toNat).toNat (A002260 (n + 1)).toNat

end

end A180397.P4726642476472664191

namespace A180397

/-- `C(A166350(A038722(n+1)), A002260(n+1))` -/
def P4726642476472664191.Spec : Prop :=
  ∀ n, (P4726642476472664191.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P5255228049189536151

`C(A004736(n+1)!, A025581(A061579(n))+1)`
-/

namespace A180397.P5255228049189536151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A025581 (A061579 n).toNat + 1).toNat

end

end A180397.P5255228049189536151

namespace A180397

/-- `C(A004736(n+1)!, A025581(A061579(n))+1)` -/
def P5255228049189536151.Spec : Prop :=
  ∀ n, (P5255228049189536151.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P3977081644293970478

`C(A004736(n+1)!, A103406(n)/A007318(n))`
-/

namespace A180397.P3977081644293970478
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (SequenceMachineLib.roundAway ((A103406 n : ℚ) / (A007318 n : ℚ))).toNat

end

end A180397.P3977081644293970478

namespace A180397

/-- `C(A004736(n+1)!, A103406(n)/A007318(n))` -/
def P3977081644293970478.Spec : Prop :=
  ∀ n, (P3977081644293970478.a n : ℤ) = A180397 (n + 1)

end A180397

/-! ## A180397.P5621953919830921884

`C(A004736(n+1)!, A080508(n+1))`
-/

namespace A180397.P5621953919830921884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A004736 (n + 1)).toNat) (A080508 (n + 1)).toNat

end

end A180397.P5621953919830921884

namespace A180397

/-- `C(A004736(n+1)!, A080508(n+1))` -/
def P5621953919830921884.Spec : Prop :=
  ∀ n, (P5621953919830921884.a n : ℤ) = A180397 (n + 1)

end A180397

/-!
# A180399: Expansion of (1/3)*(1 - (1-9*x-9*x^2)^(1/3)).

The programs for A180399, there is no canonical definition to state claims against.
-/

/-! ## A180399.P6002148270914718560

`A008615(A092055(n)+2*n)`
-/

namespace A180399.P6002148270914718560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A092055 n + (2 * n : ℤ)).toNat

end

end A180399.P6002148270914718560

