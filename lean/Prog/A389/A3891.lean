import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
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
# A389101: Array read by ascending antidiagonals: A(n, k) = gcd(n^k, k).

The programs for A389101, the canonical program `A389101.P15375812548745210781` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389101 has offset 0).

The definition of A389101 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd((row(n)-col(n))^col(n), col(n))` (program `A389101.P15375812548745210781`, by `A389101.P15375812548745210781.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389101.P15375812548745210781

`gcd((row(n)-col(n))^col(n), col(n))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389101

/-- `gcd((row(n)-col(n))^col(n), col(n))` -/
def P15375812548745210781.Spec : Prop :=
  ∀ n, (P15375812548745210781.a n : ℤ) = A389101 n

theorem P15375812548745210781.correct : P15375812548745210781.Spec := by
  intro n
  simp only [A389101]

end A389101

/-! ## A389101.P7254626994309772020

`gcd(row(n)^col(n), col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389101.P7254626994309772020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n) (SequenceMachineLib.triCol n)

end

end A389101.P7254626994309772020

namespace A389101

/-- `gcd(row(n)^col(n), col(n))` -/
def P7254626994309772020.Spec : Prop :=
  ∀ n, (P7254626994309772020.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P13216552013242433342

`gcd(col(n), A003992(n))`
-/

namespace A389101.P13216552013242433342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.triCol n : ℤ) (A003992 n)

end

end A389101.P13216552013242433342

namespace A389101

/-- `gcd(col(n), A003992(n))` -/
def P13216552013242433342.Spec : Prop :=
  ∀ n, (P13216552013242433342.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P11756170466941963969

`gcd(col(n)%(n+8), A080955(n))`
-/

namespace A389101.P11756170466941963969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((SequenceMachineLib.triCol n % (n + 8) : ℕ) : ℤ) (A080955 n)

end

end A389101.P11756170466941963969

namespace A389101

/-- `gcd(col(n)%(n+8), A080955(n))` -/
def P11756170466941963969.Spec : Prop :=
  ∀ n, (P11756170466941963969.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P10317394369042120346

`gcd(A079901(n), A329221(n))`
-/

namespace A389101.P10317394369042120346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A079901 n) (A329221 n)

end

end A389101.P10317394369042120346

namespace A389101

/-- `gcd(A079901(n), A329221(n))` -/
def P10317394369042120346.Spec : Prop :=
  ∀ n, (P10317394369042120346.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P14506187310895892393

`gcd(A001222(A059268(n)), A384860(n))`
-/

namespace A389101.P14506187310895892393
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A059268 n).toNat) (A384860 n)

end

end A389101.P14506187310895892393

namespace A389101

/-- `gcd(A001222(A059268(n)), A384860(n))` -/
def P14506187310895892393.Spec : Prop :=
  ∀ n, (P14506187310895892393.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P16682480864731115141

`gcd(A095859(n+1), A144328(n+1))`
-/

namespace A389101.P16682480864731115141
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A095859 (n + 1)) (A144328 (n + 1))

end

end A389101.P16682480864731115141

namespace A389101

/-- `gcd(A095859(n+1), A144328(n+1))` -/
def P16682480864731115141.Spec : Prop :=
  ∀ n, (P16682480864731115141.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P13739116928335237551

`gcd(A294118(n), A373748(n))`
-/

namespace A389101.P13739116928335237551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A294118 n) (A373748 n)

end

end A389101.P13739116928335237551

namespace A389101

/-- `gcd(A294118(n), A373748(n))` -/
def P13739116928335237551.Spec : Prop :=
  ∀ n, (P13739116928335237551.a n : ℤ) = A389101 n

end A389101

/-! ## A389101.P12777365651126653824

`gcd(A292977(n), A373748(n))`
-/

namespace A389101.P12777365651126653824
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A292977 n) (A373748 n)

end

end A389101.P12777365651126653824

namespace A389101

/-- `gcd(A292977(n), A373748(n))` -/
def P12777365651126653824.Spec : Prop :=
  ∀ n, (P12777365651126653824.a n : ℤ) = A389101 n

end A389101

/-!
# A389102: a(n) = Sum_{k=0..n} gcd(n^k, k). Antidiagonal sums of A389101.

The programs for A389102, the canonical program `A389102.P15758802615441587670` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389102 has offset 0).

The definition of A389102 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd(n^#, #)]` (program `A389102.P15758802615441587670`, by `A389102.P15758802615441587670.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389102.P15758802615441587670

`∑{#}[n, gcd(n^#, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389102

/-- `∑{#}[n, gcd(n^#, #)]` -/
def P15758802615441587670.Spec : Prop :=
  ∀ n, (P15758802615441587670.a n : ℤ) = A389102 n

theorem P15758802615441587670.correct : P15758802615441587670.Spec := by
  intro n
  simp only [A389102]

end A389102

/-!
# A389104: E.g.f. A(x) satisfies A(x) = exp( x * (1-x) * A(x) ).

The programs for A389104, there is no canonical definition to state claims against.
-/

/-! ## A389104.P8257262237475769697

`3-A162487(A091285(n+1))`
-/

namespace A389104.P8257262237475769697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A162487 (A091285 (n + 1)).toNat

end

end A389104.P8257262237475769697

/-! ## A389104.P13639239022692553269

`A053669(A276453(n))-A007889(n)`
-/

namespace A389104.P13639239022692553269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A276453 n).toNat - A007889 n

end

end A389104.P13639239022692553269

/-!
# A389108: Number of 4 X 4 matrices in Hermite normal form with determinant n.

The programs for A389108, there is no canonical definition to state claims against.
-/

/-! ## A389108.P16964897567471081718

`A032742(A318512(n+2)*A383791(n+1))`
-/

namespace A389108.P16964897567471081718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A318512 (n + 2) * A383791 (n + 1)).toNat

end

end A389108.P16964897567471081718

/-!
# A389110: Least m such that the two-sided exact 95% Clopper-Pearson binomial confidence interval has worst-case width <= 1/n.

The programs for A389110, there is no canonical definition to state claims against.
-/

/-! ## A389110.P7989255825891569615

`A191932(A016813(3*n))+A016813(n)`
-/

namespace A389110.P7989255825891569615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191932 (A016813 (3 * n)).toNat + A016813 n

end

end A389110.P7989255825891569615

/-!
# A389111: Write 0,1,2,3,4,... in a triangular spiral, a(n) is such that n lies geometrically half way between 0 and a(n).

The programs for A389111, the canonical program `A389111.P6301462249821510295` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389111 has offset 1).

The definition of A389111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389111.P6301462249821510295

`2*(n+1)+9*round(sqrt(2*(n+2))/3)²`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389111

/-- `2*(n+1)+9*round(sqrt(2*(n+2))/3)²` -/
def P6301462249821510295.Spec : Prop :=
  ∀ n, P6301462249821510295.a n = A389111 (n + 1)

theorem P6301462249821510295.correct : P6301462249821510295.Spec := by
  intro n
  simp only [A389111, Nat.add_sub_cancel]

end A389111

/-! ## A389111.P13894625143503584001

`eq[4, row(n)-a(n-1)]+1` with `a(0)=2`
-/

namespace A389111.P13894625143503584001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  (SequenceMachineLib.triRow n : ℤ) - f2 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A389111.P13894625143503584001

namespace A389111

/-- `eq[4, row(n)-a(n-1)]+1` -/
def P13894625143503584001.Spec : Prop :=
  ∀ n, (P13894625143503584001.a n : ℤ) = A389111 (n + 1)

end A389111

/-! ## A389111.P11750647406284757822

`eq[A040007(n), A307707(n+1)]`
-/

namespace A389111.P11750647406284757822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389111.P11750647406284757822

namespace A389111

/-- `eq[A040007(n), A307707(n+1)]` -/
def P11750647406284757822.Spec : Prop :=
  ∀ n, (P11750647406284757822.a n : ℤ) = A389111 (n + 1)

end A389111

/-!
# A389112: Expansion of g^2/(1 - x^2*g), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A389112, there is no canonical definition to state claims against.
-/

/-! ## A389112.P8076989199994261088

`A390280(n+2)-A002293(n+2)`
-/

namespace A389112.P8076989199994261088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390280 (n + 2) - A002293 (n + 2)

end

end A389112.P8076989199994261088

/-!
# A389113: Primes that are the sum of all primes in an interval [k,2*k] for some k>=1.

The programs for A389113, there is no canonical definition to state claims against.
-/

/-! ## A389113.P3022161617527786617

`record[A006530(A073837(n+1)*A106466(n))]`
-/

namespace A389113.P3022161617527786617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A073837 (n + 1) * A106466 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389113.P3022161617527786617

/-! ## A389113.P3821829750747557174

`record[A006530(A073837(n+1)*A286378(n))]`
-/

namespace A389113.P3821829750747557174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A073837 (n + 1) * A286378 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389113.P3821829750747557174

/-!
# A389115: Expansion of g^3/(1 + x*g)^2, where g = 1+x*g^2 is the g.f. of A000108.

The programs for A389115, the canonical program `A389115.P15410204334108733771` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389115 has offset 0).

The definition of A389115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389115.P15410204334108733771

`1/(n+3)*∑{#}[n, (-1)^#*(#+1)*(#+3)*C(2*n-#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389115

/-- `1/(n+3)*∑{#}[n, (-1)^#*(#+1)*(#+3)*C(2*n-#+2, n-#)]` -/
def P15410204334108733771.Spec : Prop :=
  ∀ n, P15410204334108733771.a n = (A389115 n : ℚ)

end A389115

/-! ## A389115.P704883175267277935

`A114495(n+1)+A065601(n+1)`
-/

namespace A389115.P704883175267277935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114495 (n + 1) + A065601 (n + 1)

end

end A389115.P704883175267277935

namespace A389115

/-- `A114495(n+1)+A065601(n+1)` -/
def P704883175267277935.Spec : Prop :=
  ∀ n, P704883175267277935.a n = A389115 n

end A389115

/-! ## A389115.P8667954685780618499

`A104629(n)-A114495(n+1)`
-/

namespace A389115.P8667954685780618499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104629 n - A114495 (n + 1)

end

end A389115.P8667954685780618499

namespace A389115

/-- `A104629(n)-A114495(n+1)` -/
def P8667954685780618499.Spec : Prop :=
  ∀ n, P8667954685780618499.a n = A389115 n

end A389115

/-! ## A389115.P7484288920994338518

`(A104629(n)+A065601(n+1))/2`
-/

namespace A389115.P7484288920994338518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104629 n + A065601 (n + 1) : ℚ) / 2

end

end A389115.P7484288920994338518

namespace A389115

/-- `(A104629(n)+A065601(n+1))/2` -/
def P7484288920994338518.Spec : Prop :=
  ∀ n, P7484288920994338518.a n = (A389115 n : ℚ)

end A389115

/-! ## A389115.P6782132830069790081

`A116914(n+2)-A119012(n+1)`
-/

namespace A389115.P6782132830069790081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116914 (n + 2) - A119012 (n + 1)

end

end A389115.P6782132830069790081

namespace A389115

/-- `A116914(n+2)-A119012(n+1)` -/
def P6782132830069790081.Spec : Prop :=
  ∀ n, P6782132830069790081.a n = A389115 n

end A389115

/-! ## A389115.P350813613652463052

`A014300(n+2)+A114590(n)-A114590(n+1)`
-/

namespace A389115.P350813613652463052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014300 (n + 2) + (A114590 n - A114590 (n + 1))

end

end A389115.P350813613652463052

namespace A389115

/-- `A014300(n+2)+A114590(n)-A114590(n+1)` -/
def P350813613652463052.Spec : Prop :=
  ∀ n, P350813613652463052.a n = A389115 n

end A389115

/-!
# A389119: Numbers that only use the digits 0 and 1 in both base 3 and 10.

The programs for A389119, there is no canonical definition to state claims against.
-/

/-! ## A389119.P17428055613008179878

`filter[A007088(n), A039966(#)]`
-/

namespace A389119.P17428055613008179878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039966 (f1 j).toNat = 1) n)

end

end A389119.P17428055613008179878

/-! ## A389119.P9604827436837033057

`∩[A005836(n+1), A007088(n)]`
-/

namespace A389119.P9604827436837033057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389119.P9604827436837033057

/-!
# A389120: a(n) = 2*a(n-1) + 2*a(n-2) + 2*a(n-3) - a(n-4) with a(0)=0, a(1)=1, a(2)=2, a(3)=7.

The programs for A389120, the canonical program `A389120.P1395821468702004072` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389120 has offset 0).

The definition of A389120 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)` (program `A389120.P1395821468702004072`, by `A389120.P1395821468702004072.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389120.P5370890330506366222

`ogf((x+x^3)/(1-2x-2x^2-2x^3+x^4))`
-/

namespace A389120.P5370890330506366222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -2, -2, -2, 1] n

end

end A389120.P5370890330506366222

namespace A389120

/-- `ogf((x+x^3)/(1-2x-2x^2-2x^3+x^4))` -/
def P5370890330506366222.Spec : Prop :=
  ∀ n, P5370890330506366222.a n = A389120 n

/-- Found by the tactic `generating_function`. -/
theorem P5370890330506366222.correct : P5370890330506366222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389120, Nat.add_sub_cancel, A389120.P5370890330506366222.a, A389120.P1395821468702004072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A389120

/-! ## A389120.P1395821468702004072

`2*a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389120

/-- `2*a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)` -/
def P1395821468702004072.Spec : Prop :=
  ∀ n, P1395821468702004072.a n = A389120 n

theorem P1395821468702004072.correct : P1395821468702004072.Spec := by
  intro n
  simp only [A389120]

end A389120

/-! ## A389120.P16429178800319295645

`A192237(2+n)+A192237(n)`
-/

namespace A389120.P16429178800319295645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192237 (2 + n) + A192237 n

end

end A389120.P16429178800319295645

namespace A389120

/-- `A192237(2+n)+A192237(n)` -/
def P16429178800319295645.Spec : Prop :=
  ∀ n, P16429178800319295645.a n = A389120 n

end A389120

/-! ## A389120.P7424600247604457959

`A045821(n)+Δ[A317974(n)+A192234(n)]`
-/

namespace A389120.P7424600247604457959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317974 n + A192234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045821 n + (f1 (n + 1) - f1 n)

end

end A389120.P7424600247604457959

namespace A389120

/-- `A045821(n)+Δ[A317974(n)+A192234(n)]` -/
def P7424600247604457959.Spec : Prop :=
  ∀ n, P7424600247604457959.a n = A389120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7424600247604457959.correct : P7424600247604457959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389120] [A389120.P7424600247604457959.f1, A389120.P7424600247604457959.a, A389120.P1395821468702004072.a] [A045821, A045821.P16474708015242231336.a, A192234, A192234.P10508118589342059501.a, A317974, A317974.P11548014945757365643.a]

end A389120

/-! ## A389120.P16374863846633653945

`A045821(n+1)+A045821(n)-A192234(n)`
-/

namespace A389120.P16374863846633653945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045821 (n + 1) + (A045821 n - A192234 n)

end

end A389120.P16374863846633653945

namespace A389120

/-- `A045821(n+1)+A045821(n)-A192234(n)` -/
def P16374863846633653945.Spec : Prop :=
  ∀ n, P16374863846633653945.a n = A389120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16374863846633653945.correct : P16374863846633653945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389120] [A389120.P16374863846633653945.a, A389120.P1395821468702004072.a] [A045821, A045821.P16474708015242231336.a, A192234, A192234.P10508118589342059501.a]

end A389120

/-! ## A389120.P17810009348072717857

`A317974(n+1)+A317974(n+1)-A192234(n)`
-/

namespace A389120.P17810009348072717857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317974 (n + 1) + (A317974 (n + 1) - A192234 n)

end

end A389120.P17810009348072717857

namespace A389120

/-- `A317974(n+1)+A317974(n+1)-A192234(n)` -/
def P17810009348072717857.Spec : Prop :=
  ∀ n, P17810009348072717857.a n = A389120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17810009348072717857.correct : P17810009348072717857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389120] [A389120.P17810009348072717857.a, A389120.P1395821468702004072.a] [A192234, A192234.P10508118589342059501.a, A317974, A317974.P11548014945757365643.a]

end A389120

/-! ## A389120.P2991888780929993276

`A387018(n+1)-A138574(n+1)`
-/

namespace A389120.P2991888780929993276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387018 (n + 1) - A138574 (n + 1)

end

end A389120.P2991888780929993276

namespace A389120

/-- `A387018(n+1)-A138574(n+1)` -/
def P2991888780929993276.Spec : Prop :=
  ∀ n, P2991888780929993276.a n = A389120 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2991888780929993276.correct : P2991888780929993276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389120] [A389120.P2991888780929993276.a, A389120.P1395821468702004072.a] [A138574, A138574.P6076670531325123912.a, A387018, A387018.P5495358802361442177.a]

end A389120

/-!
# A389121: Lower (2/3)-midsequence of A000032 (Lucas numbers) and A000045 (Fibonacci numbers); see Comments.

The programs for A389121, the canonical program `A389121.P1288163863579185815` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389121 has offset 0).

The definition of A389121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389121.P2402109790474420303

`ogf((1+x^3+x^6+x^7-x^8)/(1-x-x^2-x^8+x^9+x^10))`
-/

namespace A389121.P2402109790474420303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 1, 0, 0, 1, 1, -1] [1, -1, -1, 0, 0, 0, 0, 0, -1, 1, 1] n

end

end A389121.P2402109790474420303

namespace A389121

/-- `ogf((1+x^3+x^6+x^7-x^8)/(1-x-x^2-x^8+x^9+x^10))` -/
def P2402109790474420303.Spec : Prop :=
  ∀ n, P2402109790474420303.a n = A389121 n

/-- Found by the tactic `generating_function`. -/
theorem P2402109790474420303.correct : P2402109790474420303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389121, Nat.add_sub_cancel, A389121.P2402109790474420303.a, A389121.P1288163863579185815.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A389121

/-! ## A389121.P1288163863579185815

`a(n-1)+a(n-2)+a(n-8)-a(n-9)-a(n-10)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=6, a(5)=10, a(6)=17, a(7)=28, a(8)=45, a(9)=73`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389121

/-- `a(n-1)+a(n-2)+a(n-8)-a(n-9)-a(n-10)` -/
def P1288163863579185815.Spec : Prop :=
  ∀ n, P1288163863579185815.a n = A389121 n

theorem P1288163863579185815.correct : P1288163863579185815.Spec := by
  intro n
  simp only [A389121]

end A389121

/-! ## A389121.P11821232163005289613

`floor(2/3*(A000032(n)+A000045(n)))`
-/

namespace A389121.P11821232163005289613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) / 3 * (A000032 n + A000045 n : ℚ)⌋

end

end A389121.P11821232163005289613

namespace A389121

/-- `floor(2/3*(A000032(n)+A000045(n)))` -/
def P11821232163005289613.Spec : Prop :=
  ∀ n, P11821232163005289613.a n = A389121 n

end A389121

/-! ## A389121.P5641623038016278777

`floor((1/3+1)*A000045(n+1))`
-/

namespace A389121.P5641623038016278777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 : ℚ) / 3 + 1) * (A000045 (n + 1) : ℚ)⌋

end

end A389121.P5641623038016278777

namespace A389121

/-- `floor((1/3+1)*A000045(n+1))` -/
def P5641623038016278777.Spec : Prop :=
  ∀ n, P5641623038016278777.a n = A389121 n

end A389121

/-! ## A389121.P17851200802003232733

`A004696(n+1)+A000045(n+1)`
-/

namespace A389121.P17851200802003232733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004696 (n + 1) + A000045 (n + 1)

end

end A389121.P17851200802003232733

namespace A389121

/-- `A004696(n+1)+A000045(n+1)` -/
def P17851200802003232733.Spec : Prop :=
  ∀ n, P17851200802003232733.a n = A389121 n

end A389121

/-! ## A389121.P10281074553294169451

`A293547(n+1)+A293545(n+1)`
-/

namespace A389121.P10281074553294169451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293547 (n + 1) + A293545 (n + 1)

end

end A389121.P10281074553294169451

namespace A389121

/-- `A293547(n+1)+A293545(n+1)` -/
def P10281074553294169451.Spec : Prop :=
  ∀ n, P10281074553294169451.a n = A389121 n

end A389121

/-! ## A389121.P10140550013630367156

`A212804(n+2)+A004696(n+1)`
-/

namespace A389121.P10140550013630367156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + A004696 (n + 1)

end

end A389121.P10140550013630367156

namespace A389121

/-- `A212804(n+2)+A004696(n+1)` -/
def P10140550013630367156.Spec : Prop :=
  ∀ n, P10140550013630367156.a n = A389121 n

end A389121

/-! ## A389121.P439714794415863792

`A000032(n)+A000045(n)-A293546(n+1)`
-/

namespace A389121.P439714794415863792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A000045 n - A293546 (n + 1))

end

end A389121.P439714794415863792

namespace A389121

/-- `A000032(n)+A000045(n)-A293546(n+1)` -/
def P439714794415863792.Spec : Prop :=
  ∀ n, P439714794415863792.a n = A389121 n

end A389121

/-! ## A389121.P10309978966332177152

`A000045(n+1)+A179001(n+1)-A179001(n)`
-/

namespace A389121.P10309978966332177152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A179001 (n + 1) - A179001 n)

end

end A389121.P10309978966332177152

namespace A389121

/-- `A000045(n+1)+A179001(n+1)-A179001(n)` -/
def P10309978966332177152.Spec : Prop :=
  ∀ n, P10309978966332177152.a n = A389121 n

end A389121

/-! ## A389121.P237557424521707338

`A293545(n+1)+A389122(n)-A293546(n+1)`
-/

namespace A389121.P237557424521707338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293545 (n + 1) + (A389122 n - A293546 (n + 1))

end

end A389121.P237557424521707338

namespace A389121

/-- `A293545(n+1)+A389122(n)-A293546(n+1)` -/
def P237557424521707338.Spec : Prop :=
  ∀ n, P237557424521707338.a n = A389121 n

end A389121

/-! ## A389121.P9847973255141604162

`A000045(n+1)+A000045(n+1)-A293546(n+1)`
-/

namespace A389121.P9847973255141604162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A000045 (n + 1) - A293546 (n + 1))

end

end A389121.P9847973255141604162

namespace A389121

/-- `A000045(n+1)+A000045(n+1)-A293546(n+1)` -/
def P9847973255141604162.Spec : Prop :=
  ∀ n, P9847973255141604162.a n = A389121 n

end A389121

/-! ## A389121.P17755304142069128837

`A163733(n+3)-A293546(n+1)`
-/

namespace A389121.P17755304142069128837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (n + 3) - A293546 (n + 1)

end

end A389121.P17755304142069128837

namespace A389121

/-- `A163733(n+3)-A293546(n+1)` -/
def P17755304142069128837.Spec : Prop :=
  ∀ n, P17755304142069128837.a n = A389121 n

end A389121

/-! ## A389121.P14526777575004000822

`floor(∑[a(n-1)+a(n-2)]/3)` with `a(0)=4, a(1)=0`
-/

namespace A389121.P14526777575004000822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A389121.P14526777575004000822

namespace A389121

/-- `floor(∑[a(n-1)+a(n-2)]/3)` -/
def P14526777575004000822.Spec : Prop :=
  ∀ n, P14526777575004000822.a n = A389121 n

end A389121

/-!
# A389122: Upper (2/3)-midsequence of A000032 (Lucas numbers) and A000045 (Fibonacci numbers); see Comments.

The programs for A389122, the canonical program `A389122.P14383533839839385431` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389122 has offset 0).

The definition of A389122 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389122.P14807683356008696486

`ogf((2-x^2-x^3-x^7-2x^8)/(1-x-x^2-x^8+x^9+x^10))`
-/

namespace A389122.P14807683356008696486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1, -1, 0, 0, 0, -1, -2] [1, -1, -1, 0, 0, 0, 0, 0, -1, 1, 1] n

end

end A389122.P14807683356008696486

namespace A389122

/-- `ogf((2-x^2-x^3-x^7-2x^8)/(1-x-x^2-x^8+x^9+x^10))` -/
def P14807683356008696486.Spec : Prop :=
  ∀ n, P14807683356008696486.a n = A389122 n

/-- Found by the tactic `generating_function`. -/
theorem P14807683356008696486.correct : P14807683356008696486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389122, Nat.add_sub_cancel, A389122.P14807683356008696486.a, A389122.P14383533839839385431.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A389122

/-! ## A389122.P14383533839839385431

`a(n-1)+a(n-2)+a(n-8)-a(n-9)-a(n-10)` with `a(0)=2, a(1)=2, a(2)=3, a(3)=4, a(4)=7, a(5)=11, a(6)=18, a(7)=28, a(8)=46, a(9)=74`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389122

/-- `a(n-1)+a(n-2)+a(n-8)-a(n-9)-a(n-10)` -/
def P14383533839839385431.Spec : Prop :=
  ∀ n, P14383533839839385431.a n = A389122 n

theorem P14383533839839385431.correct : P14383533839839385431.Spec := by
  intro n
  simp only [A389122]

end A389122

/-! ## A389122.P10210060161499727724

`ceil(2/3*(A000032(n)+A000045(n)))`
-/

namespace A389122.P10210060161499727724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) / 3 * (A000032 n + A000045 n : ℚ)⌉

end

end A389122.P10210060161499727724

namespace A389122

/-- `ceil(2/3*(A000032(n)+A000045(n)))` -/
def P10210060161499727724.Spec : Prop :=
  ∀ n, P10210060161499727724.a n = A389122 n

end A389122

/-! ## A389122.P8969374775475893542

`ceil(4*A000045(n+1)/3)`
-/

namespace A389122.P8969374775475893542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 * ((A000045 (n + 1) : ℚ) / 3)⌉

end

end A389122.P8969374775475893542

namespace A389122

/-- `ceil(4*A000045(n+1)/3)` -/
def P8969374775475893542.Spec : Prop :=
  ∀ n, P8969374775475893542.a n = A389122 n

end A389122

/-! ## A389122.P5710433168092527780

`ceil(8*A212804(n+2)/6)`
-/

namespace A389122.P5710433168092527780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈8 * ((A212804 (n + 2) : ℚ) / 6)⌉

end

end A389122.P5710433168092527780

namespace A389122

/-- `ceil(8*A212804(n+2)/6)` -/
def P5710433168092527780.Spec : Prop :=
  ∀ n, P5710433168092527780.a n = A389122 n

end A389122

/-! ## A389122.P855097170666545752

`floor(A000071(n+1)*4/3)+2`
-/

namespace A389122.P855097170666545752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000071 (n + 1) : ℚ) * ((4 : ℚ) / 3)⌋ + 2

end

end A389122.P855097170666545752

namespace A389122

/-- `floor(A000071(n+1)*4/3)+2` -/
def P855097170666545752.Spec : Prop :=
  ∀ n, P855097170666545752.a n = A389122 n

end A389122

/-! ## A389122.P2805126192079060733

`A293543(n+1)+A000045(n+1)`
-/

namespace A389122.P2805126192079060733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293543 (n + 1) + A000045 (n + 1)

end

end A389122.P2805126192079060733

namespace A389122

/-- `A293543(n+1)+A000045(n+1)` -/
def P2805126192079060733.Spec : Prop :=
  ∀ n, P2805126192079060733.a n = A389122 n

end A389122

/-! ## A389122.P7204955682143058124

`A293547(n+1)+A293546(n+1)`
-/

namespace A389122.P7204955682143058124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293547 (n + 1) + A293546 (n + 1)

end

end A389122.P7204955682143058124

namespace A389122

/-- `A293547(n+1)+A293546(n+1)` -/
def P7204955682143058124.Spec : Prop :=
  ∀ n, P7204955682143058124.a n = A389122 n

end A389122

/-! ## A389122.P16344928406285691912

`A293543(n+1)+A212804(n+2)`
-/

namespace A389122.P16344928406285691912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293543 (n + 1) + A212804 (n + 2)

end

end A389122.P16344928406285691912

namespace A389122

/-- `A293543(n+1)+A212804(n+2)` -/
def P16344928406285691912.Spec : Prop :=
  ∀ n, P16344928406285691912.a n = A389122 n

end A389122

/-! ## A389122.P14242422617777306393

`A000032(n)+A000045(n)-A293545(n+1)`
-/

namespace A389122.P14242422617777306393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A000045 n - A293545 (n + 1))

end

end A389122.P14242422617777306393

namespace A389122

/-- `A000032(n)+A000045(n)-A293545(n+1)` -/
def P14242422617777306393.Spec : Prop :=
  ∀ n, P14242422617777306393.a n = A389122 n

end A389122

/-! ## A389122.P15518217723715080258

`A293546(n+1)+A389121(n)-A293545(n+1)`
-/

namespace A389122.P15518217723715080258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293546 (n + 1) + (A389121 n - A293545 (n + 1))

end

end A389122.P15518217723715080258

namespace A389122

/-- `A293546(n+1)+A389121(n)-A293545(n+1)` -/
def P15518217723715080258.Spec : Prop :=
  ∀ n, P15518217723715080258.a n = A389122 n

end A389122

/-! ## A389122.P10815071768543142385

`A000045(n+1)+A000045(n+1)-A293545(n+1)`
-/

namespace A389122.P10815071768543142385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A000045 (n + 1) - A293545 (n + 1))

end

end A389122.P10815071768543142385

namespace A389122

/-- `A000045(n+1)+A000045(n+1)-A293545(n+1)` -/
def P10815071768543142385.Spec : Prop :=
  ∀ n, P10815071768543142385.a n = A389122 n

end A389122

/-! ## A389122.P7278086467652614124

`A163733(n+3)-A293545(n+1)`
-/

namespace A389122.P7278086467652614124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (n + 3) - A293545 (n + 1)

end

end A389122.P7278086467652614124

namespace A389122

/-- `A163733(n+3)-A293545(n+1)` -/
def P7278086467652614124.Spec : Prop :=
  ∀ n, P7278086467652614124.a n = A389122 n

end A389122

/-!
# A389123: Lower (1/3,1/2)-midsequence of ((2^n)) and ((3^n)); see Comments.

The programs for A389123, the canonical program `A389123.P2459231206358201143` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389123 has offset 0).

The definition of A389123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389123.P16378867438287567250

`ogf((2x-5x^2+x^3)/(1-5x+5x^2+5x^3-6x^4))`
-/

namespace A389123.P16378867438287567250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -5, 1] [1, -5, 5, 5, -6] n

end

end A389123.P16378867438287567250

namespace A389123

/-- `ogf((2x-5x^2+x^3)/(1-5x+5x^2+5x^3-6x^4))` -/
def P16378867438287567250.Spec : Prop :=
  ∀ n, P16378867438287567250.a n = A389123 n

end A389123

/-! ## A389123.P2459231206358201143

`floor(1/3*2^n+1/2*3^n)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389123

/-- `floor(1/3*2^n+1/2*3^n)` -/
def P2459231206358201143.Spec : Prop :=
  ∀ n, P2459231206358201143.a n = A389123 n

theorem P2459231206358201143.correct : P2459231206358201143.Spec := by
  intro n
  simp only [A389123]

end A389123

/-! ## A389123.P794902716576646628

`5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=16`
-/

namespace A389123.P794902716576646628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 16] fun n a =>
  5 * a (n - 1) - 5 * a (n - 2) - 5 * a (n - 3) + 6 * a (n - 4)

end

end A389123.P794902716576646628

namespace A389123

/-- `5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` -/
def P794902716576646628.Spec : Prop :=
  ∀ n, P794902716576646628.a n = A389123 n

end A389123

/-! ## A389123.P1370815115064252935

`A389124(n)-1`
-/

namespace A389123.P1370815115064252935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389124 n - 1

end

end A389123.P1370815115064252935

namespace A389123

/-- `A389124(n)-1` -/
def P1370815115064252935.Spec : Prop :=
  ∀ n, P1370815115064252935.a n = A389123 n

end A389123

/-! ## A389123.P17865388814577763554

`A003462(n)+A001045(n)`
-/

namespace A389123.P17865388814577763554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + A001045 n

end

end A389123.P17865388814577763554

namespace A389123

/-- `A003462(n)+A001045(n)` -/
def P17865388814577763554.Spec : Prop :=
  ∀ n, P17865388814577763554.a n = A389123 n

end A389123

/-! ## A389123.P17334263891552586718

`A167030(n)+A007051(n)`
-/

namespace A389123.P17334263891552586718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167030 n + A007051 n

end

end A389123.P17334263891552586718

namespace A389123

/-- `A167030(n)+A007051(n)` -/
def P17334263891552586718.Spec : Prop :=
  ∀ n, P17334263891552586718.a n = A389123 n

end A389123

/-! ## A389123.P7330593408530721421

`A261547(n)+A167167(n)`
-/

namespace A389123.P7330593408530721421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261547 n + A167167 n

end

end A389123.P7330593408530721421

namespace A389123

/-- `A261547(n)+A167167(n)` -/
def P7330593408530721421.Spec : Prop :=
  ∀ n, P7330593408530721421.a n = A389123 n

end A389123

/-! ## A389123.P8015789719775891285

`A099754(n)-A052953(n)`
-/

namespace A389123.P8015789719775891285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099754 n - A052953 n

end

end A389123.P8015789719775891285

namespace A389123

/-- `A099754(n)-A052953(n)` -/
def P8015789719775891285.Spec : Prop :=
  ∀ n, P8015789719775891285.a n = A389123 n

end A389123

/-! ## A389123.P7287401635341558923

`A087432(n+1)-A005578(n)`
-/

namespace A389123.P7287401635341558923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087432 (n + 1) - A005578 n

end

end A389123.P7287401635341558923

namespace A389123

/-- `A087432(n+1)-A005578(n)` -/
def P7287401635341558923.Spec : Prop :=
  ∀ n, P7287401635341558923.a n = A389123 n

end A389123

/-! ## A389123.P8102134627291229462

`A099754(n)-2*A005578(n)`
-/

namespace A389123.P8102134627291229462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099754 n - 2 * A005578 n

end

end A389123.P8102134627291229462

namespace A389123

/-- `A099754(n)-2*A005578(n)` -/
def P8102134627291229462.Spec : Prop :=
  ∀ n, P8102134627291229462.a n = A389123 n

end A389123

/-! ## A389123.P5446186419393893224

`xor(A153284(n+1), A389124(n))`
-/

namespace A389123.P5446186419393893224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153284 (n + 1)) (A389124 n)

end

end A389123.P5446186419393893224

namespace A389123

/-- `xor(A153284(n+1), A389124(n))` -/
def P5446186419393893224.Spec : Prop :=
  ∀ n, P5446186419393893224.a n = A389123 n

end A389123

/-! ## A389123.P3563067004475972050

`A007051(n+1)+A001045(n)-A034472(n)`
-/

namespace A389123.P3563067004475972050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (n + 1) + (A001045 n - A034472 n)

end

end A389123.P3563067004475972050

namespace A389123

/-- `A007051(n+1)+A001045(n)-A034472(n)` -/
def P3563067004475972050.Spec : Prop :=
  ∀ n, P3563067004475972050.a n = A389123 n

end A389123

/-! ## A389123.P16057095278790586337

`A007051(n+1)+A001045(n)-A094388(n+1)`
-/

namespace A389123.P16057095278790586337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (n + 1) + (A001045 n - A094388 (n + 1))

end

end A389123.P16057095278790586337

namespace A389123

/-- `A007051(n+1)+A001045(n)-A094388(n+1)` -/
def P16057095278790586337.Spec : Prop :=
  ∀ n, P16057095278790586337.a n = A389123 n

end A389123

/-! ## A389123.P16862378506361678282

`A344747(n+2)+A001045(n)-A140431(n+1)`
-/

namespace A389123.P16862378506361678282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344747 (n + 2) + (A001045 n - A140431 (n + 1))

end

end A389123.P16862378506361678282

namespace A389123

/-- `A344747(n+2)+A001045(n)-A140431(n+1)` -/
def P16862378506361678282.Spec : Prop :=
  ∀ n, P16862378506361678282.a n = A389123 n

end A389123

/-!
# A389124: Upper (1/3,1/2)-midsequence of ((2^n)) and ((3^n)); see Comments.

The programs for A389124, the canonical program `A389124.P2451251241919747109` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389124 has offset 0).

The definition of A389124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389124.P11006138090285291527

`ogf((1-2x-4x^2+7x^3)/(1-5x+5x^2+5x^3-6x^4))`
-/

namespace A389124.P11006138090285291527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -4, 7] [1, -5, 5, 5, -6] n

end

end A389124.P11006138090285291527

namespace A389124

/-- `ogf((1-2x-4x^2+7x^3)/(1-5x+5x^2+5x^3-6x^4))` -/
def P11006138090285291527.Spec : Prop :=
  ∀ n, P11006138090285291527.a n = A389124 n

/-- Found by the tactic `generating_function`. -/
theorem P11006138090285291527.correct : P11006138090285291527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389124, Nat.add_sub_cancel, A389124.P11006138090285291527.a, A389124.P2451251241919747109.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A389124

/-! ## A389124.P2451251241919747109

`5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=17`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389124

/-- `5*a(n-1)-5*a(n-2)-5*a(n-3)+6*a(n-4)` -/
def P2451251241919747109.Spec : Prop :=
  ∀ n, P2451251241919747109.a n = A389124 n

theorem P2451251241919747109.correct : P2451251241919747109.Spec := by
  intro n
  simp only [A389124]

end A389124

/-! ## A389124.P1395928810915431793

`A389123(n)+1`
-/

namespace A389124.P1395928810915431793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389123 n + 1

end

end A389124.P1395928810915431793

namespace A389124

/-- `A389123(n)+1` -/
def P1395928810915431793.Spec : Prop :=
  ∀ n, P1395928810915431793.a n = A389124 n

end A389124

/-! ## A389124.P14113764938340332666

`A007051(n)+round(2^n/3)`
-/

namespace A389124.P14113764938340332666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n + SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3)

end

end A389124.P14113764938340332666

namespace A389124

/-- `A007051(n)+round(2^n/3)` -/
def P14113764938340332666.Spec : Prop :=
  ∀ n, P14113764938340332666.a n = A389124 n

end A389124

/-! ## A389124.P12936931360014498110

`∑[A133494(n)]+round(2^n/3)`
-/

namespace A389124.P12936931360014498110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3)

end

end A389124.P12936931360014498110

namespace A389124

/-- `∑[A133494(n)]+round(2^n/3)` -/
def P12936931360014498110.Spec : Prop :=
  ∀ n, P12936931360014498110.a n = A389124 n

end A389124

/-! ## A389124.P15072068669045127832

`A001045(n)+∑[3^row(C(n, 2))]`
-/

namespace A389124.P15072068669045127832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.triRow (Nat.choose n 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A389124.P15072068669045127832

namespace A389124

/-- `A001045(n)+∑[3^row(C(n, 2))]` -/
def P15072068669045127832.Spec : Prop :=
  ∀ n, P15072068669045127832.a n = A389124 n

end A389124

/-! ## A389124.P16858181450633092700

`A128209(n)+A003462(n)`
-/

namespace A389124.P16858181450633092700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 n + A003462 n

end

end A389124.P16858181450633092700

namespace A389124

/-- `A128209(n)+A003462(n)` -/
def P16858181450633092700.Spec : Prop :=
  ∀ n, P16858181450633092700.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16858181450633092700.correct : P16858181450633092700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P16858181450633092700.a, A389124.P2451251241919747109.a] [A003462, A003462.P13985754852886705544.a, A128209, A128209.P17254602738778112197.a]

end A389124

/-! ## A389124.P17193514642452478297

`A155944(n)+A046717(n)`
-/

namespace A389124.P17193514642452478297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155944 n + A046717 n

end

end A389124.P17193514642452478297

namespace A389124

/-- `A155944(n)+A046717(n)` -/
def P17193514642452478297.Spec : Prop :=
  ∀ n, P17193514642452478297.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17193514642452478297.correct : P17193514642452478297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P17193514642452478297.a, A389124.P2451251241919747109.a] [A046717, A046717.P6816879839242327483.a, A155944, A155944.P5387461706839836261.a]

end A389124

/-! ## A389124.P3781790197143219413

`A167030(n)+A115098(n)`
-/

namespace A389124.P3781790197143219413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167030 n + A115098 n

end

end A389124.P3781790197143219413

namespace A389124

/-- `A167030(n)+A115098(n)` -/
def P3781790197143219413.Spec : Prop :=
  ∀ n, P3781790197143219413.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3781790197143219413.correct : P3781790197143219413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P3781790197143219413.a, A389124.P2451251241919747109.a] [A115098, A115098.P17482726207794591744.a, A167030, A167030.P11582105971661307295.a]

end A389124

/-! ## A389124.P13399623635882413487

`A124302(n+1)+A001045(n)`
-/

namespace A389124.P13399623635882413487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (n + 1) + A001045 n

end

end A389124.P13399623635882413487

namespace A389124

/-- `A124302(n+1)+A001045(n)` -/
def P13399623635882413487.Spec : Prop :=
  ∀ n, P13399623635882413487.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13399623635882413487.correct : P13399623635882413487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P13399623635882413487.a, A389124.P2451251241919747109.a] [A001045, A001045.P7867134490160464591.a, A124302, A124302.P7197067930557024172.a]

end A389124

/-! ## A389124.P2837495794533839905

`A001045(n+2)+A000392(n+1)`
-/

namespace A389124.P2837495794533839905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 2) + A000392 (n + 1)

end

end A389124.P2837495794533839905

namespace A389124

/-- `A001045(n+2)+A000392(n+1)` -/
def P2837495794533839905.Spec : Prop :=
  ∀ n, P2837495794533839905.a n = A389124 n

end A389124

/-! ## A389124.P2289065710765224613

`A091000(n+1)+A232015(n)+A001045(n)`
-/

namespace A389124.P2289065710765224613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091000 (n + 1) + (A232015 n + A001045 n)

end

end A389124.P2289065710765224613

namespace A389124

/-- `A091000(n+1)+A232015(n)+A001045(n)` -/
def P2289065710765224613.Spec : Prop :=
  ∀ n, P2289065710765224613.a n = A389124 n

end A389124

/-! ## A389124.P5011175210076090876

`A005578(n+1)+A007051(n)-A005578(n)`
-/

namespace A389124.P5011175210076090876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005578 (n + 1) + (A007051 n - A005578 n)

end

end A389124.P5011175210076090876

namespace A389124

/-- `A005578(n+1)+A007051(n)-A005578(n)` -/
def P5011175210076090876.Spec : Prop :=
  ∀ n, P5011175210076090876.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5011175210076090876.correct : P5011175210076090876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P5011175210076090876.a, A389124.P2451251241919747109.a] [A005578, A005578.P2291364383458398663.a, A007051, A007051.P7538091996316338365.a]

end A389124

/-! ## A389124.P9087942960060867124

`A034472(n)+A001045(n)-A007051(n)`
-/

namespace A389124.P9087942960060867124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034472 n + A001045 n - A007051 n

end

end A389124.P9087942960060867124

namespace A389124

/-- `A034472(n)+A001045(n)-A007051(n)` -/
def P9087942960060867124.Spec : Prop :=
  ∀ n, P9087942960060867124.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9087942960060867124.correct : P9087942960060867124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P9087942960060867124.a, A389124.P2451251241919747109.a] [A001045, A001045.P7867134490160464591.a, A007051, A007051.P7538091996316338365.a, A034472, A034472.P6935477064191477456.a]

end A389124

/-! ## A389124.P6906232326807032865

`A094388(n+1)+A001045(n)-A007051(n)`
-/

namespace A389124.P6906232326807032865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 (n + 1) + A001045 n - A007051 n

end

end A389124.P6906232326807032865

namespace A389124

/-- `A094388(n+1)+A001045(n)-A007051(n)` -/
def P6906232326807032865.Spec : Prop :=
  ∀ n, P6906232326807032865.a n = A389124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6906232326807032865.correct : P6906232326807032865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389124] [A389124.P6906232326807032865.a, A389124.P2451251241919747109.a] [A001045, A001045.P7867134490160464591.a, A007051, A007051.P7538091996316338365.a, A094388, A094388.P16914362371361978954.a]

end A389124

/-! ## A389124.P10295419622664711758

`A140431(n+1)+A001045(n)-A094556(n+1)`
-/

namespace A389124.P10295419622664711758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140431 (n + 1) + (A001045 n - A094556 (n + 1))

end

end A389124.P10295419622664711758

namespace A389124

/-- `A140431(n+1)+A001045(n)-A094556(n+1)` -/
def P10295419622664711758.Spec : Prop :=
  ∀ n, P10295419622664711758.a n = A389124 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10295419622664711758.correct : P10295419622664711758.Spec := by
  sequence_tactic Tactics.window7_closers_references [A389124] [A389124.P10295419622664711758.a, A389124.P2451251241919747109.a] [A001045, A001045.P7867134490160464591.a, A094556, A094556.P13218273102776200029.a, A140431, A140431.P4392069254811655813.a, A094555, A094555.P5545193610771669695.a]

end A389124

/-!
# A389125: a(n) = Sum_{k=0..floor(n/3)} binomial(n,k) * binomial(2*k,n-3*k).

The programs for A389125, the canonical program `A389125.P1782910390267627758` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389125 has offset 0).

The definition of A389125 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(n, #)*C(2*#, n-3*#)]` (program `A389125.P1782910390267627758`, by `A389125.P1782910390267627758.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389125.P1782910390267627758

`∑{#}[floor(n/3), C(n, #)*C(2*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389125

/-- `∑{#}[floor(n/3), C(n, #)*C(2*#, n-3*#)]` -/
def P1782910390267627758.Spec : Prop :=
  ∀ n, (P1782910390267627758.a n : ℤ) = A389125 n

theorem P1782910390267627758.correct : P1782910390267627758.Spec := by
  intro n
  simp only [A389125]

end A389125

/-! ## A389125.P4339875626955334412

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389127(#)]`
-/

namespace A389125.P4339875626955334412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389127 k : ℚ)

end

end A389125.P4339875626955334412

namespace A389125

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389127(#)]` -/
def P4339875626955334412.Spec : Prop :=
  ∀ n, P4339875626955334412.a n = (A389125 n : ℚ)

end A389125

/-!
# A389126: a(n) = Sum_{k=0..floor(n/4)} binomial(n,k) * binomial(2*k,n-4*k).

The programs for A389126, the canonical program `A389126.P10652813443886129661` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389126 has offset 0).

The definition of A389126 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(n, #)*C(2*#, n-4*#)]` (program `A389126.P10652813443886129661`, by `A389126.P10652813443886129661.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389126.P10652813443886129661

`∑{#}[floor(n/4), C(n, #)*C(2*#, n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389126

/-- `∑{#}[floor(n/4), C(n, #)*C(2*#, n-4*#)]` -/
def P10652813443886129661.Spec : Prop :=
  ∀ n, (P10652813443886129661.a n : ℤ) = A389126 n

theorem P10652813443886129661.correct : P10652813443886129661.Spec := by
  intro n
  simp only [A389126]

end A389126

/-! ## A389126.P7656593675078148544

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389128(#)]`
-/

namespace A389126.P7656593675078148544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389128 k : ℚ)

end

end A389126.P7656593675078148544

namespace A389126

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389128(#)]` -/
def P7656593675078148544.Spec : Prop :=
  ∀ n, P7656593675078148544.a n = (A389126 n : ℚ)

end A389126

/-!
# A389127: a(n) = Sum_{k=0..floor(n/3)} binomial(n,k) * binomial(n+k,n-3*k).

The programs for A389127, the canonical program `A389127.P2328449067250921802` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389127 has offset 0).

The definition of A389127 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(n, #)*C(n+#, n-3*#)]` (program `A389127.P2328449067250921802`, by `A389127.P2328449067250921802.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389127.P2328449067250921802

`∑{#}[floor(n/3), C(n, #)*C(n+#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389127

/-- `∑{#}[floor(n/3), C(n, #)*C(n+#, n-3*#)]` -/
def P2328449067250921802.Spec : Prop :=
  ∀ n, (P2328449067250921802.a n : ℤ) = A389127 n

theorem P2328449067250921802.correct : P2328449067250921802.Spec := by
  intro n
  simp only [A389127]

end A389127

/-! ## A389127.P7015246089487795002

`∑{#}[n, C(n, #)*A389125(#)]`
-/

namespace A389127.P7015246089487795002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A389125 k

end

end A389127.P7015246089487795002

namespace A389127

/-- `∑{#}[n, C(n, #)*A389125(#)]` -/
def P7015246089487795002.Spec : Prop :=
  ∀ n, P7015246089487795002.a n = A389127 n

end A389127

/-! ## A389127.P4426042791918017935

`A002526(n)-∑{e}[A113147(n), #]`
-/

namespace A389127.P4426042791918017935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002526 n - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A389127.P4426042791918017935

namespace A389127

/-- `A002526(n)-∑{e}[A113147(n), #]` -/
def P4426042791918017935.Spec : Prop :=
  ∀ n, P4426042791918017935.a n = A389127 n

end A389127

/-!
# A389128: a(n) = Sum_{k=0..floor(n/4)} binomial(n,k) * binomial(n+k,n-4*k).

The programs for A389128, the canonical program `A389128.P9373172506386128612` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389128 has offset 0).

The definition of A389128 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(n, #)*C(n+#, n-4*#)]` (program `A389128.P9373172506386128612`, by `A389128.P9373172506386128612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389128.P9373172506386128612

`∑{#}[floor(n/4), C(n, #)*C(n+#, n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389128

/-- `∑{#}[floor(n/4), C(n, #)*C(n+#, n-4*#)]` -/
def P9373172506386128612.Spec : Prop :=
  ∀ n, (P9373172506386128612.a n : ℤ) = A389128 n

theorem P9373172506386128612.correct : P9373172506386128612.Spec := by
  intro n
  simp only [A389128]

end A389128

/-! ## A389128.P11287043710105002057

`∑{#}[n, C(n, #)*A389126(#)]`
-/

namespace A389128.P11287043710105002057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A389126 k

end

end A389128.P11287043710105002057

namespace A389128

/-- `∑{#}[n, C(n, #)*A389126(#)]` -/
def P11287043710105002057.Spec : Prop :=
  ∀ n, P11287043710105002057.a n = A389128 n

end A389128

/-! ## A389128.P8399553534603728865

`A064876(A290993(n+1)²)*n+1`
-/

namespace A389128.P8399553534603728865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064876 (A290993 (n + 1) ^ 2).toNat * (n : ℤ) + 1

end

end A389128.P8399553534603728865

namespace A389128

/-- `A064876(A290993(n+1)²)*n+1` -/
def P8399553534603728865.Spec : Prop :=
  ∀ n, P8399553534603728865.a n = A389128 n

end A389128

/-!
# A389129: Expansion of (1/x) * Series_Reversion( x / (1 + x^3 * (1 + x)^2) ).

The programs for A389129, the canonical program `A389129.P4237248833802801944` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389129 has offset 0).

The definition of A389129 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389129.P4237248833802801944

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389129

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*#, n-3*#)]` -/
def P4237248833802801944.Spec : Prop :=
  ∀ n, P4237248833802801944.a n = (A389129 n : ℚ)

end A389129

/-! ## A389129.P13326059616225280622

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389131(#)]`
-/

namespace A389129.P13326059616225280622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389131 k : ℚ)

end

end A389129.P13326059616225280622

namespace A389129

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389131(#)]` -/
def P13326059616225280622.Spec : Prop :=
  ∀ n, P13326059616225280622.a n = (A389129 n : ℚ)

end A389129

/-!
# A389130: Expansion of (1/x) * Series_Reversion( x / (1 + x^4 * (1 + x)^2) ).

The programs for A389130, the canonical program `A389130.P1897007792178584138` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389130 has offset 0).

The definition of A389130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389130.P1897007792178584138

`1/(n+1)*∑{#}[floor(n/4), C(n+1, #)*C(2*#, n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389130

/-- `1/(n+1)*∑{#}[floor(n/4), C(n+1, #)*C(2*#, n-4*#)]` -/
def P1897007792178584138.Spec : Prop :=
  ∀ n, P1897007792178584138.a n = (A389130 n : ℚ)

end A389130

/-! ## A389130.P12385754372508972932

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389132(#)]`
-/

namespace A389130.P12385754372508972932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389132 k : ℚ)

end

end A389130.P12385754372508972932

namespace A389130

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389132(#)]` -/
def P12385754372508972932.Spec : Prop :=
  ∀ n, P12385754372508972932.a n = (A389130 n : ℚ)

end A389130

/-!
# A389131: Expansion of (1/x) * Series_Reversion( x / (1 + x + x^3 * (1 + x)^2) ).

The programs for A389131, the canonical program `A389131.P16031612491105301296` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389131 has offset 0).

The definition of A389131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389131.P16031612491105301296

`∑{#}[n, C(n, #)*A389129(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A389131

/-- `∑{#}[n, C(n, #)*A389129(#)]` -/
def P16031612491105301296.Spec : Prop :=
  ∀ n, P16031612491105301296.a n = A389131 n

theorem P16031612491105301296.correct : P16031612491105301296.Spec := by
  intro n
  simp only [A389131]

end A389131

/-! ## A389131.P7421424359766384055

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(n+#+1, n-3*#)]`
-/

namespace A389131.P7421424359766384055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) k * Nat.choose (n + k + 1) ((n : ℤ) - (3 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A389131.P7421424359766384055

namespace A389131

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(n+#+1, n-3*#)]` -/
def P7421424359766384055.Spec : Prop :=
  ∀ n, P7421424359766384055.a n = (A389131 n : ℚ)

end A389131

/-! ## A389131.P3639343333285296205

`A005041(A249934(n)-1)`
-/

namespace A389131.P3639343333285296205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A249934 n - 1).toNat

end

end A389131.P3639343333285296205

namespace A389131

/-- `A005041(A249934(n)-1)` -/
def P3639343333285296205.Spec : Prop :=
  ∀ n, P3639343333285296205.a n = A389131 n

end A389131

/-! ## A389131.P11902467433521652305

`A325919(n)+A046951(A007052(n))`
-/

namespace A389131.P11902467433521652305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325919 n + A046951 (A007052 n).toNat

end

end A389131.P11902467433521652305

namespace A389131

/-- `A325919(n)+A046951(A007052(n))` -/
def P11902467433521652305.Spec : Prop :=
  ∀ n, P11902467433521652305.a n = A389131 n

end A389131

/-!
# A389132: Expansion of (1/x) * Series_Reversion( x / (1 + x + x^4 * (1 + x)^2) ).

The programs for A389132, the canonical program `A389132.P6375481795478948580` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389132 has offset 0).

The definition of A389132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389132.P6375481795478948580

`∑{#}[n, C(n, #)*A389130(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A389132

/-- `∑{#}[n, C(n, #)*A389130(#)]` -/
def P6375481795478948580.Spec : Prop :=
  ∀ n, P6375481795478948580.a n = A389132 n

theorem P6375481795478948580.correct : P6375481795478948580.Spec := by
  intro n
  simp only [A389132]

end A389132

/-! ## A389132.P8551899448903015251

`1/(n+1)*∑{#}[floor(n/4), C(n+1, #)*C(n+#+1, n-4*#)]`
-/

namespace A389132.P8551899448903015251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) k * Nat.choose (n + k + 1) ((n : ℤ) - (4 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A389132.P8551899448903015251

namespace A389132

/-- `1/(n+1)*∑{#}[floor(n/4), C(n+1, #)*C(n+#+1, n-4*#)]` -/
def P8551899448903015251.Spec : Prop :=
  ∀ n, P8551899448903015251.a n = (A389132 n : ℚ)

end A389132

/-! ## A389132.P622104695767580488

`or(A285007(A141214(n)), A306847(n+2))`
-/

namespace A389132.P622104695767580488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A285007 (A141214 n).toNat) (A306847 (n + 2))

end

end A389132.P622104695767580488

namespace A389132

/-- `or(A285007(A141214(n)), A306847(n+2))` -/
def P622104695767580488.Spec : Prop :=
  ∀ n, P622104695767580488.a n = A389132 n

end A389132

/-! ## A389132.P13939932420757194524

`A371716(n+1)+A145456(A145461(n+2))`
-/

namespace A389132.P13939932420757194524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371716 (n + 1) + A145456 (A145461 (n + 2)).toNat

end

end A389132.P13939932420757194524

namespace A389132

/-- `A371716(n+1)+A145456(A145461(n+2))` -/
def P13939932420757194524.Spec : Prop :=
  ∀ n, P13939932420757194524.a n = A389132 n

end A389132

/-! ## A389132.P4867074379571455552

`or(A285007(A047993(2*n+5)), A373906(n))`
-/

namespace A389132.P4867074379571455552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A285007 (A047993 (2 * n + 5)).toNat) (A373906 n)

end

end A389132.P4867074379571455552

namespace A389132

/-- `or(A285007(A047993(2*n+5)), A373906(n))` -/
def P4867074379571455552.Spec : Prop :=
  ∀ n, P4867074379571455552.a n = A389132 n

end A389132

/-!
# A389136: a(n) = 2*sqrt(n/A037449(n)).

The programs for A389136, the canonical program `A389136.P1117857567589598408` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389136 has offset 1).

The definition of A389136 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A037449, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A389136.P1117857567589598408

`2*sqrt((n+1)/A037449(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A389136

/-- `2*sqrt((n+1)/A037449(n+1))` -/
def P1117857567589598408.Spec : Prop :=
  ∀ n, P1117857567589598408.a n = (A389136 (n + 1) : ℝ)

end A389136

/-! ## A389136.P13433987932009584631

`row(floor(A061891(n)/A037449(n+1)))+1`
-/

namespace A389136.P13433987932009584631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ⌊(A061891 n : ℚ) / (A037449 (n + 1) : ℚ)⌋.toNat + 1

end

end A389136.P13433987932009584631

namespace A389136

/-- `row(floor(A061891(n)/A037449(n+1)))+1` -/
def P13433987932009584631.Spec : Prop :=
  ∀ n, (P13433987932009584631.a n : ℤ) = A389136 (n + 1)

end A389136

/-! ## A389136.P12889468773481399292

`A278541(A063890(n+1))`
-/

namespace A389136.P12889468773481399292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278541 (A063890 (n + 1)).toNat

end

end A389136.P12889468773481399292

namespace A389136

/-- `A278541(A063890(n+1))` -/
def P12889468773481399292.Spec : Prop :=
  ∀ n, P12889468773481399292.a n = A389136 (n + 1)

end A389136

/-! ## A389136.P6991949605528614616

`A050603(A269375(2*(n+2))+A269342(n))`
-/

namespace A389136.P6991949605528614616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (A269375 (2 * (n + 2)) + A269342 n).toNat

end

end A389136.P6991949605528614616

namespace A389136

/-- `A050603(A269375(2*(n+2))+A269342(n))` -/
def P6991949605528614616.Spec : Prop :=
  ∀ n, P6991949605528614616.a n = A389136 (n + 1)

end A389136

/-! ## A389136.P8934736325004897334

`gcd(A287565(2*n+1), A363488(A254047(n+1)))`
-/

namespace A389136.P8934736325004897334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A287565 (2 * n + 1)) (A363488 (A254047 (n + 1)).toNat)

end

end A389136.P8934736325004897334

namespace A389136

/-- `gcd(A287565(2*n+1), A363488(A254047(n+1)))` -/
def P8934736325004897334.Spec : Prop :=
  ∀ n, (P8934736325004897334.a n : ℤ) = A389136 (n + 1)

end A389136

/-!
# A389139: Primes that remain prime when their digits are rotated once to the right in both binary and decimal.

The programs for A389139, there is no canonical definition to state claims against.
-/

/-! ## A389139.P5249174806758501943

`∩[A234901(n+1), A389481(n+1)]`
-/

namespace A389139.P5249174806758501943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389139.P5249174806758501943

/-! ## A389139.P16887266838721563160

`∩[A210394(n+1), A228118(n+1)]`
-/

namespace A389139.P16887266838721563160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389139.P16887266838721563160

/-! ## A389139.P2574838070421755959

`∩[A191852(n+1), A389481(n+1)]`
-/

namespace A389139.P2574838070421755959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389481 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389139.P2574838070421755959

/-!
# A389140: Smallest final number reachable by successively dividing a substring of digits of n by 2.

The programs for A389140, there is no canonical definition to state claims against.
-/

/-! ## A389140.P15123182774818652927

`A000005(A005179(n+2)+n%2)-1`
-/

namespace A389140.P15123182774818652927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A005179 (n + 2) + ((n % 2 : ℕ) : ℤ)).toNat - 1

end

end A389140.P15123182774818652927

/-! ## A389140.P16058808252238084566

`((n+1)/2^val(n+1, 2))%A046092(A355076(2*(n+2)))`
-/

namespace A389140.P16058808252238084566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) (A046092 (A355076 (2 * (n + 2))).toNat)

end

end A389140.P16058808252238084566

/-! ## A389140.P12497386509344006390

`A000265(n+1)%A324186(A033845(3*n+2))`
-/

namespace A389140.P12497386509344006390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000265 (n + 1)) (A324186 (A033845 (3 * n + 2)).toNat)

end

end A389140.P12497386509344006390

/-! ## A389140.P5594421653494575293

`((n+1)/2^val(n+1, 2))%A336818(A004767(n))`
-/

namespace A389140.P5594421653494575293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) (A336818 (A004767 n).toNat)

end

end A389140.P5594421653494575293

/-! ## A389140.P10070024376429375855

`A000265(n+1)%A349207(A003415(n))`
-/

namespace A389140.P10070024376429375855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000265 (n + 1)) (A349207 ((A003415 n).toNat + 21))

end

end A389140.P10070024376429375855

/-!
# A389142: Lower (1/3)-midsequence of square numbers and triangular numbers; see Comments.

The programs for A389142, the canonical program `A389142.P4014684878811075659` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389142 has offset 0).

The definition of A389142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389142.P4014684878811075659

`floor((3*n²+n+1)/6)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389142

/-- `floor((3*n²+n+1)/6)` -/
def P4014684878811075659.Spec : Prop :=
  ∀ n, P4014684878811075659.a n = A389142 n

theorem P4014684878811075659.correct : P4014684878811075659.Spec := by
  intro n
  simp only [A389142]

end A389142

/-! ## A389142.P399173406078141643

`ogf((2x^2+x^3)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A389142.P399173406078141643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A389142.P399173406078141643

namespace A389142

/-- `ogf((2x^2+x^3)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P399173406078141643.Spec : Prop :=
  ∀ n, P399173406078141643.a n = A389142 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P399173406078141643.correct : P399173406078141643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389142, Nat.add_sub_cancel, A389142.P399173406078141643.a, A389142.P4014684878811075659.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A389142

/-! ## A389142.P3673296786485181643

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5, a(4)=8`
-/

namespace A389142.P3673296786485181643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 5, 8] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A389142.P3673296786485181643

namespace A389142

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P3673296786485181643.Spec : Prop :=
  ∀ n, P3673296786485181643.a n = A389142 n

end A389142

/-! ## A389142.P15926330741385926438

`∑[n-∑[n]%3]`
-/

namespace A389142.P15926330741385926438
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j) % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P15926330741385926438

namespace A389142

/-- `∑[n-∑[n]%3]` -/
def P15926330741385926438.Spec : Prop :=
  ∀ n, P15926330741385926438.a n = A389142 n

end A389142

/-! ## A389142.P5553920746799248031

`∑[fp[∑[(n+2)%3]]]`
-/

namespace A389142.P5553920746799248031
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P5553920746799248031

namespace A389142

/-- `∑[fp[∑[(n+2)%3]]]` -/
def P5553920746799248031.Spec : Prop :=
  ∀ n, (P5553920746799248031.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P15597937154139835983

`floor(Δ[n*C(n, 2)]/3)`
-/

namespace A389142.P15597937154139835983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 3⌋

end

end A389142.P15597937154139835983

namespace A389142

/-- `floor(Δ[n*C(n, 2)]/3)` -/
def P15597937154139835983.Spec : Prop :=
  ∀ n, P15597937154139835983.a n = A389142 n

end A389142

/-! ## A389142.P15605352766407208717

`∑[3+a(n-3)]` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A389142.P15605352766407208717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  3 + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P15605352766407208717

namespace A389142

/-- `∑[3+a(n-3)]` -/
def P15605352766407208717.Spec : Prop :=
  ∀ n, (P15605352766407208717.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P3069167242201820679

`floor(C(n+1, 2)-n/3)`
-/

namespace A389142.P3069167242201820679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 2 : ℚ) - (n : ℚ) / 3⌋

end

end A389142.P3069167242201820679

namespace A389142

/-- `floor(C(n+1, 2)-n/3)` -/
def P3069167242201820679.Spec : Prop :=
  ∀ n, P3069167242201820679.a n = A389142 n

end A389142

/-! ## A389142.P1736734082728761559

`C(n+1, 2)-ceil(n/3)`
-/

namespace A389142.P1736734082728761559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℤ) - ⌈(n : ℚ) / 3⌉

end

end A389142.P1736734082728761559

namespace A389142

/-- `C(n+1, 2)-ceil(n/3)` -/
def P1736734082728761559.Spec : Prop :=
  ∀ n, P1736734082728761559.a n = A389142 n

end A389142

/-! ## A389142.P2947996374650345399

`floor(2*n/3)+C(n, 2)`
-/

namespace A389142.P2947996374650345399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋ + (Nat.choose n 2 : ℤ)

end

end A389142.P2947996374650345399

namespace A389142

/-- `floor(2*n/3)+C(n, 2)` -/
def P2947996374650345399.Spec : Prop :=
  ∀ n, P2947996374650345399.a n = A389142 n

end A389142

/-! ## A389142.P6819278019614513177

`∑[fp[char[3*n]+n+1]]`
-/

namespace A389142.P6819278019614513177
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P6819278019614513177

namespace A389142

/-- `∑[fp[char[3*n]+n+1]]` -/
def P6819278019614513177.Spec : Prop :=
  ∀ n, (P6819278019614513177.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P13045363324870910014

`∑[∑[abs(a(n-3))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`
-/

namespace A389142.P13045363324870910014
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P13045363324870910014

namespace A389142

/-- `∑[∑[abs(a(n-3))]]` -/
def P13045363324870910014.Spec : Prop :=
  ∀ n, (P13045363324870910014.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P3565512707335306046

`∑[∑[dr(a(n-3))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`
-/

namespace A389142.P3565512707335306046
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P3565512707335306046

namespace A389142

/-- `∑[∑[dr(a(n-3))]]` -/
def P3565512707335306046.Spec : Prop :=
  ∀ n, (P3565512707335306046.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P2777948917830905982

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A389142.P2777948917830905982
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P2777948917830905982

namespace A389142

/-- `∑[∑[floor(a(n-3))]]` -/
def P2777948917830905982.Spec : Prop :=
  ∀ n, (P2777948917830905982.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P1923389362554185642

`∑[∑[ceil(a(n-3))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A389142.P1923389362554185642
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P1923389362554185642

namespace A389142

/-- `∑[∑[ceil(a(n-3))]]` -/
def P1923389362554185642.Spec : Prop :=
  ∀ n, (P1923389362554185642.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P16344893921536834086

`∑[∑[round(a(n-3))]]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`

`round` is left out, it is the identity on integers.
-/

namespace A389142.P16344893921536834086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P16344893921536834086

namespace A389142

/-- `∑[∑[round(a(n-3))]]` -/
def P16344893921536834086.Spec : Prop :=
  ∀ n, (P16344893921536834086.a n : ℤ) = A389142 n

end A389142

/-! ## A389142.P16309619434857629880

`∑[n+1-runs[or(n, n+1)]]`
-/

namespace A389142.P16309619434857629880
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389142.P16309619434857629880

namespace A389142

/-- `∑[n+1-runs[or(n, n+1)]]` -/
def P16309619434857629880.Spec : Prop :=
  ∀ n, P16309619434857629880.a n = A389142 n

end A389142

/-! ## A389142.P128167000203928837

`∑[n]-∑[a(n-3)²]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A389142.P128167000203928837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  f2 (n - 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A389142.P128167000203928837

namespace A389142

/-- `∑[n]-∑[a(n-3)²]` -/
def P128167000203928837.Spec : Prop :=
  ∀ n, P128167000203928837.a n = A389142 n

end A389142

/-! ## A389142.P7735734055342775059

`(n+1)²%∑[∑[(n+1)%3]]`
-/

namespace A389142.P7735734055342775059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 % (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A389142.P7735734055342775059

namespace A389142

/-- `(n+1)²%∑[∑[(n+1)%3]]` -/
def P7735734055342775059.Spec : Prop :=
  ∀ n, (P7735734055342775059.a n : ℤ) = A389142 n

end A389142

/-!
# A389143: Upper (1/3)-midsequence of square numbers and triangular numbers; see Comments.

The programs for A389143, the canonical program `A389143.P8194175019073902030` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389143 has offset 0).

The definition of A389143 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389143.P8194175019073902030

`ceil((3*n²+n)/6)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389143

/-- `ceil((3*n²+n)/6)` -/
def P8194175019073902030.Spec : Prop :=
  ∀ n, P8194175019073902030.a n = A389143 n

theorem P8194175019073902030.correct : P8194175019073902030.Spec := by
  intro n
  simp only [A389143]

end A389143

/-! ## A389143.P4603129203020954986

`ogf((x+x^2+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A389143.P4603129203020954986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, 1] [1, -2, 1, -1, 2, -1] n

end

end A389143.P4603129203020954986

namespace A389143

/-- `ogf((x+x^2+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P4603129203020954986.Spec : Prop :=
  ∀ n, P4603129203020954986.a n = A389143 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P4603129203020954986.correct : P4603129203020954986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389143, Nat.add_sub_cancel, A389143.P4603129203020954986.a, A389143.P8194175019073902030.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A389143

/-! ## A389143.P12431063845769225321

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=9`
-/

namespace A389143.P12431063845769225321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 5, 9] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A389143.P12431063845769225321

namespace A389143

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P12431063845769225321.Spec : Prop :=
  ∀ n, P12431063845769225321.a n = A389143 n

end A389143

/-! ## A389143.P15683013490816785160

`∑[fp[∑[n%3]+1]]`
-/

namespace A389143.P15683013490816785160
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P15683013490816785160

namespace A389143

/-- `∑[fp[∑[n%3]+1]]` -/
def P15683013490816785160.Spec : Prop :=
  ∀ n, (P15683013490816785160.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P7217265191986287737

`∑[n-C(dr(n²), 9)]`
-/

namespace A389143.P7217265191986287737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (SequenceMachineLib.digitalRoot (n ^ 2 : ℤ)) 9 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P7217265191986287737

namespace A389143

/-- `∑[n-C(dr(n²), 9)]` -/
def P7217265191986287737.Spec : Prop :=
  ∀ n, P7217265191986287737.a n = A389143 n

end A389143

/-! ## A389143.P13416898641422301349

`∑[n-∑{p}[n, val(#, 3)]]`
-/

namespace A389143.P13416898641422301349
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P13416898641422301349

namespace A389143

/-- `∑[n-∑{p}[n, val(#, 3)]]` -/
def P13416898641422301349.Spec : Prop :=
  ∀ n, P13416898641422301349.a n = A389143 n

end A389143

/-! ## A389143.P3826095363863380180

`∑[n-val(∏{p}[n, #], 3)]`
-/

namespace A389143.P3826095363863380180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f2 n), p) 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P3826095363863380180

namespace A389143

/-- `∑[n-val(∏{p}[n, #], 3)]` -/
def P3826095363863380180.Spec : Prop :=
  ∀ n, P3826095363863380180.a n = A389143 n

end A389143

/-! ## A389143.P6858339438681538793

`∑[fp[fp[lcm(3, n)/3]]]`
-/

namespace A389143.P6858339438681538793
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 n : ℚ) / 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P6858339438681538793

namespace A389143

/-- `∑[fp[fp[lcm(3, n)/3]]]` -/
def P6858339438681538793.Spec : Prop :=
  ∀ n, (P6858339438681538793.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P5336204895681542556

`∑[fp[fp[n/gcd(3, n)]]]`
-/

namespace A389143.P5336204895681542556
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.gcd 3 n : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P5336204895681542556

namespace A389143

/-- `∑[fp[fp[n/gcd(3, n)]]]` -/
def P5336204895681542556.Spec : Prop :=
  ∀ n, (P5336204895681542556.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P10345612586226068167

`C(n+1, 2)-floor(n/3)`
-/

namespace A389143.P10345612586226068167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℤ) - ⌊(n : ℚ) / 3⌋

end

end A389143.P10345612586226068167

namespace A389143

/-- `C(n+1, 2)-floor(n/3)` -/
def P10345612586226068167.Spec : Prop :=
  ∀ n, P10345612586226068167.a n = A389143 n

end A389143

/-! ## A389143.P13694032530281255477

`ceil(2*n/3)+C(n, 2)`
-/

namespace A389143.P13694032530281255477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n : ℚ) / 3⌉ + (Nat.choose n 2 : ℤ)

end

end A389143.P13694032530281255477

namespace A389143

/-- `ceil(2*n/3)+C(n, 2)` -/
def P13694032530281255477.Spec : Prop :=
  ∀ n, P13694032530281255477.a n = A389143 n

end A389143

/-! ## A389143.P925549907896308204

`∑[a(n-3)+3]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A389143.P925549907896308204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f1 =>
  f1 (n - 3) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P925549907896308204

namespace A389143

/-- `∑[a(n-3)+3]` -/
def P925549907896308204.Spec : Prop :=
  ∀ n, (P925549907896308204.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P13281127640560156962

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A389143.P13281127640560156962
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 0, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P13281127640560156962

namespace A389143

/-- `∑[∑[floor(a(n-3))]]` -/
def P13281127640560156962.Spec : Prop :=
  ∀ n, (P13281127640560156962.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P14592167861370731157

`round(C(n+1, 2)-(n-1)/3)`
-/

namespace A389143.P14592167861370731157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 1) 2 : ℚ) - ((n : ℤ) - 1 : ℚ) / 3)

end

end A389143.P14592167861370731157

namespace A389143

/-- `round(C(n+1, 2)-(n-1)/3)` -/
def P14592167861370731157.Spec : Prop :=
  ∀ n, P14592167861370731157.a n = A389143 n

end A389143

/-! ## A389143.P4323090159999890678

`a(n-3)+3*n-4` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A389143.P4323090159999890678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  a (n - 3) + (3 * n : ℤ) - 4

end

end A389143.P4323090159999890678

namespace A389143

/-- `a(n-3)+3*n-4` -/
def P4323090159999890678.Spec : Prop :=
  ∀ n, P4323090159999890678.a n = A389143 n

end A389143

/-! ## A389143.P7771444449637425880

`∑[n]-∑[a(n-3)²]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A389143.P7771444449637425880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f2 =>
  f2 (n - 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A389143.P7771444449637425880

namespace A389143

/-- `∑[n]-∑[a(n-3)²]` -/
def P7771444449637425880.Spec : Prop :=
  ∀ n, P7771444449637425880.a n = A389143 n

end A389143

/-! ## A389143.P86203108387139740

`∑[∑[a(n-3)^a(n-2)]]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0, a(4)=2`
-/

namespace A389143.P86203108387139740
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 0, 2] fun n f2 =>
  f2 (n - 3) ^ f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P86203108387139740

namespace A389143

/-- `∑[∑[a(n-3)^a(n-2)]]` -/
def P86203108387139740.Spec : Prop :=
  ∀ n, (P86203108387139740.a n : ℤ) = A389143 n

end A389143

/-! ## A389143.P10588541060382342882

`∑[n+1]-∪[2*(2*n+1), 2*n+1]`
-/

namespace A389143.P10588541060382342882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n : ℤ)

end

end A389143.P10588541060382342882

namespace A389143

/-- `∑[n+1]-∪[2*(2*n+1), 2*n+1]` -/
def P10588541060382342882.Spec : Prop :=
  ∀ n, P10588541060382342882.a n = A389143 n

end A389143

/-! ## A389143.P3015236186823251765

`∑[A335129(n+3)]`
-/

namespace A389143.P3015236186823251765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335129 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389143.P3015236186823251765

namespace A389143

/-- `∑[A335129(n+3)]` -/
def P3015236186823251765.Spec : Prop :=
  ∀ n, P3015236186823251765.a n = A389143 n

end A389143

/-! ## A389143.P6885272307788405693

`n²-A171452(n)`
-/

namespace A389143.P6885272307788405693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A171452 n

end

end A389143.P6885272307788405693

namespace A389143

/-- `n²-A171452(n)` -/
def P6885272307788405693.Spec : Prop :=
  ∀ n, P6885272307788405693.a n = A389143 n

end A389143

/-!
# A389144: Weak numbers k such that lpf(k)^2 | k, where lpf(n) denotes the least prime factor of n (A020639).

The programs for A389144, the canonical program `A389144.P17569700161974423594` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389144 has offset 1).

The definition of A389144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9670 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389144.P9303640738257632891

`filter[A283050(n+1), A354090(#)]`
-/

namespace A389144.P9303640738257632891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354090 (f1 j).toNat = 1) n)

end

end A389144.P9303640738257632891

namespace A389144

/-- `filter[A283050(n+1), A354090(#)]` -/
def P9303640738257632891.Spec : Prop :=
  ∀ n, P9303640738257632891.a n = A389144 (n + 1)

end A389144

/-! ## A389144.P17569700161974423594

`filter[A283050(n+1), A389905(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A389144

/-- `filter[A283050(n+1), A389905(#)]` -/
def P17569700161974423594.Spec : Prop :=
  ∀ n, P17569700161974423594.a n = A389144 (n + 1)

theorem P17569700161974423594.correct : P17569700161974423594.Spec := by
  intro n
  simp only [A389144, Nat.add_sub_cancel]

end A389144

/-! ## A389144.P13442328069711189050

`filter[A332785(n+1), A319710(#)]`
-/

namespace A389144.P13442328069711189050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A389144.P13442328069711189050

namespace A389144

/-- `filter[A332785(n+1), A319710(#)]` -/
def P13442328069711189050.Spec : Prop :=
  ∀ n, P13442328069711189050.a n = A389144 (n + 1)

end A389144

/-! ## A389144.P7200404172060455141

`∩[A283050(n+1), A332785(n+1)]`
-/

namespace A389144.P7200404172060455141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389144.P7200404172060455141

namespace A389144

/-- `∩[A283050(n+1), A332785(n+1)]` -/
def P7200404172060455141.Spec : Prop :=
  ∀ n, (P7200404172060455141.a n : ℤ) = A389144 (n + 1)

end A389144

/-! ## A389144.P459142762206757930

`filter[A389065(n+1), A319710(#)]`
-/

namespace A389144.P459142762206757930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A389144.P459142762206757930

namespace A389144

/-- `filter[A389065(n+1), A319710(#)]` -/
def P459142762206757930.Spec : Prop :=
  ∀ n, P459142762206757930.a n = A389144 (n + 1)

end A389144

/-! ## A389144.P1711843292230733263

`∩[A283050(n+1), A389065(n+1)]`
-/

namespace A389144.P1711843292230733263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389144.P1711843292230733263

namespace A389144

/-- `∩[A283050(n+1), A389065(n+1)]` -/
def P1711843292230733263.Spec : Prop :=
  ∀ n, (P1711843292230733263.a n : ℤ) = A389144 (n + 1)

end A389144

/-! ## A389144.P859200420968393552

`filter[A052485(n+1), A319710(#)]`
-/

namespace A389144.P859200420968393552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A389144.P859200420968393552

namespace A389144

/-- `filter[A052485(n+1), A319710(#)]` -/
def P859200420968393552.Spec : Prop :=
  ∀ n, P859200420968393552.a n = A389144 (n + 1)

end A389144

/-! ## A389144.P5796286127161673705

`∩[A052485(1+n), A283050(n+1)]`
-/

namespace A389144.P5796286127161673705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389144.P5796286127161673705

namespace A389144

/-- `∩[A052485(1+n), A283050(n+1)]` -/
def P5796286127161673705.Spec : Prop :=
  ∀ n, (P5796286127161673705.a n : ℤ) = A389144 (n + 1)

end A389144

/-!
# A389145: Weak numbers k such that gpf(k)^2 | k, where gpf(n) denotes the greatest prime factor of n (A006530).

The programs for A389145, the canonical program `A389145.P10490325618083790379` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389145 has offset 1).

The definition of A389145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 929 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389145.P10490325618083790379

`filter[A070003(1+n), A389905(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A389145

/-- `filter[A070003(1+n), A389905(#)]` -/
def P10490325618083790379.Spec : Prop :=
  ∀ n, P10490325618083790379.a n = A389145 (n + 1)

theorem P10490325618083790379.correct : P10490325618083790379.Spec := by
  intro n
  simp only [A389145, Nat.add_sub_cancel]

end A389145

/-! ## A389145.P8987934393305272790

`filter[A388306(n+1), A389905(#)]`
-/

namespace A389145.P8987934393305272790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A389145.P8987934393305272790

namespace A389145

/-- `filter[A388306(n+1), A389905(#)]` -/
def P8987934393305272790.Spec : Prop :=
  ∀ n, P8987934393305272790.a n = A389145 (n + 1)

end A389145

/-! ## A389145.P10941054272378470566

`filter[A387919(n+1), A319988(#)]`
-/

namespace A389145.P10941054272378470566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A389145.P10941054272378470566

namespace A389145

/-- `filter[A387919(n+1), A319988(#)]` -/
def P10941054272378470566.Spec : Prop :=
  ∀ n, P10941054272378470566.a n = A389145 (n + 1)

end A389145

/-! ## A389145.P17142462220003466255

`∩[A070003(n+1), A387919(n+1)]`
-/

namespace A389145.P17142462220003466255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P17142462220003466255

namespace A389145

/-- `∩[A070003(n+1), A387919(n+1)]` -/
def P17142462220003466255.Spec : Prop :=
  ∀ n, (P17142462220003466255.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P4977317032155933751

`∩[A387919(n+1), A388306(n+1)]`
-/

namespace A389145.P4977317032155933751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P4977317032155933751

namespace A389145

/-- `∩[A387919(n+1), A388306(n+1)]` -/
def P4977317032155933751.Spec : Prop :=
  ∀ n, (P4977317032155933751.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P9668424797004658782

`filter[A332785(n+1), A319988(#)]`
-/

namespace A389145.P9668424797004658782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A389145.P9668424797004658782

namespace A389145

/-- `filter[A332785(n+1), A319988(#)]` -/
def P9668424797004658782.Spec : Prop :=
  ∀ n, P9668424797004658782.a n = A389145 (n + 1)

end A389145

/-! ## A389145.P15988091112116024300

`∩[A070003(n+1), A332785(n+1)]`
-/

namespace A389145.P15988091112116024300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P15988091112116024300

namespace A389145

/-- `∩[A070003(n+1), A332785(n+1)]` -/
def P15988091112116024300.Spec : Prop :=
  ∀ n, (P15988091112116024300.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P13165433081660098051

`∩[A332785(n+1), A388306(n+1)]`
-/

namespace A389145.P13165433081660098051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P13165433081660098051

namespace A389145

/-- `∩[A332785(n+1), A388306(n+1)]` -/
def P13165433081660098051.Spec : Prop :=
  ∀ n, (P13165433081660098051.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P11156224571130191787

`filter[A389065(n+1), A319988(#)]`
-/

namespace A389145.P11156224571130191787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A389145.P11156224571130191787

namespace A389145

/-- `filter[A389065(n+1), A319988(#)]` -/
def P11156224571130191787.Spec : Prop :=
  ∀ n, P11156224571130191787.a n = A389145 (n + 1)

end A389145

/-! ## A389145.P591363603397091581

`∩[A070003(n+1), A389065(n+1)]`
-/

namespace A389145.P591363603397091581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P591363603397091581

namespace A389145

/-- `∩[A070003(n+1), A389065(n+1)]` -/
def P591363603397091581.Spec : Prop :=
  ∀ n, (P591363603397091581.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P10195106515967634284

`∩[A388306(n+1), A389065(n+1)]`
-/

namespace A389145.P10195106515967634284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P10195106515967634284

namespace A389145

/-- `∩[A388306(n+1), A389065(n+1)]` -/
def P10195106515967634284.Spec : Prop :=
  ∀ n, (P10195106515967634284.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P4522724568390420112

`filter[A052485(n+1), A319988(#)]`
-/

namespace A389145.P4522724568390420112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A389145.P4522724568390420112

namespace A389145

/-- `filter[A052485(n+1), A319988(#)]` -/
def P4522724568390420112.Spec : Prop :=
  ∀ n, P4522724568390420112.a n = A389145 (n + 1)

end A389145

/-! ## A389145.P3992508681244879489

`∩[A052485(n+1), A070003(n+1)]`
-/

namespace A389145.P3992508681244879489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P3992508681244879489

namespace A389145

/-- `∩[A052485(n+1), A070003(n+1)]` -/
def P3992508681244879489.Spec : Prop :=
  ∀ n, (P3992508681244879489.a n : ℤ) = A389145 (n + 1)

end A389145

/-! ## A389145.P13751892347106297977

`∩[A052485(n+1), A388306(n+1)]`
-/

namespace A389145.P13751892347106297977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389145.P13751892347106297977

namespace A389145

/-- `∩[A052485(n+1), A388306(n+1)]` -/
def P13751892347106297977.Spec : Prop :=
  ∀ n, (P13751892347106297977.a n : ℤ) = A389145 (n + 1)

end A389145

/-!
# A389146: Classification of nonnegative integers into numbers in {0, 1}, primes, proper prime powers, weak composites, and powerful numbers that are not prime powers.

The programs for A389146, there is no canonical definition to state claims against.
-/

/-! ## A389146.P15999833408853985367

`A294901(gcd(n, A338439(n)))`
-/

namespace A389146.P15999833408853985367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294901 (Int.gcd (n : ℤ) (A338439 n))

end

end A389146.P15999833408853985367

/-! ## A389146.P17178087546963354865

`A059252(A000005(∏{d}[n, #]))`
-/

namespace A389146.P17178087546963354865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059252 (A000005 (∏ d ∈ Nat.divisors (f1 n), d)).toNat

end

end A389146.P17178087546963354865

/-! ## A389146.P10041484987228490419

`∑{e}[A000079(n), A294901(#)]`
-/

namespace A389146.P10041484987228490419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A294901 (Nat.factorization (f1 n).natAbs p)

end

end A389146.P10041484987228490419

/-! ## A389146.P3652928823658006683

`A031346(A223195(n+1)+A049820(n+1))`
-/

namespace A389146.P3652928823658006683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 (A223195 (n + 1) + A049820 (n + 1)).toNat

end

end A389146.P3652928823658006683

/-! ## A389146.P4903317267507826988

`A388303(A374431(n))`
-/

namespace A389146.P4903317267507826988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388303 (A374431 n).toNat

end

end A389146.P4903317267507826988

/-!
# A389150: Nonprimes k with no proper divisor d such that gcd(d^2 - 1, k) = 1.

The programs for A389150, there is no canonical definition to state claims against.
-/

/-! ## A389150.P9409101289451209588

`filter[A087784(n+1), A386476(#)]`
-/

namespace A389150.P9409101289451209588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A386476 (f1 j).toNat = 1) n)

end

end A389150.P9409101289451209588

/-! ## A389150.P5026816022876252846

`A007947(A387696(n)*A396949(n+1))`
-/

namespace A389150.P5026816022876252846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A387696 n * A396949 (n + 1)).toNat

end

end A389150.P5026816022876252846

/-!
# A389151: a(n) = Sum_{k=0..floor(n/2)} binomial(n,k) * binomial(4*k,n-2*k).

The programs for A389151, the canonical program `A389151.P1397906932400288644` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389151 has offset 0).

The definition of A389151 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(n, #)*C(4*#, n-2*#)]` (program `A389151.P1397906932400288644`, by `A389151.P1397906932400288644.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389151.P1397906932400288644

`∑{#}[floor(n/2), C(n, #)*C(4*#, n-2*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389151

/-- `∑{#}[floor(n/2), C(n, #)*C(4*#, n-2*#)]` -/
def P1397906932400288644.Spec : Prop :=
  ∀ n, (P1397906932400288644.a n : ℤ) = A389151 n

theorem P1397906932400288644.correct : P1397906932400288644.Spec := by
  intro n
  simp only [A389151]

end A389151

/-! ## A389151.P14266251775428815682

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389153(#)]`
-/

namespace A389151.P14266251775428815682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389153 k : ℚ)

end

end A389151.P14266251775428815682

namespace A389151

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389153(#)]` -/
def P14266251775428815682.Spec : Prop :=
  ∀ n, P14266251775428815682.a n = (A389151 n : ℚ)

end A389151

/-!
# A389152: a(n) = Sum_{k=0..floor(n/3)} binomial(n,k) * binomial(4*k,n-3*k).

The programs for A389152, the canonical program `A389152.P7040880337813571919` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389152 has offset 0).

The definition of A389152 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(n, #)*C(4*#, n-3*#)]` (program `A389152.P7040880337813571919`, by `A389152.P7040880337813571919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389152.P7040880337813571919

`∑{#}[floor(n/3), C(n, #)*C(4*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389152

/-- `∑{#}[floor(n/3), C(n, #)*C(4*#, n-3*#)]` -/
def P7040880337813571919.Spec : Prop :=
  ∀ n, (P7040880337813571919.a n : ℤ) = A389152 n

theorem P7040880337813571919.correct : P7040880337813571919.Spec := by
  intro n
  simp only [A389152]

end A389152

/-! ## A389152.P12888365252151342248

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389154(#)]`
-/

namespace A389152.P12888365252151342248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389154 k : ℚ)

end

end A389152.P12888365252151342248

namespace A389152

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389154(#)]` -/
def P12888365252151342248.Spec : Prop :=
  ∀ n, P12888365252151342248.a n = (A389152 n : ℚ)

end A389152

/-!
# A389153: a(n) = Sum_{k=0..floor(n/2)} binomial(n,k) * binomial(n+3*k,n-2*k).

The programs for A389153, the canonical program `A389153.P15085716325622081404` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389153 has offset 0).

The definition of A389153 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(n, #)*C(n+3*#, n-2*#)]` (program `A389153.P15085716325622081404`, by `A389153.P15085716325622081404.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389153.P15085716325622081404

`∑{#}[floor(n/2), C(n, #)*C(n+3*#, n-2*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389153

/-- `∑{#}[floor(n/2), C(n, #)*C(n+3*#, n-2*#)]` -/
def P15085716325622081404.Spec : Prop :=
  ∀ n, (P15085716325622081404.a n : ℤ) = A389153 n

theorem P15085716325622081404.correct : P15085716325622081404.Spec := by
  intro n
  simp only [A389153]

end A389153

/-! ## A389153.P6970296762288250487

`∑{#}[n, C(n, #)*A389151(#)]`
-/

namespace A389153.P6970296762288250487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A389151 k

end

end A389153.P6970296762288250487

namespace A389153

/-- `∑{#}[n, C(n, #)*A389151(#)]` -/
def P6970296762288250487.Spec : Prop :=
  ∀ n, P6970296762288250487.a n = A389153 n

end A389153

/-!
# A389154: a(n) = Sum_{k=0..floor(n/3)} binomial(n,k) * binomial(n+3*k,n-3*k).

The programs for A389154, the canonical program `A389154.P5297097179695726541` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389154 has offset 0).

The definition of A389154 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(n, #)*C(n+3*#, n-3*#)]` (program `A389154.P5297097179695726541`, by `A389154.P5297097179695726541.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389154.P5297097179695726541

`∑{#}[floor(n/3), C(n, #)*C(n+3*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389154

/-- `∑{#}[floor(n/3), C(n, #)*C(n+3*#, n-3*#)]` -/
def P5297097179695726541.Spec : Prop :=
  ∀ n, (P5297097179695726541.a n : ℤ) = A389154 n

theorem P5297097179695726541.correct : P5297097179695726541.Spec := by
  intro n
  simp only [A389154]

end A389154

/-! ## A389154.P17087131736823956255

`∑{#}[n, C(n, #)*A389152(#)]`
-/

namespace A389154.P17087131736823956255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A389152 k

end

end A389154.P17087131736823956255

namespace A389154

/-- `∑{#}[n, C(n, #)*A389152(#)]` -/
def P17087131736823956255.Spec : Prop :=
  ∀ n, P17087131736823956255.a n = A389154 n

end A389154

/-!
# A389155: Expansion of (1/x) * Series_Reversion( x / (1 + x^2 * (1 + x)^4) ).

The programs for A389155, the canonical program `A389155.P17284709099136575608` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389155 has offset 0).

The definition of A389155 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389155.P17284709099136575608

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(4*#, n-2*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389155

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(4*#, n-2*#)]` -/
def P17284709099136575608.Spec : Prop :=
  ∀ n, P17284709099136575608.a n = (A389155 n : ℚ)

end A389155

/-! ## A389155.P6677943803081168482

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389157(#)]`
-/

namespace A389155.P6677943803081168482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389157 k : ℚ)

end

end A389155.P6677943803081168482

namespace A389155

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389157(#)]` -/
def P6677943803081168482.Spec : Prop :=
  ∀ n, P6677943803081168482.a n = (A389155 n : ℚ)

end A389155

/-!
# A389156: Expansion of (1/x) * Series_Reversion( x / (1 + x^3 * (1 + x)^4) ).

The programs for A389156, the canonical program `A389156.P678423434742383391` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389156 has offset 0).

The definition of A389156 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389156.P678423434742383391

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(4*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389156

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(4*#, n-3*#)]` -/
def P678423434742383391.Spec : Prop :=
  ∀ n, P678423434742383391.a n = (A389156 n : ℚ)

end A389156

/-! ## A389156.P7991588958037705485

`∑{#}[n, (-1)^(n-#)*C(n, #)*A389158(#)]`
-/

namespace A389156.P7991588958037705485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A389158 k : ℚ)

end

end A389156.P7991588958037705485

namespace A389156

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A389158(#)]` -/
def P7991588958037705485.Spec : Prop :=
  ∀ n, P7991588958037705485.a n = (A389156 n : ℚ)

end A389156

/-!
# A389157: Expansion of (1/x) * Series_Reversion( x / (1 + x + x^2 * (1 + x)^4) ).

The programs for A389157, the canonical program `A389157.P16165274126817931735` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389157 has offset 0).

The definition of A389157 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389157.P16165274126817931735

`∑{#}[n, C(n, #)*A389155(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A389157

/-- `∑{#}[n, C(n, #)*A389155(#)]` -/
def P16165274126817931735.Spec : Prop :=
  ∀ n, P16165274126817931735.a n = A389157 n

theorem P16165274126817931735.correct : P16165274126817931735.Spec := by
  intro n
  simp only [A389157]

end A389157

/-! ## A389157.P3899671150498198107

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(n+3*#+1, n-2*#)]`
-/

namespace A389157.P3899671150498198107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) k * Nat.choose (n + 3 * k + 1) ((n : ℤ) - (2 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A389157.P3899671150498198107

namespace A389157

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(n+3*#+1, n-2*#)]` -/
def P3899671150498198107.Spec : Prop :=
  ∀ n, P3899671150498198107.a n = (A389157 n : ℚ)

end A389157

/-! ## A389157.P7754028316248713920

`A209081(A149455(n))`
-/

namespace A389157.P7754028316248713920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209081 (A149455 n).toNat

end

end A389157.P7754028316248713920

namespace A389157

/-- `A209081(A149455(n))` -/
def P7754028316248713920.Spec : Prop :=
  ∀ n, P7754028316248713920.a n = A389157 n

end A389157

/-!
# A389158: Expansion of (1/x) * Series_Reversion( x / (1 + x + x^3 * (1 + x)^4) ).

The programs for A389158, the canonical program `A389158.P13337282443435549306` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389158 has offset 0).

The definition of A389158 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389158.P13337282443435549306

`∑{#}[n, C(n, #)*A389156(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A389158

/-- `∑{#}[n, C(n, #)*A389156(#)]` -/
def P13337282443435549306.Spec : Prop :=
  ∀ n, P13337282443435549306.a n = A389158 n

theorem P13337282443435549306.correct : P13337282443435549306.Spec := by
  intro n
  simp only [A389158]

end A389158

/-! ## A389158.P6872709226748527032

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(n+3*#+1, n-3*#)]`
-/

namespace A389158.P6872709226748527032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) k * Nat.choose (n + 3 * k + 1) ((n : ℤ) - (3 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A389158.P6872709226748527032

namespace A389158

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(n+3*#+1, n-3*#)]` -/
def P6872709226748527032.Spec : Prop :=
  ∀ n, P6872709226748527032.a n = (A389158 n : ℚ)

end A389158

/-! ## A389158.P1281505089966577629

`A131280(a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A389158.P1281505089966577629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  A131280 (a (n - 1)).toNat

end

end A389158.P1281505089966577629

namespace A389158

/-- `A131280(a(n-1))` -/
def P1281505089966577629.Spec : Prop :=
  ∀ n, P1281505089966577629.a n = A389158 n

end A389158

/-!
# A389159: Maximal number of complex spherical realizations among all minimally rigid graphs on n vertices.

The programs for A389159, there is no canonical definition to state claims against.
-/

/-! ## A389159.P11855447651867027593

`A010554(3+3^n)`
-/

namespace A389159.P11855447651867027593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010554 (3 + 3 ^ n)

end

end A389159.P11855447651867027593

/-! ## A389159.P3422712934308036979

`A395768(A305898(n!))`
-/

namespace A389159.P3422712934308036979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395768 (A305898 (Nat.factorial n)).toNat

end

end A389159.P3422712934308036979

/-! ## A389159.P9231902934745377337

`∏[A354582(A001595(n))]`
-/

namespace A389159.P9231902934745377337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354582 (A001595 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A389159.P9231902934745377337

/-! ## A389159.P9797277701690816675

`A070556(4*A003239(n))`
-/

namespace A389159.P9797277701690816675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070556 (4 * A003239 n).toNat

end

end A389159.P9797277701690816675

/-! ## A389159.P9637002882854202830

`A052126(∏[A101296(n+1)])`
-/

namespace A389159.P9637002882854202830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A389159.P9637002882854202830

/-!
# A389160: a(n) = A350388(A228058(n)), where A350388(x) is the largest unitary divisor of x that is a square, and A228058 gives the numbers satisfying Euler's condition for odd perfect numbers.

The programs for A389160, there is no canonical definition to state claims against.
-/

/-! ## A389160.P10828819897831829562

`A228058(n+1)/A389161(n+1)`
-/

namespace A389160.P10828819897831829562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A389161 (n + 1) : ℚ)

end

end A389160.P10828819897831829562

/-! ## A389160.P6140452436842775829

`A350388(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389160.P6140452436842775829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350388 (A228058 (n + 1)).toNat

end

end A389160.P6140452436842775829

/-! ## A389160.P7937433619031410419

`(A325379(n+1)+A325377(n+1))/A389161(n+1)`
-/

namespace A389160.P7937433619031410419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325379 (n + 1) + A325377 (n + 1) : ℚ) / (A389161 (n + 1) : ℚ)

end

end A389160.P7937433619031410419

/-! ## A389160.P17593288573208288460

`(A389206(n+1)-A389207(n+1))/A389161(n+1)`
-/

namespace A389160.P17593288573208288460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389206 (n + 1) - A389207 (n + 1) : ℚ) / (A389161 (n + 1) : ℚ)

end

end A389160.P17593288573208288460

/-! ## A389160.P12276501340239121695

`A057637(A389200(n+1))`
-/

namespace A389160.P12276501340239121695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057637 (A389200 (n + 1)).toNat

end

end A389160.P12276501340239121695

/-! ## A389160.P5400813245587523909

`A057521(A228058(1+n))`
-/

namespace A389160.P5400813245587523909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A228058 (1 + n)).toNat

end

end A389160.P5400813245587523909

/-!
# A389161: a(n) = A350389(A228058(n)), where A350389(x) is the largest unitary divisor of x that is an exponentially odd number, and A228058 gives the numbers satisfying Euler's condition for odd perfect numbers.

The programs for A389161, there is no canonical definition to state claims against.
-/

/-! ## A389161.P4624294122994631717

`A228058(n+1)/A389160(n+1)`
-/

namespace A389161.P4624294122994631717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A389160 (n + 1) : ℚ)

end

end A389161.P4624294122994631717

/-! ## A389161.P10446003666195733966

`A350389(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389161.P10446003666195733966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (A228058 (n + 1)).toNat

end

end A389161.P10446003666195733966

/-! ## A389161.P688989320473221005

`A388997(n+1)/A389160(n+1)*A389167(n+1)`
-/

namespace A389161.P688989320473221005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388997 (n + 1) : ℚ) / (A389160 (n + 1) : ℚ) * (A389167 (n + 1) : ℚ)

end

end A389161.P688989320473221005

/-! ## A389161.P10152938183526818555

`A007913(4*A228058(n+1))`
-/

namespace A389161.P10152938183526818555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (4 * A228058 (n + 1)).toNat

end

end A389161.P10152938183526818555

/-! ## A389161.P7980018675139424714

`A055231(A389206(n+1)-A389207(n+1))`
-/

namespace A389161.P7980018675139424714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (A389206 (n + 1) - A389207 (n + 1)).toNat

end

end A389161.P7980018675139424714

/-! ## A389161.P7617706010244463186

`A389096(n+1)-A325319(n+1)-A326127(A228058(n+1))`
-/

namespace A389161.P7617706010244463186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389096 (n + 1) - A325319 (n + 1) - A326127 (A228058 (n + 1)).toNat

end

end A389161.P7617706010244463186

/-! ## A389161.P10675035063162331784

`A001065(A228058(n+1))-A389207(n+1)`
-/

namespace A389161.P10675035063162331784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A228058 (n + 1)).toNat - A389207 (n + 1)

end

end A389161.P10675035063162331784

/-!
# A389162: a(n) = A034448(n) - A048250(n), where A034448 is the sum of unitary divisors and A048250 is the sum of squarefree divisors.

The programs for A389162, the canonical program `A389162.P5482749429256733056` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389162 has offset 1).

The definition of A389162 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A034448(n+1)-A048250(n+1)` (program `A389162.P5482749429256733056`, by `A389162.P5482749429256733056.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389162.P5482749429256733056

`A034448(n+1)-A048250(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A389162

/-- `A034448(n+1)-A048250(n+1)` -/
def P5482749429256733056.Spec : Prop :=
  ∀ n, P5482749429256733056.a n = A389162 (n + 1)

theorem P5482749429256733056.correct : P5482749429256733056.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel]

end A389162

/-! ## A389162.P4681209820577662215

`A034448(n+1)-∏{p}[1+n, 1+#]`
-/

namespace A389162.P4681209820577662215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n), (1 + p) : ℕ) : ℤ)

end

end A389162.P4681209820577662215

namespace A389162

/-- `A034448(n+1)-∏{p}[1+n, 1+#]` -/
def P4681209820577662215.Spec : Prop :=
  ∀ n, P4681209820577662215.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4681209820577662215.correct : P4681209820577662215.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P4681209820577662215.f1, A389162.P4681209820577662215.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P10736960879601696769

`A345451(1+n)+1-∏{p}[1+n, #+1]`
-/

namespace A389162.P10736960879601696769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345451 (1 + n) + 1 - ((∏ p ∈ Nat.primeFactors (f1 n), (p + 1) : ℕ) : ℤ)

end

end A389162.P10736960879601696769

namespace A389162

/-- `A345451(1+n)+1-∏{p}[1+n, #+1]` -/
def P10736960879601696769.Spec : Prop :=
  ∀ n, P10736960879601696769.a n = A389162 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10736960879601696769.correct : P10736960879601696769.Spec := by
  sequence_tactic Tactics.window7_closers_references [A389162] [A389162.P10736960879601696769.f1, A389162.P10736960879601696769.a, A389162.P5482749429256733056.a] [A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A345451, A345451.P7254326500789221208.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a]

end A389162

/-! ## A389162.P10234088878526343675

`n+1+A034460(n+1)-∏{p}[1+n, #+1]`
-/

namespace A389162.P10234088878526343675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A034460 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n), (p + 1) : ℕ) : ℤ)

end

end A389162.P10234088878526343675

namespace A389162

/-- `n+1+A034460(n+1)-∏{p}[1+n, #+1]` -/
def P10234088878526343675.Spec : Prop :=
  ∀ n, P10234088878526343675.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10234088878526343675.correct : P10234088878526343675.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P10234088878526343675.f1, A389162.P10234088878526343675.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A034460, A034460.P1958235575820581513.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P8555603916986745617

`A129468(n+1)+2*(n+1)-∏{p}[1+n, #+1]`
-/

namespace A389162.P8555603916986745617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129468 (n + 1) + (2 * (n + 1) : ℤ) - ((∏ p ∈ Nat.primeFactors (f1 n), (p + 1) : ℕ) : ℤ)

end

end A389162.P8555603916986745617

namespace A389162

/-- `A129468(n+1)+2*(n+1)-∏{p}[1+n, #+1]` -/
def P8555603916986745617.Spec : Prop :=
  ∀ n, P8555603916986745617.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8555603916986745617.correct : P8555603916986745617.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P8555603916986745617.f1, A389162.P8555603916986745617.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A129468, A129468.P11362039589036067826.a, A034460, A034460.P1958235575820581513.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P5825339624902906479

`∑{d}[n+1, #]-∏{p}[1+n, #+1]-A048146(n+1)`
-/

namespace A389162.P5825339624902906479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℤ) - A048146 (n + 1)

end

end A389162.P5825339624902906479

namespace A389162

/-- `∑{d}[n+1, #]-∏{p}[1+n, #+1]-A048146(n+1)` -/
def P5825339624902906479.Spec : Prop :=
  ∀ n, P5825339624902906479.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5825339624902906479.correct : P5825339624902906479.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P5825339624902906479.f1, A389162.P5825339624902906479.f2, A389162.P5825339624902906479.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P9885514891061274117

`A162296(n+1)-A048146(n+1)`
-/

namespace A389162.P9885514891061274117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (n + 1) - A048146 (n + 1)

end

end A389162.P9885514891061274117

namespace A389162

/-- `A162296(n+1)-A048146(n+1)` -/
def P9885514891061274117.Spec : Prop :=
  ∀ n, P9885514891061274117.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9885514891061274117.correct : P9885514891061274117.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P9885514891061274117.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P10543381590770618939

`A034460(n+1)-A325313(n+1)`
-/

namespace A389162.P10543381590770618939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034460 (n + 1) - A325313 (n + 1)

end

end A389162.P10543381590770618939

namespace A389162

/-- `A034460(n+1)-A325313(n+1)` -/
def P10543381590770618939.Spec : Prop :=
  ∀ n, P10543381590770618939.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10543381590770618939.correct : P10543381590770618939.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P10543381590770618939.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A034460, A034460.P1958235575820581513.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A325313, A325313.P16190563631669618661.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P10596183247705452879

`A325814(n+1)-A325314(n+1)`
-/

namespace A389162.P10596183247705452879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325814 (n + 1) - A325314 (n + 1)

end

end A389162.P10596183247705452879

namespace A389162

/-- `A325814(n+1)-A325314(n+1)` -/
def P10596183247705452879.Spec : Prop :=
  ∀ n, P10596183247705452879.a n = A389162 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10596183247705452879.correct : P10596183247705452879.Spec := by
  intro n
  simp only [A389162, Nat.add_sub_cancel, A389162.P10596183247705452879.a, A389162.P5482749429256733056.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A325314, A325314.P1683321656325189174.a, A325814, A325814.P16316630090321165520.a, A048146, A048146.P9985884013456677192.a, A162296, A162296.P12828981685556826858.f1, A162296.P12828981685556826858.f2, A162296.P12828981685556826858.a, A254503, A254503.P16877197465467938331.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389162

/-! ## A389162.P16232199589760416326

`A389204(n+1)-A388994(n+1)`
-/

namespace A389162.P16232199589760416326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389204 (n + 1) - A388994 (n + 1)

end

end A389162.P16232199589760416326

namespace A389162

/-- `A389204(n+1)-A388994(n+1)` -/
def P16232199589760416326.Spec : Prop :=
  ∀ n, P16232199589760416326.a n = A389162 (n + 1)

end A389162

/-! ## A389162.P9509684819476585811

`A402184(n+1)-A395435(n+1)`
-/

namespace A389162.P9509684819476585811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402184 (n + 1) - A395435 (n + 1)

end

end A389162.P9509684819476585811

namespace A389162

/-- `A402184(n+1)-A395435(n+1)` -/
def P9509684819476585811.Spec : Prop :=
  ∀ n, P9509684819476585811.a n = A389162 (n + 1)

end A389162

/-! ## A389162.P18346216344427156661

`A034448(n+1)-A000203(A007947(n+1))`
-/

namespace A389162.P18346216344427156661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A000203 (A007947 (n + 1)).toNat

end

end A389162.P18346216344427156661

namespace A389162

/-- `A034448(n+1)-A000203(A007947(n+1))` -/
def P18346216344427156661.Spec : Prop :=
  ∀ n, P18346216344427156661.a n = A389162 (n + 1)

end A389162

/-! ## A389162.P8310456407165754294

`A034448(n+1)-A323159(n+1)*A389075(n+1)`
-/

namespace A389162.P8310456407165754294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A323159 (n + 1) * A389075 (n + 1)

end

end A389162.P8310456407165754294

namespace A389162

/-- `A034448(n+1)-A323159(n+1)*A389075(n+1)` -/
def P8310456407165754294.Spec : Prop :=
  ∀ n, P8310456407165754294.a n = A389162 (n + 1)

end A389162

/-! ## A389162.P4816832728315700047

`(A389074(n+1)-A389075(n+1))*A323159(n+1)`
-/

namespace A389162.P4816832728315700047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A389074 (n + 1) - A389075 (n + 1)) * A323159 (n + 1)

end

end A389162.P4816832728315700047

namespace A389162

/-- `(A389074(n+1)-A389075(n+1))*A323159(n+1)` -/
def P4816832728315700047.Spec : Prop :=
  ∀ n, P4816832728315700047.a n = A389162 (n + 1)

end A389162

/-!
# A389163: a(n) = A325973(A228058(n)), where A325973 is the arithmetic mean of {sum of unitary divisors} and {sum of squarefree divisors} and A228058 gives the numbers satisfying Euler's condition for odd perfect numbers.

The programs for A389163, there is no canonical definition to state claims against.
-/

/-! ## A389163.P17550063345932230761

`A325973(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389163.P17550063345932230761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325973 (A228058 (n + 1)).toNat

end

end A389163.P17550063345932230761

/-! ## A389163.P6919170381571992815

`A389217(n+1)+A228058(n+1)`
-/

namespace A389163.P6919170381571992815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + A228058 (n + 1)

end

end A389163.P6919170381571992815

/-! ## A389163.P2768754314983000480

`A389218(n+1)+A325377(n+1)`
-/

namespace A389163.P2768754314983000480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389218 (n + 1) + A325377 (n + 1)

end

end A389163.P2768754314983000480

/-! ## A389163.P4208758046239528726

`A389217(n+1)+A325379(n+1)+A325377(n+1)`
-/

namespace A389163.P4208758046239528726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + (A325379 (n + 1) + A325377 (n + 1))

end

end A389163.P4208758046239528726

/-! ## A389163.P7610148520373215196

`A389217(n+1)+A389164(n+1)+A325319(n+1)`
-/

namespace A389163.P7610148520373215196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + (A389164 (n + 1) + A325319 (n + 1))

end

end A389163.P7610148520373215196

/-! ## A389163.P4483396203707260660

`A389217(n+1)+A389203(n+1)-A325377(n+1)`
-/

namespace A389163.P4483396203707260660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + (A389203 (n + 1) - A325377 (n + 1))

end

end A389163.P4483396203707260660

/-! ## A389163.P2408621047083404544

`A389217(n+1)+∪[A351574(n+1), A386429(n+1)]`
-/

namespace A389163.P2408621047083404544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386429 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A389163.P2408621047083404544

/-! ## A389163.P1976707120424102927

`A389217(n+1)+∩[A191218(n+1), A360769(n+1)]`
-/

namespace A389163.P1976707120424102927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360769 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A389163.P1976707120424102927

/-!
# A389164: Sum of the squarefree divisors of the numbers satisfying Euler's condition for odd perfect numbers: a(n) = A048250(A228058(n)).

The programs for A389164, there is no canonical definition to state claims against.
-/

/-! ## A389164.P12174241593643755593

`A389096(n+1)-A325378(n+1)`
-/

namespace A389164.P12174241593643755593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389096 (n + 1) - A325378 (n + 1)

end

end A389164.P12174241593643755593

/-! ## A389164.P12298369242302575240

`A389203(n+1)-A389096(n+1)`
-/

namespace A389164.P12298369242302575240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389203 (n + 1) - A389096 (n + 1)

end

end A389164.P12298369242302575240

/-! ## A389164.P14595628969014509849

`A000203(A389167(n+1))`
-/

namespace A389164.P14595628969014509849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A389167 (n + 1)).toNat

end

end A389164.P14595628969014509849

/-! ## A389164.P15134725065887172007

`A048250(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389164.P15134725065887172007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (A228058 (n + 1)).toNat

end

end A389164.P15134725065887172007

/-! ## A389164.P14749540452895536083

`∑{d}[A389167(n+1), #]`
-/

namespace A389164.P14749540452895536083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389167 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A389164.P14749540452895536083

/-! ## A389164.P14911878673149982074

`A228058(n+1)-A325319(n+1)`
-/

namespace A389164.P14911878673149982074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) - A325319 (n + 1)

end

end A389164.P14911878673149982074

/-! ## A389164.P15290228065716635391

`A325377(n+1)-A325320(n+1)`
-/

namespace A389164.P15290228065716635391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325377 (n + 1) - A325320 (n + 1)

end

end A389164.P15290228065716635391

/-! ## A389164.P9679275877129907866

`A228058(n+1)+A325320(n+1)-A325378(n+1)`
-/

namespace A389164.P9679275877129907866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) + (A325320 (n + 1) - A325378 (n + 1))

end

end A389164.P9679275877129907866

/-! ## A389164.P8624108257740283995

`A228058(n+1)-(A325379(n+1)+A325320(n+1))`
-/

namespace A389164.P8624108257740283995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) - (A325379 (n + 1) + A325320 (n + 1))

end

end A389164.P8624108257740283995

/-! ## A389164.P12275990187156968487

`A389203(n+1)-(A325320(n+1)+A228058(n+1))`
-/

namespace A389164.P12275990187156968487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389203 (n + 1) - (A325320 (n + 1) + A228058 (n + 1))

end

end A389164.P12275990187156968487

/-! ## A389164.P17903456309991145305

`A389096(n+1)-(A325320(n+1)+A325319(n+1))`
-/

namespace A389164.P17903456309991145305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389096 (n + 1) - (A325320 (n + 1) + A325319 (n + 1))

end

end A389164.P17903456309991145305

/-! ## A389164.P1695899319333187493

`A389198(n+1)-(A325823(n+1)+A325319(n+1))`
-/

namespace A389164.P1695899319333187493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389198 (n + 1) - (A325823 (n + 1) + A325319 (n + 1))

end

end A389164.P1695899319333187493

/-! ## A389164.P7256767951585641371

`A389163(n+1)-(A389217(n+1)+A325319(n+1))`
-/

namespace A389164.P7256767951585641371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389163 (n + 1) - (A389217 (n + 1) + A325319 (n + 1))

end

end A389164.P7256767951585641371

/-! ## A389164.P16425378621168755011

`A389206(n+1)-(A389208(n+1)+A325320(n+1))`
-/

namespace A389164.P16425378621168755011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389206 (n + 1) - (A389208 (n + 1) + A325320 (n + 1))

end

end A389164.P16425378621168755011

/-! ## A389164.P6736350517933375329

`A389217(n+1)+A389163(n+1)-A325823(n+1)`
-/

namespace A389164.P6736350517933375329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389217 (n + 1) + A389163 (n + 1) - A325823 (n + 1)

end

end A389164.P6736350517933375329

/-! ## A389164.P18113988059241776662

`A389163(n+1)+A389218(n+1)-A325824(n+1)`
-/

namespace A389164.P18113988059241776662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389163 (n + 1) + (A389218 (n + 1) - A325824 (n + 1))

end

end A389164.P18113988059241776662

/-! ## A389164.P474159949108801861

`A000203(A228058(n+1))-A389096(n+1)`
-/

namespace A389164.P474159949108801861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A228058 (n + 1)).toNat - A389096 (n + 1)

end

end A389164.P474159949108801861

/-! ## A389164.P16949952503230566673

`A388994(A389167(2*n+1-n))`
-/

namespace A389164.P16949952503230566673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388994 (A389167 (2 * n + 1 - n)).toNat

end

end A389164.P16949952503230566673

/-! ## A389164.P11097944784504509976

`A000113(A389167(n+1))`
-/

namespace A389164.P11097944784504509976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000113 (A389167 (n + 1)).toNat

end

end A389164.P11097944784504509976

/-! ## A389164.P16703109793968129787

`A162296(A228058(n+1))-A325378(n+1)`
-/

namespace A389164.P16703109793968129787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162296 (A228058 (n + 1)).toNat - A325378 (n + 1)

end

end A389164.P16703109793968129787

/-!
# A389165: a(n) is the squarefree part of the numbers satisfying Euler's condition for odd perfect numbers (A228058).

The programs for A389165, there is no canonical definition to state claims against.
-/

/-! ## A389165.P4943051734981940809

`A228058(n+1)-A389208(n+1)`
-/

namespace A389165.P4943051734981940809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) - A389208 (n + 1)

end

end A389165.P4943051734981940809

/-! ## A389165.P4065410883370590435

`A325377(n+1)-A389207(n+1)`
-/

namespace A389165.P4065410883370590435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325377 (n + 1) - A389207 (n + 1)

end

end A389165.P4065410883370590435

/-! ## A389165.P1589634186630827905

`A389203(n+1)-A389206(n+1)`
-/

namespace A389165.P1589634186630827905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389203 (n + 1) - A389206 (n + 1)

end

end A389165.P1589634186630827905

/-! ## A389165.P14076100609362587187

`A228058(n+1)/A389166(n+1)`
-/

namespace A389165.P14076100609362587187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A389166 (n + 1) : ℚ)

end

end A389165.P14076100609362587187

/-! ## A389165.P1799245157496904828

`gcd(A389167(n+1), A389208(n+1))`
-/

namespace A389165.P1799245157496904828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A389167 (n + 1)) (A389208 (n + 1))

end

end A389165.P1799245157496904828

/-! ## A389165.P742524556222407047

`A325377(n+1)+A228058(n+1)-A389206(n+1)`
-/

namespace A389165.P742524556222407047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325377 (n + 1) + A228058 (n + 1) - A389206 (n + 1)

end

end A389165.P742524556222407047

/-! ## A389165.P17654758074638388132

`A228058(n+1)-(A389207(n+1)+A325379(n+1))`
-/

namespace A389165.P17654758074638388132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) - (A389207 (n + 1) + A325379 (n + 1))

end

end A389165.P17654758074638388132

/-! ## A389165.P14715575296147131887

`A325379(n+1)+A325377(n+1)-A389208(n+1)`
-/

namespace A389165.P14715575296147131887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325379 (n + 1) + A325377 (n + 1) - A389208 (n + 1)

end

end A389165.P14715575296147131887

/-! ## A389165.P14193384122928016291

`A389203(n+1)-(A389208(n+1)+A325377(n+1))`
-/

namespace A389165.P14193384122928016291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389203 (n + 1) - (A389208 (n + 1) + A325377 (n + 1))

end

end A389165.P14193384122928016291

/-! ## A389165.P7159244324061748117

`A389164(n+1)+A389096(n+1)-A389206(n+1)`
-/

namespace A389165.P7159244324061748117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389164 (n + 1) + A389096 (n + 1) - A389206 (n + 1)

end

end A389165.P7159244324061748117

/-! ## A389165.P2681297105674205598

`A389206(n+1)-(A389208(n+1)+A389207(n+1))`
-/

namespace A389165.P2681297105674205598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389206 (n + 1) - (A389208 (n + 1) + A389207 (n + 1))

end

end A389165.P2681297105674205598

/-! ## A389165.P11663705315601143555

`A007913(A228058(1+n))`
-/

namespace A389165.P11663705315601143555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A228058 (1 + n)).toNat

end

end A389165.P11663705315601143555

/-!
# A389166: a(n) is the largest square dividing the numbers satisfying Euler's condition for odd perfect numbers (A228058).

The programs for A389166, there is no canonical definition to state claims against.
-/

/-! ## A389166.P13243199919968781685

`A228058(n+1)/A389165(n+1)`
-/

namespace A389166.P13243199919968781685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A389165 (n + 1) : ℚ)

end

end A389166.P13243199919968781685

/-! ## A389166.P5270377036250407891

`(A325379(n+1)+A325377(n+1))/A389165(n+1)`
-/

namespace A389166.P5270377036250407891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325379 (n + 1) + A325377 (n + 1) : ℚ) / (A389165 (n + 1) : ℚ)

end

end A389166.P5270377036250407891

/-! ## A389166.P6542343914251374311

`(A389208(n+1)+A389165(n+1))/A389165(n+1)`
-/

namespace A389166.P6542343914251374311
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389208 (n + 1) + A389165 (n + 1) : ℚ) / (A389165 (n + 1) : ℚ)

end

end A389166.P6542343914251374311

/-! ## A389166.P3719384149486924690

`A228058(n+1)/(A228058(n+1)-A389208(n+1))`
-/

namespace A389166.P3719384149486924690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A228058 (n + 1) - A389208 (n + 1) : ℚ)

end

end A389166.P3719384149486924690

/-! ## A389166.P11334272544469229776

`A228058(n+1)/(A389203(n+1)-A389206(n+1))`
-/

namespace A389166.P11334272544469229776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A389203 (n + 1) - A389206 (n + 1) : ℚ)

end

end A389166.P11334272544469229776

/-! ## A389166.P15921379184764014338

`(A389206(n+1)-A389207(n+1))/A389165(n+1)`
-/

namespace A389166.P15921379184764014338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389206 (n + 1) - A389207 (n + 1) : ℚ) / (A389165 (n + 1) : ℚ)

end

end A389166.P15921379184764014338

/-! ## A389166.P17066531387445514662

`A388997(n+1)/A389165(n+1)*A389167(n+1)`
-/

namespace A389166.P17066531387445514662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388997 (n + 1) : ℚ) / (A389165 (n + 1) : ℚ) * (A389167 (n + 1) : ℚ)

end

end A389166.P17066531387445514662

/-! ## A389166.P4756098599917304968

`A008833(A228058(1+n))`
-/

namespace A389166.P4756098599917304968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A228058 (1 + n)).toNat

end

end A389166.P4756098599917304968

/-! ## A389166.P13386103286720912344

`A336642(A389208(n+1)+A389165(n+1))+1`
-/

namespace A389166.P13386103286720912344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336642 (A389208 (n + 1) + A389165 (n + 1)).toNat + 1

end

end A389166.P13386103286720912344

/-! ## A389166.P5525341813405044840

`A336642(A389203(n+1)-A325377(n+1))+1`
-/

namespace A389166.P5525341813405044840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336642 (A389203 (n + 1) - A325377 (n + 1)).toNat + 1

end

end A389166.P5525341813405044840

/-!
# A389167: Largest squarefree number dividing the numbers satisfying Euler's condition for odd perfect numbers: a(n) = A007947(A228058(n)).

The programs for A389167, there is no canonical definition to state claims against.
-/

/-! ## A389167.P3986195266541036320

`A228058(n+1)/A388997(n+1)`
-/

namespace A389167.P3986195266541036320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228058 (n + 1) : ℚ) / (A388997 (n + 1) : ℚ)

end

end A389167.P3986195266541036320

/-! ## A389167.P16485435406043909693

`A007947(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389167.P16485435406043909693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A228058 (n + 1)).toNat

end

end A389167.P16485435406043909693

/-! ## A389167.P7362762239617921432

`∏{p}[A228058(1+n), #]`
-/

namespace A389167.P7362762239617921432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A389167.P7362762239617921432

/-! ## A389167.P18349347886535349011

`∏{p}[A325379(n+1)+A325377(n+1), #]`
-/

namespace A389167.P18349347886535349011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325379 (n + 1) + A325377 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A389167.P18349347886535349011

/-! ## A389167.P11437597780700371484

`∏{p}[A389164(n+1)+A325319(n+1), #]`
-/

namespace A389167.P11437597780700371484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389164 (n + 1) + A325319 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A389167.P11437597780700371484

/-! ## A389167.P6378197096320926552

`A389165(n+1)/A388997(n+1)*A389166(n+1)`
-/

namespace A389167.P6378197096320926552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389165 (n + 1) : ℚ) / (A388997 (n + 1) : ℚ) * (A389166 (n + 1) : ℚ)

end

end A389167.P6378197096320926552

/-! ## A389167.P6500995293517383581

`A005730(A228058(n+1))`
-/

namespace A389167.P6500995293517383581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005730 (A228058 (n + 1)).toNat

end

end A389167.P6500995293517383581

/-!
# A389168: Square array A(n,k) = A388978(A388981(n, k)), read by descending antidiagonals.

The programs for A389168, there is no canonical definition to state claims against.
-/

/-! ## A389168.P16372405149919231100

`A388978(A388981(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389168.P16372405149919231100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388978 (A388981 (n + 1)).toNat

end

end A389168.P16372405149919231100

/-! ## A389168.P9350138822580406207

`A388978(A388981(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389168.P9350138822580406207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388978 (A388981 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A389168.P9350138822580406207

/-! ## A389168.P12995505311451731857

`A388978(A388981(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389168.P12995505311451731857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388978 (A388981 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A389168.P12995505311451731857

/-!
# A389169: Square array A(n,k) = A388979(A388981(n, k)), read by descending antidiagonals.

The programs for A389169, there is no canonical definition to state claims against.
-/

/-! ## A389169.P6939808752835754924

`A388979(A388981(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389169.P6939808752835754924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388979 (A388981 (n + 1)).toNat

end

end A389169.P6939808752835754924

/-! ## A389169.P2334592223133106661

`A388979(A388981(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389169.P2334592223133106661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388979 (A388981 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A389169.P2334592223133106661

/-! ## A389169.P11738914125880441278

`A388979(A388981(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389169.P11738914125880441278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388979 (A388981 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A389169.P11738914125880441278

/-!
# A389170: a(n) = A057723(n) - A048146(n), where A048146 is sum of non-unitary divisors and A057723 is sum of positive divisors of n that are divisible by every prime that divides n.

The programs for A389170, the canonical program `A389170.P11666675562721126669` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389170 has offset 1).

The definition of A389170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389170.P11744386937725447009

`n+1-A389171(n+1)`
-/

namespace A389170.P11744386937725447009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A389171 (n + 1)

end

end A389170.P11744386937725447009

namespace A389170

/-- `n+1-A389171(n+1)` -/
def P11744386937725447009.Spec : Prop :=
  ∀ n, P11744386937725447009.a n = A389170 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11744386937725447009.correct : P11744386937725447009.Spec := by
  intro n
  simp only [A389170, Nat.add_sub_cancel, A389170.P11744386937725447009.a, A389170.P11666675562721126669.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A389171, A389171.P8921738463794581484.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389170

/-! ## A389170.P11666675562721126669

`A057723(n+1)-A048146(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A389170

/-- `A057723(n+1)-A048146(n+1)` -/
def P11666675562721126669.Spec : Prop :=
  ∀ n, P11666675562721126669.a n = A389170 (n + 1)

theorem P11666675562721126669.correct : P11666675562721126669.Spec := by
  intro n
  simp only [A389170, Nat.add_sub_cancel]

end A389170

/-! ## A389170.P4588068797395728934

`∑{d}[(n+1)/∏{p}[n+1, #], (n+1)/#]-A048146(n+1)`
-/

namespace A389170.P4588068797395728934
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, (n + 1 : ℚ) / (d : ℚ) - (A048146 (n + 1) : ℚ)

end

end A389170.P4588068797395728934

namespace A389170

/-- `∑{d}[(n+1)/∏{p}[n+1, #], (n+1)/#]-A048146(n+1)` -/
def P4588068797395728934.Spec : Prop :=
  ∀ n, P4588068797395728934.a n = (A389170 (n + 1) : ℚ)

end A389170

/-! ## A389170.P12465950226466041403

`A034448(n+1)-(∑{d}[n+1, #]-∑{d}[(n+1)/∏{p}[n+1, #], (n+1)/#])`
-/

namespace A389170.P12465950226466041403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) : ℚ) - (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) - ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f2 n)).natAbs, (n + 1 : ℚ) / (d : ℚ))

end

end A389170.P12465950226466041403

namespace A389170

/-- `A034448(n+1)-(∑{d}[n+1, #]-∑{d}[(n+1)/∏{p}[n+1, #], (n+1)/#])` -/
def P12465950226466041403.Spec : Prop :=
  ∀ n, P12465950226466041403.a n = (A389170 (n + 1) : ℚ)

end A389170

/-! ## A389170.P11519888612091638100

`A336564(n+1)+A034460(n+1)`
-/

namespace A389170.P11519888612091638100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336564 (n + 1) + A034460 (n + 1)

end

end A389170.P11519888612091638100

namespace A389170

/-- `A336564(n+1)+A034460(n+1)` -/
def P11519888612091638100.Spec : Prop :=
  ∀ n, P11519888612091638100.a n = A389170 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11519888612091638100.correct : P11519888612091638100.Spec := by
  intro n
  simp only [A389170, Nat.add_sub_cancel, A389170.P11519888612091638100.a, A389170.P11666675562721126669.a, A034460, A034460.P1958235575820581513.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A336564, A336564.P7523591857433776956.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A308135, A308135.P17632068956087446165.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389170

/-! ## A389170.P1484543150921257071

`A336563(n+1)+A325814(n+1)`
-/

namespace A389170.P1484543150921257071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336563 (n + 1) + A325814 (n + 1)

end

end A389170.P1484543150921257071

namespace A389170

/-- `A336563(n+1)+A325814(n+1)` -/
def P1484543150921257071.Spec : Prop :=
  ∀ n, P1484543150921257071.a n = A389170 (n + 1)

end A389170

/-! ## A389170.P6480845434679086331

`A034448(n+1)-A308135(n+1)`
-/

namespace A389170.P6480845434679086331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A308135 (n + 1)

end

end A389170.P6480845434679086331

namespace A389170

/-- `A034448(n+1)-A308135(n+1)` -/
def P6480845434679086331.Spec : Prop :=
  ∀ n, P6480845434679086331.a n = A389170 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6480845434679086331.correct : P6480845434679086331.Spec := by
  intro n
  simp only [A389170, Nat.add_sub_cancel, A389170.P6480845434679086331.a, A389170.P11666675562721126669.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A308135, A308135.P17632068956087446165.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389170

/-!
# A389171: a(n) = n + A048146(n) - A057723(n), where A048146 is sum of non-unitary divisors and A057723 is sum of positive divisors of n that are divisible by every prime that divides n.

The programs for A389171, the canonical program `A389171.P8921738463794581484` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389171 has offset 1).

The definition of A389171 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389171.P12167348751121344528

`n+1-A389170(n+1)`
-/

namespace A389171.P12167348751121344528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A389170 (n + 1)

end

end A389171.P12167348751121344528

namespace A389171

/-- `n+1-A389170(n+1)` -/
def P12167348751121344528.Spec : Prop :=
  ∀ n, P12167348751121344528.a n = A389171 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12167348751121344528.correct : P12167348751121344528.Spec := by
  intro n
  simp only [A389171, Nat.add_sub_cancel, A389171.P12167348751121344528.a, A389171.P8921738463794581484.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A389170, A389170.P11666675562721126669.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389171

/-! ## A389171.P8921738463794581484

`n+1+A048146(n+1)-A057723(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A389171

/-- `n+1+A048146(n+1)-A057723(n+1)` -/
def P8921738463794581484.Spec : Prop :=
  ∀ n, P8921738463794581484.a n = A389171 (n + 1)

theorem P8921738463794581484.correct : P8921738463794581484.Spec := by
  intro n
  simp only [A389171, Nat.add_sub_cancel]

end A389171

/-! ## A389171.P214666749736316721

`1-A389170(n+1)+n`
-/

namespace A389171.P214666749736316721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A389170 (n + 1) + (n : ℤ)

end

end A389171.P214666749736316721

namespace A389171

/-- `1-A389170(n+1)+n` -/
def P214666749736316721.Spec : Prop :=
  ∀ n, P214666749736316721.a n = A389171 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P214666749736316721.correct : P214666749736316721.Spec := by
  intro n
  simp only [A389171, Nat.add_sub_cancel, A389171.P214666749736316721.a, A389171.P8921738463794581484.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A389170, A389170.P11666675562721126669.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389171

/-! ## A389171.P11534369058933882448

`A048146(n+1)-(∑{d}[(n+1)/∏{p}[n+1, #], #]*∏{p}[n+1, #]-(n+1))`
-/

namespace A389171.P11534369058933882448
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (n + 1) - ((((∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d) * (∏ p ∈ Nat.primeFactors (f3 n), p) : ℕ) : ℤ) - (n + 1 : ℤ))

end

end A389171.P11534369058933882448

namespace A389171

/-- `A048146(n+1)-(∑{d}[(n+1)/∏{p}[n+1, #], #]*∏{p}[n+1, #]-(n+1))` -/
def P11534369058933882448.Spec : Prop :=
  ∀ n, P11534369058933882448.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P12491784071691826404

`A308135(n+1)-A034460(n+1)`
-/

namespace A389171.P12491784071691826404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308135 (n + 1) - A034460 (n + 1)

end

end A389171.P12491784071691826404

namespace A389171

/-- `A308135(n+1)-A034460(n+1)` -/
def P12491784071691826404.Spec : Prop :=
  ∀ n, P12491784071691826404.a n = A389171 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12491784071691826404.correct : P12491784071691826404.Spec := by
  intro n
  simp only [A389171, Nat.add_sub_cancel, A389171.P12491784071691826404.a, A389171.P8921738463794581484.a, A034460, A034460.P1958235575820581513.a, A048146, A048146.P9985884013456677192.a, A057723, A057723.P9092718560045484766.a, A308135, A308135.P17632068956087446165.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A389171

/-! ## A389171.P12465429733194804431

`A048146(n+1)-A336563(n+1)`
-/

namespace A389171.P12465429733194804431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (n + 1) - A336563 (n + 1)

end

end A389171.P12465429733194804431

namespace A389171

/-- `A048146(n+1)-A336563(n+1)` -/
def P12465429733194804431.Spec : Prop :=
  ∀ n, P12465429733194804431.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P2529981157373562022

`∑{d}[1+n, A348513(#)]-A336563(n+1)`
-/

namespace A389171.P2529981157373562022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A348513 d - A336563 (n + 1)

end

end A389171.P2529981157373562022

namespace A389171

/-- `∑{d}[1+n, A348513(#)]-A336563(n+1)` -/
def P2529981157373562022.Spec : Prop :=
  ∀ n, P2529981157373562022.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P17952269068877189387

`1-A325814(n+1)+n-A336563(n+1)`
-/

namespace A389171.P17952269068877189387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A325814 (n + 1) + (n : ℤ) - A336563 (n + 1)

end

end A389171.P17952269068877189387

namespace A389171

/-- `1-A325814(n+1)+n-A336563(n+1)` -/
def P17952269068877189387.Spec : Prop :=
  ∀ n, P17952269068877189387.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P3944020887129779911

`A000203(n+1)-A034448(n+1)-A336563(n+1)`
-/

namespace A389171.P3944020887129779911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A034448 (n + 1) - A336563 (n + 1)

end

end A389171.P3944020887129779911

namespace A389171

/-- `A000203(n+1)-A034448(n+1)-A336563(n+1)` -/
def P3944020887129779911.Spec : Prop :=
  ∀ n, P3944020887129779911.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P4108682445586538981

`A173455(n+1)-A063919(n+1)-A336563(n+1)`
-/

namespace A389171.P4108682445586538981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173455 (n + 1) - A063919 (n + 1) - A336563 (n + 1)

end

end A389171.P4108682445586538981

namespace A389171

/-- `A173455(n+1)-A063919(n+1)-A336563(n+1)` -/
def P4108682445586538981.Spec : Prop :=
  ∀ n, P4108682445586538981.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P6156723919649879577

`A395435(n+1)-A034444(n+1)-A336563(n+1)`
-/

namespace A389171.P6156723919649879577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395435 (n + 1) - A034444 (n + 1) - A336563 (n + 1)

end

end A389171.P6156723919649879577

namespace A389171

/-- `A395435(n+1)-A034444(n+1)-A336563(n+1)` -/
def P6156723919649879577.Spec : Prop :=
  ∀ n, P6156723919649879577.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P1421989329172228276

`A048250(n+1)-A389204(n+1)-A336563(n+1)`
-/

namespace A389171.P1421989329172228276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (n + 1) - A389204 (n + 1) - A336563 (n + 1)

end

end A389171.P1421989329172228276

namespace A389171

/-- `A048250(n+1)-A389204(n+1)-A336563(n+1)` -/
def P1421989329172228276.Spec : Prop :=
  ∀ n, P1421989329172228276.a n = A389171 (n + 1)

end A389171

/-! ## A389171.P7393748319044928843

`A060401(n+1)%A389170(n+1)`
-/

namespace A389171.P7393748319044928843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060401 (n + 1)) (A389170 (n + 1))

end

end A389171.P7393748319044928843

namespace A389171

/-- `A060401(n+1)%A389170(n+1)` -/
def P7393748319044928843.Spec : Prop :=
  ∀ n, P7393748319044928843.a n = A389171 (n + 1)

end A389171

/-!
# A389172: a(n) = 2^(n+1) + 4^(n-1) - 1.

The programs for A389172, the canonical program `A389172.P979450038217868466` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389172 has offset 1).

The definition of A389172 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+2)+4^n-1` (program `A389172.P979450038217868466`, by `A389172.P979450038217868466.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389172.P9916475859331186105

`ogf((4-17x+10x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A389172.P9916475859331186105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -17, 10] [1, -7, 14, -8] n

end

end A389172.P9916475859331186105

namespace A389172

/-- `ogf((4-17x+10x^2)/(1-7x+14x^2-8x^3))` -/
def P9916475859331186105.Spec : Prop :=
  ∀ n, P9916475859331186105.a n = A389172 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9916475859331186105.correct : P9916475859331186105.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389172, Nat.add_sub_cancel, A389172.P9916475859331186105.a, A389172.P979450038217868466.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A389172

/-! ## A389172.P979450038217868466

`2^(n+2)+4^n-1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389172

/-- `2^(n+2)+4^n-1` -/
def P979450038217868466.Spec : Prop :=
  ∀ n, P979450038217868466.a n = A389172 (n + 1)

theorem P979450038217868466.correct : P979450038217868466.Spec := by
  intro n
  simp only [A389172, Nat.add_sub_cancel]

end A389172

/-! ## A389172.P17331418627837995763

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=4, a(1)=11, a(2)=31`
-/

namespace A389172.P17331418627837995763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11, 31] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A389172.P17331418627837995763

namespace A389172

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P17331418627837995763.Spec : Prop :=
  ∀ n, P17331418627837995763.a n = A389172 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P17331418627837995763.correct : P17331418627837995763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A389172, Nat.add_sub_cancel, A389172.P17331418627837995763.a, A389172.P979450038217868466.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A389172, Nat.add_sub_cancel, A389172.P17331418627837995763.a, A389172.P979450038217868466.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A389172

/-! ## A389172.P82826397327219985

`(2+∑{#}[n, C(n, #)])²-5`
-/

namespace A389172.P82826397327219985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((2 + ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k) ^ 2 : ℕ) : ℤ) - 5

end

end A389172.P82826397327219985

namespace A389172

/-- `(2+∑{#}[n, C(n, #)])²-5` -/
def P82826397327219985.Spec : Prop :=
  ∀ n, P82826397327219985.a n = A389172 (n + 1)

end A389172

/-! ## A389172.P1563291388558810820

`∑[2*a(n-1)]²-5` with `a(0)=3, a(1)=1`
-/

namespace A389172.P1563291388558810820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 5

end

end A389172.P1563291388558810820

namespace A389172

/-- `∑[2*a(n-1)]²-5` -/
def P1563291388558810820.Spec : Prop :=
  ∀ n, P1563291388558810820.a n = A389172 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1563291388558810820.correct : P1563291388558810820.Spec := by
  sequence_tactic Tactics.keepers_merged [A389172] [A389172.P1563291388558810820.f1, A389172.P1563291388558810820.a, A389172.P979450038217868466.a] []

end A389172

/-! ## A389172.P6918941202695614382

`3-4*(2^n-a(n-1))` with `a(0)=4`
-/

namespace A389172.P6918941202695614382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  3 - 4 * ((2 ^ n : ℤ) - a (n - 1))

end

end A389172.P6918941202695614382

namespace A389172

/-- `3-4*(2^n-a(n-1))` -/
def P6918941202695614382.Spec : Prop :=
  ∀ n, P6918941202695614382.a n = A389172 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6918941202695614382.correct : P6918941202695614382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A389172, Nat.add_sub_cancel, A389172.P6918941202695614382.a, A389172.P979450038217868466.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A389172, Nat.add_sub_cancel, A389172.P6918941202695614382.a, A389172.P979450038217868466.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A389172

/-! ## A389172.P11125827028272619717

`∑[a(n-1)+a(n-1)]²-5` with `a(0)=3, a(1)=1`
-/

namespace A389172.P11125827028272619717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 5

end

end A389172.P11125827028272619717

namespace A389172

/-- `∑[a(n-1)+a(n-1)]²-5` -/
def P11125827028272619717.Spec : Prop :=
  ∀ n, P11125827028272619717.a n = A389172 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11125827028272619717.correct : P11125827028272619717.Spec := by
  sequence_tactic Tactics.offset_window_closers [A389172] [A389172.P11125827028272619717.f1, A389172.P11125827028272619717.a, A389172.P979450038217868466.a] []

end A389172

/-! ## A389172.P3940344330583414052

`abs(xor(-1, A290718(n+1)))`
-/

namespace A389172.P3940344330583414052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (-1) (A290718 (n + 1))|

end

end A389172.P3940344330583414052

namespace A389172

/-- `abs(xor(-1, A290718(n+1)))` -/
def P3940344330583414052.Spec : Prop :=
  ∀ n, P3940344330583414052.a n = A389172 (n + 1)

end A389172

/-! ## A389172.P156255264539000522

`record[A290718(A286626(n))+1]`
-/

namespace A389172.P156255264539000522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290718 (A286626 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389172.P156255264539000522

namespace A389172

/-- `record[A290718(A286626(n))+1]` -/
def P156255264539000522.Spec : Prop :=
  ∀ n, P156255264539000522.a n = A389172 (n + 1)

end A389172

/-! ## A389172.P7506567551750280997

`record[A122803(n)+A052551(n+2)]`
-/

namespace A389172.P7506567551750280997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n + A052551 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389172.P7506567551750280997

namespace A389172

/-- `record[A122803(n)+A052551(n+2)]` -/
def P7506567551750280997.Spec : Prop :=
  ∀ n, P7506567551750280997.a n = A389172 (n + 1)

end A389172

/-! ## A389172.P12911224873648301002

`Δ[A125128(n+1)+A002450(n)]`
-/

namespace A389172.P12911224873648301002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125128 (n + 1) + A002450 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A389172.P12911224873648301002

namespace A389172

/-- `Δ[A125128(n+1)+A002450(n)]` -/
def P12911224873648301002.Spec : Prop :=
  ∀ n, P12911224873648301002.a n = A389172 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12911224873648301002.correct : P12911224873648301002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389172] [A389172.P12911224873648301002.f1, A389172.P12911224873648301002.a, A389172.P979450038217868466.a] [A002450, A002450.P11965591501849022414.a, A125128, A125128.P15302475142462672969.a]

end A389172

/-! ## A389172.P11613638979312552545

`Δ[A002450(n)+A000247(n+2)]`
-/

namespace A389172.P11613638979312552545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 n + A000247 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A389172.P11613638979312552545

namespace A389172

/-- `Δ[A002450(n)+A000247(n+2)]` -/
def P11613638979312552545.Spec : Prop :=
  ∀ n, P11613638979312552545.a n = A389172 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11613638979312552545.correct : P11613638979312552545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389172] [A389172.P11613638979312552545.f1, A389172.P11613638979312552545.a, A389172.P979450038217868466.a] [A000247, A000247.P12692172919708458481.a, A002450, A002450.P11965591501849022414.a]

end A389172

/-!
# A389173: Number of mutual-visibility sets in the n-sun graph.

The programs for A389173, the canonical program `A389173.P9350498967192247457` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389173 has offset 1).

The definition of A389173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389173.P16397216147438860370

`ogf((4-7x+x^2-5x^3+3x^4)/(1-5x+6x^2-2x^3+x^4-x^5))`
-/

namespace A389173.P16397216147438860370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7, 1, -5, 3] [1, -5, 6, -2, 1, -1] n

end

end A389173.P16397216147438860370

namespace A389173

/-- `ogf((4-7x+x^2-5x^3+3x^4)/(1-5x+6x^2-2x^3+x^4-x^5))` -/
def P16397216147438860370.Spec : Prop :=
  ∀ n, P16397216147438860370.a n = A389173 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16397216147438860370.correct : P16397216147438860370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389173, Nat.add_sub_cancel, A389173.P16397216147438860370.a, A389173.P9350498967192247457.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A389173

/-! ## A389173.P9350498967192247457

`5*a(n-1)-6*a(n-2)+2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=4, a(1)=13, a(2)=42, a(3)=135, a(4)=448`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389173

/-- `5*a(n-1)-6*a(n-2)+2*a(n-3)-a(n-4)+a(n-5)` -/
def P9350498967192247457.Spec : Prop :=
  ∀ n, P9350498967192247457.a n = A389173 (n + 1)

theorem P9350498967192247457.correct : P9350498967192247457.Spec := by
  intro n
  simp only [A389173, Nat.add_sub_cancel]

end A389173

/-! ## A389173.P11575773061299418962

`2*A108627(n+1)+n`
-/

namespace A389173.P11575773061299418962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108627 (n + 1) + (n : ℤ)

end

end A389173.P11575773061299418962

namespace A389173

/-- `2*A108627(n+1)+n` -/
def P11575773061299418962.Spec : Prop :=
  ∀ n, P11575773061299418962.a n = A389173 (n + 1)

end A389173

/-! ## A389173.P2492486934792912195

`A001644(2*(n+1))+n+1`
-/

namespace A389173.P2492486934792912195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001644 (2 * (n + 1)) + (n + 1 : ℤ)

end

end A389173.P2492486934792912195

namespace A389173

/-- `A001644(2*(n+1))+n+1` -/
def P2492486934792912195.Spec : Prop :=
  ∀ n, P2492486934792912195.a n = A389173 (n + 1)

end A389173

/-! ## A389173.P10824296297348503848

`A075676(2*(n+1))+n+1`
-/

namespace A389173.P10824296297348503848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075676 (2 * (n + 1)) + (n + 1 : ℤ)

end

end A389173.P10824296297348503848

namespace A389173

/-- `A075676(2*(n+1))+n+1` -/
def P10824296297348503848.Spec : Prop :=
  ∀ n, P10824296297348503848.a n = A389173 (n + 1)

end A389173

/-! ## A389173.P316405891997031574

`Δ[A214727(2*n+1)+A000124(n)]`
-/

namespace A389173.P316405891997031574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 (2 * n + 1) + A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A389173.P316405891997031574

namespace A389173

/-- `Δ[A214727(2*n+1)+A000124(n)]` -/
def P316405891997031574.Spec : Prop :=
  ∀ n, P316405891997031574.a n = A389173 (n + 1)

end A389173

/-!
# A389175: Period of all n-th order linear recurrence integers sequence with constant integer coefficients mod 9.

The programs for A389175, there is no canonical definition to state claims against.
-/

/-! ## A389175.P8104026838799439260

`A000203(∏[xor(A127600(n+1), 4*n)])`
-/

namespace A389175.P8104026838799439260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A127600 (n + 1)) (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A389175.P8104026838799439260

/-!
# A389176: Number of mutual-visibility sets in the n-antiprism graph.

The programs for A389176, the canonical program `A389176.P14642950218399104949` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389176 has offset 3).

The definition of A389176 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389176.P14642950218399104949

`ogf((63+114x-159x^2-168x^3+302x^4+176x^5-387x^6-75x^7+242x^8+19x^9-74x^10-9x^11+11x^12+x^13)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389176

/-- `ogf((63+114x-159x^2-168x^3+302x^4+176x^5-387x^6-75x^7+242x^8+19x^9-74x^10-9x^11+11x^12+x^13)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))` -/
def P14642950218399104949.Spec : Prop :=
  ∀ n, P14642950218399104949.a n = A389176 (n + 3)

theorem P14642950218399104949.correct : P14642950218399104949.Spec := by
  intro n
  simp only [A389176, Nat.add_sub_cancel]

end A389176

/-!
# A389177: Number of mutual-visibility sets in the n-cycle graph.

The programs for A389177, the canonical program `A389177.P4876485546451066285` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389177 has offset 1).

The definition of A389177 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389177.P4876485546451066285

`ogf((2+2x-2x^2+x^3-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389177

/-- `ogf((2+2x-2x^2+x^3-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P4876485546451066285.Spec : Prop :=
  ∀ n, P4876485546451066285.a n = A389177 (n + 1)

theorem P4876485546451066285.correct : P4876485546451066285.Spec := by
  intro n
  simp only [A389177, Nat.add_sub_cancel]

end A389177

/-! ## A389177.P3385469192414663974

`1+(n+1)*(7+30*(n+1)+2*(n+1)²+3*(-1)^(n+1)*(2*(n+1)-5))/48`
-/

namespace A389177.P3385469192414663974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((n + 1 : ℤ) * ((7 + 30 * (n + 1) + 2 * (n + 1) ^ 2 : ℤ) + 3 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 5)) : ℚ) / 48

end

end A389177.P3385469192414663974

namespace A389177

/-- `1+(n+1)*(7+30*(n+1)+2*(n+1)²+3*(-1)^(n+1)*(2*(n+1)-5))/48` -/
def P3385469192414663974.Spec : Prop :=
  ∀ n, P3385469192414663974.a n = (A389177 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3385469192414663974.correct : P3385469192414663974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389177, Nat.add_sub_cancel, A389177.P3385469192414663974.a, A389177.P4876485546451066285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A389177

/-!
# A389178: a(n) = 3*2^n + 3*n + 1.

The programs for A389178, the canonical program `A389178.P3385213191501255692` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389178 has offset 0).

The definition of A389178 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*2^n+3*n+1` (program `A389178.P3385213191501255692`, by `A389178.P3385213191501255692.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389178.P3330577695525171961

`ogf((4-6x-x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A389178.P3330577695525171961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -6, -1] [1, -4, 5, -2] n

end

end A389178.P3330577695525171961

namespace A389178

/-- `ogf((4-6x-x^2)/(1-4x+5x^2-2x^3))` -/
def P3330577695525171961.Spec : Prop :=
  ∀ n, P3330577695525171961.a n = A389178 n

/-- Found by the tactic `generating_function`. -/
theorem P3330577695525171961.correct : P3330577695525171961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389178, Nat.add_sub_cancel, A389178.P3330577695525171961.a, A389178.P3385213191501255692.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A389178

/-! ## A389178.P3385213191501255692

`3*2^n+3*n+1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389178

/-- `3*2^n+3*n+1` -/
def P3385213191501255692.Spec : Prop :=
  ∀ n, (P3385213191501255692.a n : ℤ) = A389178 n

theorem P3385213191501255692.correct : P3385213191501255692.Spec := by
  intro n
  simp only [A389178]

end A389178

/-! ## A389178.P14325056697855484932

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=4, a(1)=10, a(2)=19`
-/

namespace A389178.P14325056697855484932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 10, 19] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A389178.P14325056697855484932

namespace A389178

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P14325056697855484932.Spec : Prop :=
  ∀ n, P14325056697855484932.a n = A389178 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14325056697855484932.correct : P14325056697855484932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A389178, Nat.add_sub_cancel, A389178.P14325056697855484932.a, A389178.P3385213191501255692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A389178, Nat.add_sub_cancel, A389178.P14325056697855484932.a, A389178.P3385213191501255692.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A389178

/-! ## A389178.P2107823042501824999

`1+3*or(2^n, n)`
-/

namespace A389178.P2107823042501824999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * Nat.lor (2 ^ n) n

end

end A389178.P2107823042501824999

namespace A389178

/-- `1+3*or(2^n, n)` -/
def P2107823042501824999.Spec : Prop :=
  ∀ n, (P2107823042501824999.a n : ℤ) = A389178 n

end A389178

/-! ## A389178.P1094732923644127237

`1+3*xor(2^n, n)`
-/

namespace A389178.P1094732923644127237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * Nat.xor (2 ^ n) n

end

end A389178.P1094732923644127237

namespace A389178

/-- `1+3*xor(2^n, n)` -/
def P1094732923644127237.Spec : Prop :=
  ∀ n, (P1094732923644127237.a n : ℤ) = A389178 n

end A389178

/-! ## A389178.P16185669435384798085

`∑[∑[ogf((-4+6x+x^2)/(-1+2x))]]`
-/

namespace A389178.P16185669435384798085
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -6, -1] [1, -2] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P16185669435384798085

namespace A389178

/-- `∑[∑[ogf((-4+6x+x^2)/(-1+2x))]]` -/
def P16185669435384798085.Spec : Prop :=
  ∀ n, P16185669435384798085.a n = A389178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16185669435384798085.correct : P16185669435384798085.Spec := by
  sequence_tactic Tactics.keepers_merged [A389178] [A389178.P16185669435384798085.f2, A389178.P16185669435384798085.f1, A389178.P16185669435384798085.a, A389178.P3385213191501255692.a] []

end A389178

/-! ## A389178.P4677285063895619587

`∑[2*a(n-1)-3]` with `a(0)=4, a(1)=6`
-/

namespace A389178.P4677285063895619587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 6] fun n f1 =>
  2 * f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P4677285063895619587

namespace A389178

/-- `∑[2*a(n-1)-3]` -/
def P4677285063895619587.Spec : Prop :=
  ∀ n, P4677285063895619587.a n = A389178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4677285063895619587.correct : P4677285063895619587.Spec := by
  sequence_tactic Tactics.keepers_merged [A389178] [A389178.P4677285063895619587.f1, A389178.P4677285063895619587.a, A389178.P3385213191501255692.a] []

end A389178

/-! ## A389178.P13583628449114623696

`2*a(n-1)+5-3*n` with `a(0)=4`
-/

namespace A389178.P13583628449114623696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  2 * a (n - 1) + 5 - (3 * n : ℤ)

end

end A389178.P13583628449114623696

namespace A389178

/-- `2*a(n-1)+5-3*n` -/
def P13583628449114623696.Spec : Prop :=
  ∀ n, P13583628449114623696.a n = A389178 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13583628449114623696.correct : P13583628449114623696.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A389178, Nat.add_sub_cancel, A389178.P13583628449114623696.a, A389178.P3385213191501255692.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A389178, Nat.add_sub_cancel, A389178.P13583628449114623696.a, A389178.P3385213191501255692.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A389178

/-! ## A389178.P7192431768843649638

`∑[a(n-1)+a(n-1)-3]` with `a(0)=4, a(1)=6`
-/

namespace A389178.P7192431768843649638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 6] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P7192431768843649638

namespace A389178

/-- `∑[a(n-1)+a(n-1)-3]` -/
def P7192431768843649638.Spec : Prop :=
  ∀ n, P7192431768843649638.a n = A389178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7192431768843649638.correct : P7192431768843649638.Spec := by
  sequence_tactic Tactics.keepers_merged [A389178] [A389178.P7192431768843649638.f1, A389178.P7192431768843649638.a, A389178.P3385213191501255692.a] []

end A389178

/-! ## A389178.P4847978243941091772

`∑[a(n-1)-(3-a(n-1))]` with `a(0)=4, a(1)=6`
-/

namespace A389178.P4847978243941091772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 6] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P4847978243941091772

namespace A389178

/-- `∑[a(n-1)-(3-a(n-1))]` -/
def P4847978243941091772.Spec : Prop :=
  ∀ n, P4847978243941091772.a n = A389178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4847978243941091772.correct : P4847978243941091772.Spec := by
  sequence_tactic Tactics.keepers_merged [A389178] [A389178.P4847978243941091772.f1, A389178.P4847978243941091772.a, A389178.P3385213191501255692.a] []

end A389178

/-! ## A389178.P15988204337541494408

`∑[A003945(n)+3]`
-/

namespace A389178.P15988204337541494408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P15988204337541494408

namespace A389178

/-- `∑[A003945(n)+3]` -/
def P15988204337541494408.Spec : Prop :=
  ∀ n, P15988204337541494408.a n = A389178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15988204337541494408.correct : P15988204337541494408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389178] [A389178.P15988204337541494408.f1, A389178.P15988204337541494408.a, A389178.P3385213191501255692.a] [A003945, A003945.P12788170286662564492.a]

end A389178

/-! ## A389178.P434099899947329053

`∑[A055010(n)+4]`
-/

namespace A389178.P434099899947329053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P434099899947329053

namespace A389178

/-- `∑[A055010(n)+4]` -/
def P434099899947329053.Spec : Prop :=
  ∀ n, P434099899947329053.a n = A389178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P434099899947329053.correct : P434099899947329053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389178] [A389178.P434099899947329053.f1, A389178.P434099899947329053.a, A389178.P3385213191501255692.a] [A055010, A055010.P5809687151668349460.a]

end A389178

/-! ## A389178.P15228317799846351610

`∑[A103204(n+1)+2]`
-/

namespace A389178.P15228317799846351610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P15228317799846351610

namespace A389178

/-- `∑[A103204(n+1)+2]` -/
def P15228317799846351610.Spec : Prop :=
  ∀ n, P15228317799846351610.a n = A389178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15228317799846351610.correct : P15228317799846351610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389178] [A389178.P15228317799846351610.f1, A389178.P15228317799846351610.a, A389178.P3385213191501255692.a] [A103204, A103204.P2797031779180736580.a]

end A389178

/-! ## A389178.P10296156360515441537

`∑[A146529(n+1)/2]`
-/

namespace A389178.P10296156360515441537
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A146529 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389178.P10296156360515441537

namespace A389178

/-- `∑[A146529(n+1)/2]` -/
def P10296156360515441537.Spec : Prop :=
  ∀ n, P10296156360515441537.a n = (A389178 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10296156360515441537.correct : P10296156360515441537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389178] [A389178.P10296156360515441537.f1, A389178.P10296156360515441537.a, A389178.P3385213191501255692.a] [A146529, A146529.P10986284262004877072.a]

end A389178

/-!
# A389179: Number of mutual-visibility sets in the n-gear graph.

The programs for A389179, the canonical program `A389179.P4376401466288950716` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389179 has offset 3).

The definition of A389179 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389179.P4376401466288950716

`ogf((78-200x+22x^2+26x^3+54x^4+2x^5-12x^6-8x^7-2x^8)/(1-5x+6x^2-2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389179

/-- `ogf((78-200x+22x^2+26x^3+54x^4+2x^5-12x^6-8x^7-2x^8)/(1-5x+6x^2-2x^3+x^4-x^5))` -/
def P4376401466288950716.Spec : Prop :=
  ∀ n, P4376401466288950716.a n = A389179 (n + 3)

theorem P4376401466288950716.correct : P4376401466288950716.Spec := by
  intro n
  simp only [A389179, Nat.add_sub_cancel]

end A389179

/-!
# A389180: Number of mutual-visibility sets in the n-helm graph.

The programs for A389180, the canonical program `A389180.P10524451119391990701` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389180 has offset 3).

The definition of A389180 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389180.P10524451119391990701

`ogf((57-126x-16x^2-122x^3+296x^4-71x^5-48x^6)/(1-5x+7x^2-3x^3))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389180

/-- `ogf((57-126x-16x^2-122x^3+296x^4-71x^5-48x^6)/(1-5x+7x^2-3x^3))` -/
def P10524451119391990701.Spec : Prop :=
  ∀ n, P10524451119391990701.a n = A389180 (n + 3)

theorem P10524451119391990701.correct : P10524451119391990701.Spec := by
  intro n
  simp only [A389180, Nat.add_sub_cancel]

end A389180

/-!
# A389182: Maximum cardinality of a subset of {1,...,n} in which all sums a+b of elements a<=b are distinct except possibly one.

The programs for A389182, there is no canonical definition to state claims against.
-/

/-! ## A389182.P8868806096971140521

`A002024(A286494(n+1)-A182907(3*n+1))`
-/

namespace A389182.P8868806096971140521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A286494 (n + 1) - A182907 (3 * n + 1)).toNat

end

end A389182.P8868806096971140521

/-! ## A389182.P14742369720568962808

`∑[char[A010054(n)*A279385(n+1)]]`
-/

namespace A389182.P14742369720568962808
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A279385 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389182.P14742369720568962808

/-! ## A389182.P9847182685101841284

`row(lt[A051338(n), A339170(n)])`
-/

namespace A389182.P9847182685101841284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051338 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339170 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A389182.P9847182685101841284

/-! ## A389182.P7410944425531083346

`A002024(lt[A220670(n+3), A343435(n+3)])`
-/

namespace A389182.P7410944425531083346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220670 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343435 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A389182.P7410944425531083346

/-! ## A389182.P13985591518843423148

`row(row(A285269(A001105(2*n+1))))`
-/

namespace A389182.P13985591518843423148
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A285269 (A001105 (2 * n + 1)).toNat).toNat)

end

end A389182.P13985591518843423148

/-!
# A389183: Number of mutual-visibility sets in the n-ladder graph.

The programs for A389183, the canonical program `A389183.P1499694214318350192` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389183 has offset 1).

The definition of A389183 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389183.P9358647392995193872

`(n+1)*(13+8*(n+1)+2*(n+1)²+(n+1)^3)/6`
-/

namespace A389183.P9358647392995193872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (13 + 8 * (n + 1) + 2 * (n + 1) ^ 2 + (n + 1) ^ 3) : ℚ) / 6

end

end A389183.P9358647392995193872

namespace A389183

/-- `(n+1)*(13+8*(n+1)+2*(n+1)²+(n+1)^3)/6` -/
def P9358647392995193872.Spec : Prop :=
  ∀ n, P9358647392995193872.a n = (A389183 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9358647392995193872.correct : P9358647392995193872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A389183, Nat.add_sub_cancel, A389183.P9358647392995193872.a, A389183.P1499694214318350192.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A389183, Nat.add_sub_cancel, A389183.P9358647392995193872.a, A389183.P1499694214318350192.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A389183

/-! ## A389183.P1499694214318350192

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=4, a(1)=15, a(2)=41, a(3)=94, a(4)=190`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389183

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P1499694214318350192.Spec : Prop :=
  ∀ n, P1499694214318350192.a n = A389183 (n + 1)

theorem P1499694214318350192.correct : P1499694214318350192.Spec := by
  intro n
  simp only [A389183, Nat.add_sub_cancel]

end A389183

/-! ## A389183.P8511678025028976685

`∑[∑[∑[a(n-1)+4]]]` with `a(0)=4, a(1)=3, a(2)=8`
-/

namespace A389183.P8511678025028976685
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [4, 3, 8] fun n f3 =>
  f3 (n - 1) + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389183.P8511678025028976685

namespace A389183

/-- `∑[∑[∑[a(n-1)+4]]]` -/
def P8511678025028976685.Spec : Prop :=
  ∀ n, (P8511678025028976685.a n : ℤ) = A389183 (n + 1)

end A389183

/-! ## A389183.P11154545923849879622

`∑[∑[C(2*n+1, 2)+n+3]]+n+1`
-/

namespace A389183.P11154545923849879622
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 2 + (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A389183.P11154545923849879622

namespace A389183

/-- `∑[∑[C(2*n+1, 2)+n+3]]+n+1` -/
def P11154545923849879622.Spec : Prop :=
  ∀ n, (P11154545923849879622.a n : ℤ) = A389183 (n + 1)

end A389183

/-! ## A389183.P13605861803626577820

`∑[∑[lcm(n, 2*n+1)+n+3]]+n+1`
-/

namespace A389183.P13605861803626577820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (2 * n + 1) + (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A389183.P13605861803626577820

namespace A389183

/-- `∑[∑[lcm(n, 2*n+1)+n+3]]+n+1` -/
def P13605861803626577820.Spec : Prop :=
  ∀ n, (P13605861803626577820.a n : ℤ) = A389183 (n + 1)

end A389183

/-! ## A389183.P16494805753173580964

`∑[∑[4+A132209(n)]]`
-/

namespace A389183.P16494805753173580964
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 + A132209 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389183.P16494805753173580964

namespace A389183

/-- `∑[∑[4+A132209(n)]]` -/
def P16494805753173580964.Spec : Prop :=
  ∀ n, P16494805753173580964.a n = A389183 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16494805753173580964.correct : P16494805753173580964.Spec := by
  sequence_tactic Tactics.window7_closers_references [A389183] [A389183.P16494805753173580964.f2, A389183.P16494805753173580964.f1, A389183.P16494805753173580964.a, A389183.P1499694214318350192.a] [A132209, A132209.P14191588289953445062.a]

end A389183

/-! ## A389183.P3631716475311102458

`∑[A047667(n+1)+1]`
-/

namespace A389183.P3631716475311102458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047667 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389183.P3631716475311102458

namespace A389183

/-- `∑[A047667(n+1)+1]` -/
def P3631716475311102458.Spec : Prop :=
  ∀ n, P3631716475311102458.a n = A389183 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3631716475311102458.correct : P3631716475311102458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389183] [A389183.P3631716475311102458.f1, A389183.P3631716475311102458.a, A389183.P1499694214318350192.a] [A047667, A047667.P15186661141425399920.a]

end A389183

/-! ## A389183.P14623934216672598302

`A063258(n)+A001296(n)`
-/

namespace A389183.P14623934216672598302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063258 n + A001296 n

end

end A389183.P14623934216672598302

namespace A389183

/-- `A063258(n)+A001296(n)` -/
def P14623934216672598302.Spec : Prop :=
  ∀ n, P14623934216672598302.a n = A389183 (n + 1)

end A389183

/-! ## A389183.P18033046134331008214

`A130218(n+1)+A005718(n)`
-/

namespace A389183.P18033046134331008214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130218 (n + 1) + A005718 n

end

end A389183.P18033046134331008214

namespace A389183

/-- `A130218(n+1)+A005718(n)` -/
def P18033046134331008214.Spec : Prop :=
  ∀ n, P18033046134331008214.a n = A389183 (n + 1)

end A389183

/-! ## A389183.P7927860603459314673

`∑[A179903(n+1)]+(n+1)²`
-/

namespace A389183.P7927860603459314673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1) ^ 2 : ℤ)

end

end A389183.P7927860603459314673

namespace A389183

/-- `∑[A179903(n+1)]+(n+1)²` -/
def P7927860603459314673.Spec : Prop :=
  ∀ n, P7927860603459314673.a n = A389183 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7927860603459314673.correct : P7927860603459314673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A389183] [A389183.P7927860603459314673.f1, A389183.P7927860603459314673.a, A389183.P1499694214318350192.a] [A179903, A179903.P14574370704978067575.a]

end A389183

/-! ## A389183.P6961797479197049097

`∑[A005894(n+1)-(n+1)²]`
-/

namespace A389183.P6961797479197049097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005894 (n + 1) - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389183.P6961797479197049097

namespace A389183

/-- `∑[A005894(n+1)-(n+1)²]` -/
def P6961797479197049097.Spec : Prop :=
  ∀ n, P6961797479197049097.a n = A389183 (n + 1)

end A389183

/-! ## A389183.P11286672665800913270

`A071239(n+1)+A062748(n)`
-/

namespace A389183.P11286672665800913270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071239 (n + 1) + A062748 n

end

end A389183.P11286672665800913270

namespace A389183

/-- `A071239(n+1)+A062748(n)` -/
def P11286672665800913270.Spec : Prop :=
  ∀ n, P11286672665800913270.a n = A389183 (n + 1)

end A389183

/-! ## A389183.P16124816010660474059

`Δ[A082045(n+1)]+n`
-/

namespace A389183.P16124816010660474059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A389183.P16124816010660474059

namespace A389183

/-- `Δ[A082045(n+1)]+n` -/
def P16124816010660474059.Spec : Prop :=
  ∀ n, P16124816010660474059.a n = A389183 (n + 1)

end A389183

/-! ## A389183.P9001785946591671105

`A327032(n)+A000124(A000124(n+1))`
-/

namespace A389183.P9001785946591671105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327032 n + A000124 (A000124 (n + 1)).toNat

end

end A389183.P9001785946591671105

namespace A389183

/-- `A327032(n)+A000124(A000124(n+1))` -/
def P9001785946591671105.Spec : Prop :=
  ∀ n, P9001785946591671105.a n = A389183 (n + 1)

end A389183

/-!
# A389186: Number of mutual-visibility sets in the n-sunlet graph.

The programs for A389186, the canonical program `A389186.P11621999187636260026` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389186 has offset 0).

The definition of A389186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389186.P11621999187636260026

`ogf((1+x-8x^2-4x^3+34x^4-49x^5-48x^6+227x^7-34x^8-332x^9+134x^10+164x^11-84x^12)/(1-3x-7x^2+27x^3+15x^4-99x^5+3x^6+189x^7-60x^8-198x^9+96x^10+108x^11-64x^12-24x^13+16x^14))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389186

/-- `ogf((1+x-8x^2-4x^3+34x^4-49x^5-48x^6+227x^7-34x^8-332x^9+134x^10+164x^11-84x^12)/(1-3x-7x^2+27x^3+15x^4-99x^5+3x^6+189x^7-60x^8-198x^9+96x^10+108x^11-64x^12-24x^13+16x^14))` -/
def P11621999187636260026.Spec : Prop :=
  ∀ n, P11621999187636260026.a n = A389186 n

theorem P11621999187636260026.correct : P11621999187636260026.Spec := by
  intro n
  simp only [A389186]

end A389186

/-! ## A389186.P2800593039482032144

`A392971(n+1)-A111259(A000040(n+1))`
-/

namespace A389186.P2800593039482032144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392971 (n + 1) - A111259 (A000040 (n + 1)).toNat

end

end A389186.P2800593039482032144

namespace A389186

/-- `A392971(n+1)-A111259(A000040(n+1))` -/
def P2800593039482032144.Spec : Prop :=
  ∀ n, P2800593039482032144.a n = A389186 n

end A389186

/-!
# A389190: Number of fixed polyiamonds of area n with holes.

The programs for A389190, there is no canonical definition to state claims against.
-/

/-! ## A389190.P18435447391796810377

`A001420(n+1)-A341630(n+1)`
-/

namespace A389190.P18435447391796810377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001420 (n + 1) - A341630 (n + 1)

end

end A389190.P18435447391796810377

/-! ## A389190.P2595304178780267020

`A027423(n)%A317545(A049606(n))`
-/

namespace A389190.P2595304178780267020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027423 n) (A317545 (A049606 n).toNat)

end

end A389190.P2595304178780267020

/-! ## A389190.P7142601064846698391

`48%row(A001733(n))`
-/

namespace A389190.P7142601064846698391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  48 % SequenceMachineLib.triRow (A001733 n).toNat

end

end A389190.P7142601064846698391

/-! ## A389190.P3615801457379830456

`A371192(C(n+1, 8))`
-/

namespace A389190.P3615801457379830456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371192 (Nat.choose (n + 1) 8)

end

end A389190.P3615801457379830456

/-! ## A389190.P7537961280097347663

`A007954(C(2*n, 15))`
-/

namespace A389190.P7537961280097347663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (Nat.choose (2 * n) 15)

end

end A389190.P7537961280097347663

/-!
# A389191: Number of fixed polyhexes of area n with holes.

The programs for A389191, there is no canonical definition to state claims against.
-/

/-! ## A389191.P10699769651730124484

`A001207(n+1)-A121220(n+1)`
-/

namespace A389191.P10699769651730124484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001207 (n + 1) - A121220 (n + 1)

end

end A389191.P10699769651730124484

/-! ## A389191.P14535814617199209370

`A094165(n+1)/(n+1)-A121220(n+1)`
-/

namespace A389191.P14535814617199209370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094165 (n + 1) : ℚ) / (n + 1 : ℚ) - (A121220 (n + 1) : ℚ)

end

end A389191.P14535814617199209370

/-! ## A389191.P18366839762297812646

`A001207(n+1)%A121220(A174228(n+1))`
-/

namespace A389191.P18366839762297812646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001207 (n + 1)) (A121220 (A174228 (n + 1)).toNat)

end

end A389191.P18366839762297812646

/-! ## A389191.P6447718484145875453

`A001207(A029579(2*n))%A121220(n+1)`
-/

namespace A389191.P6447718484145875453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001207 (A029579 (2 * n)).toNat) (A121220 (n + 1))

end

end A389191.P6447718484145875453

/-! ## A389191.P5450708602559524013

`(A094165(n+1)/(n+1))%A121220(A029579(2*n))`
-/

namespace A389191.P5450708602559524013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A094165 (n + 1) : ℚ) / (n + 1 : ℚ))) (A121220 (A029579 (2 * n)).toNat)

end

end A389191.P5450708602559524013

/-!
# A389193: Number of fixed polyominoes of area n with holes.

The programs for A389193, there is no canonical definition to state claims against.
-/

/-! ## A389193.P5970836438687668371

`A001168(n+1)-A006724(n+1)`
-/

namespace A389193.P5970836438687668371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001168 (n + 1) - A006724 (n + 1)

end

end A389193.P5970836438687668371

/-! ## A389193.P70620185756083122

`A282192(xor(A002464(n), A282192(3*n+2)))`
-/

namespace A389193.P70620185756083122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282192 (Int.xor (A002464 n) (A282192 (3 * n + 2))).toNat

end

end A389193.P70620185756083122

/-!
# A389194: Number of chiral pairs of asymmetric polyominoes with n pentagonal cells of the hyperbolic regular tiling with Schläfli symbol {5,oo}.

The programs for A389194, there is no canonical definition to state claims against.
-/

/-! ## A389194.P11876596629512427659

`A033105(A046165(n))`
-/

namespace A389194.P11876596629512427659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033105 (A046165 n).toNat

end

end A389194.P11876596629512427659

/-! ## A389194.P7991834617644753806

`A243652(A290893(n))`
-/

namespace A389194.P7991834617644753806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243652 (A290893 n).toNat

end

end A389194.P7991834617644753806

/-! ## A389194.P16377342032042449886

`A065718(A325535(n²))`
-/

namespace A389194.P16377342032042449886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065718 (A325535 (n ^ 2)).toNat

end

end A389194.P16377342032042449886

/-!
# A389196: G.f. A(x) satisfies A(x) = 1 + x/(1-x^2) * A(x)^3.

The programs for A389196, there is no canonical definition to state claims against.
-/

/-! ## A389196.P7636282954793615383

`floor((sqrt(sqrt(A008986(3*n)))+1)/2)`
-/

namespace A389196.P7636282954793615383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (Real.sqrt (A008986 (3 * n) : ℝ)) + 1) / 2⌋

end

end A389196.P7636282954793615383

/-! ## A389196.P8112196180528252204

`A204085(A389874(n))`
-/

namespace A389196.P8112196180528252204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204085 (A389874 n).toNat

end

end A389196.P8112196180528252204

/-!
# A389197: Numbers whose sum of unitary divisors (usigma, A034448) is congruent to 2 modulo 4.

The programs for A389197, the canonical program `A389197.P3690758276685081400` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389197 has offset 1).

The definition of A389197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5039 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389197.P3690758276685081400

`filter[A336101(n+1), A229062(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A389197

/-- `filter[A336101(n+1), A229062(#)]` -/
def P3690758276685081400.Spec : Prop :=
  ∀ n, P3690758276685081400.a n = A389197 (n + 1)

theorem P3690758276685081400.correct : P3690758276685081400.Spec := by
  intro n
  simp only [A389197, Nat.add_sub_cancel]

end A389197

/-! ## A389197.P16921461757027623496

`filter[A001481(n+2), A340373(#)]`
-/

namespace A389197.P16921461757027623496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389197.P16921461757027623496

namespace A389197

/-- `filter[A001481(n+2), A340373(#)]` -/
def P16921461757027623496.Spec : Prop :=
  ∀ n, P16921461757027623496.a n = A389197 (n + 1)

end A389197

/-! ## A389197.P17064605402206994713

`∩[A001481(n+1), A336101(n+1)]`
-/

namespace A389197.P17064605402206994713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389197.P17064605402206994713

namespace A389197

/-- `∩[A001481(n+1), A336101(n+1)]` -/
def P17064605402206994713.Spec : Prop :=
  ∀ n, (P17064605402206994713.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P11768303413342552576

`filter[A225836(n+1), A340363(#)]`
-/

namespace A389197.P11768303413342552576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A389197.P11768303413342552576

namespace A389197

/-- `filter[A225836(n+1), A340363(#)]` -/
def P11768303413342552576.Spec : Prop :=
  ∀ n, P11768303413342552576.a n = A389197 (n + 1)

end A389197

/-! ## A389197.P7904390624339305982

`filter[A225836(n+1), A340373(#)]`
-/

namespace A389197.P7904390624339305982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389197.P7904390624339305982

namespace A389197

/-- `filter[A225836(n+1), A340373(#)]` -/
def P7904390624339305982.Spec : Prop :=
  ∀ n, P7904390624339305982.a n = A389197 (n + 1)

end A389197

/-! ## A389197.P12004153243921662819

`∩[A070776(n+1), A225836(n+1)]`
-/

namespace A389197.P12004153243921662819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389197.P12004153243921662819

namespace A389197

/-- `∩[A070776(n+1), A225836(n+1)]` -/
def P12004153243921662819.Spec : Prop :=
  ∀ n, (P12004153243921662819.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P14766611376396656791

`∩[A225836(n+1), A324109(n+1)]`
-/

namespace A389197.P14766611376396656791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389197.P14766611376396656791

namespace A389197

/-- `∩[A225836(n+1), A324109(n+1)]` -/
def P14766611376396656791.Spec : Prop :=
  ∀ n, (P14766611376396656791.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P8380614283670950511

`∩[A225836(n+1), A336101(n+1)]`
-/

namespace A389197.P8380614283670950511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389197.P8380614283670950511

namespace A389197

/-- `∩[A225836(n+1), A336101(n+1)]` -/
def P8380614283670950511.Spec : Prop :=
  ∀ n, (P8380614283670950511.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P16022107039215846261

`filter[A091072(n+1), A340373(#)]`
-/

namespace A389197.P16022107039215846261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091072 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389197.P16022107039215846261

namespace A389197

/-- `filter[A091072(n+1), A340373(#)]` -/
def P16022107039215846261.Spec : Prop :=
  ∀ n, P16022107039215846261.a n = A389197 (n + 1)

end A389197

/-! ## A389197.P9819603599430828754

`∩[A091072(n+1), A336101(n+1)]`
-/

namespace A389197.P9819603599430828754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091072 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389197.P9819603599430828754

namespace A389197

/-- `∩[A091072(n+1), A336101(n+1)]` -/
def P9819603599430828754.Spec : Prop :=
  ∀ n, (P9819603599430828754.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P8503341394556278974

`eq[1, val(A034448(n+1), 2)]+1`
-/

namespace A389197.P8503341394556278974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034448 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A389197.P8503341394556278974

namespace A389197

/-- `eq[1, val(A034448(n+1), 2)]+1` -/
def P8503341394556278974.Spec : Prop :=
  ∀ n, (P8503341394556278974.a n : ℤ) = A389197 (n + 1)

end A389197

/-! ## A389197.P5265457009251676228

`eq[2, A192066(n+1)%4]+1`
-/

namespace A389197.P5265457009251676228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A192066 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A389197.P5265457009251676228

namespace A389197

/-- `eq[2, A192066(n+1)%4]+1` -/
def P5265457009251676228.Spec : Prop :=
  ∀ n, (P5265457009251676228.a n : ℤ) = A389197 (n + 1)

end A389197

/-!
# A389198: Sum of unitary divisors of the numbers satisfying Euler's condition for odd perfect numbers: a(n) = A034448(A228058(n)).

The programs for A389198, there is no canonical definition to state claims against.
-/

/-! ## A389198.P7897090228725898289

`A228058(n+1)+A325823(n+1)`
-/

namespace A389198.P7897090228725898289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) + A325823 (n + 1)

end

end A389198.P7897090228725898289

/-! ## A389198.P5572160587372302904

`A325377(n+1)+A325824(n+1)`
-/

namespace A389198.P5572160587372302904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325377 (n + 1) + A325824 (n + 1)

end

end A389198.P5572160587372302904

/-! ## A389198.P2106456788848244357

`A034448(A228058(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389198.P2106456788848244357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (A228058 (n + 1)).toNat

end

end A389198.P2106456788848244357

/-! ## A389198.P10863349037986997479

`A325319(n+1)+A389217(n+1)+A389163(n+1)`
-/

namespace A389198.P10863349037986997479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325319 (n + 1) + (A389217 (n + 1) + A389163 (n + 1))

end

end A389198.P10863349037986997479

/-! ## A389198.P3439364851887955053

`A325823(n+1)+A389208(n+1)+A389165(n+1)`
-/

namespace A389198.P3439364851887955053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325823 (n + 1) + (A389208 (n + 1) + A389165 (n + 1))

end

end A389198.P3439364851887955053

/-! ## A389198.P3750958502275782416

`A228058(n+1)+A325824(n+1)-A325379(n+1)`
-/

namespace A389198.P3750958502275782416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1) + (A325824 (n + 1) - A325379 (n + 1))

end

end A389198.P3750958502275782416

/-! ## A389198.P3234463119126072244

`A389163(n+1)+A325823(n+1)-A389217(n+1)`
-/

namespace A389198.P3234463119126072244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389163 (n + 1) + A325823 (n + 1) - A389217 (n + 1)

end

end A389198.P3234463119126072244

/-! ## A389198.P10645425608315297869

`A325824(n+1)+A389163(n+1)-A389218(n+1)`
-/

namespace A389198.P10645425608315297869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325824 (n + 1) + (A389163 (n + 1) - A389218 (n + 1))

end

end A389198.P10645425608315297869

/-! ## A389198.P6716348708618288750

`A325814(A228058(n+1))+A325377(n+1)`
-/

namespace A389198.P6716348708618288750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325814 (A228058 (n + 1)).toNat + A325377 (n + 1)

end

end A389198.P6716348708618288750

/-! ## A389198.P8993646724432244082

`A005843(A389163(n+1))-A389164(n+1)`
-/

namespace A389198.P8993646724432244082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A389163 (n + 1)).toNat - A389164 (n + 1)

end

end A389198.P8993646724432244082

/-!
# A389199: Numbers whose sum of squarefree divisors (A048250) is congruent to 2 modulo 4.

The programs for A389199, the canonical program `A389199.P2572344504919042834` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389199 has offset 1).

The definition of A389199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9835 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389199.P2572344504919042834

`filter[A389197(n+1), A353814(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A389199

/-- `filter[A389197(n+1), A353814(#)]` -/
def P2572344504919042834.Spec : Prop :=
  ∀ n, P2572344504919042834.a n = A389199 (n + 1)

theorem P2572344504919042834.correct : P2572344504919042834.Spec := by
  intro n
  simp only [A389199, Nat.add_sub_cancel]

end A389199

/-! ## A389199.P7075396637147009865

`filter[A072437(n+1), A340373(#)]`
-/

namespace A389199.P7075396637147009865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389199.P7075396637147009865

namespace A389199

/-- `filter[A072437(n+1), A340373(#)]` -/
def P7075396637147009865.Spec : Prop :=
  ∀ n, P7075396637147009865.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P4797315293637467807

`∩[A072437(n+1), A389197(n+1)]`
-/

namespace A389199.P4797315293637467807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P4797315293637467807

namespace A389199

/-- `∩[A072437(n+1), A389197(n+1)]` -/
def P4797315293637467807.Spec : Prop :=
  ∀ n, (P4797315293637467807.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P11511692867129939398

`filter[A336101(n+1), A353814(#)]`
-/

namespace A389199.P11511692867129939398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A389199.P11511692867129939398

namespace A389199

/-- `filter[A336101(n+1), A353814(#)]` -/
def P11511692867129939398.Spec : Prop :=
  ∀ n, P11511692867129939398.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P11270942120762106696

`∩[A072437(n+1), A336101(n+1)]`
-/

namespace A389199.P11270942120762106696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P11270942120762106696

namespace A389199

/-- `∩[A072437(n+1), A336101(n+1)]` -/
def P11270942120762106696.Spec : Prop :=
  ∀ n, (P11270942120762106696.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P10007302115413224406

`filter[A070776(n+1), A353814(#)]`
-/

namespace A389199.P10007302115413224406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A389199.P10007302115413224406

namespace A389199

/-- `filter[A070776(n+1), A353814(#)]` -/
def P10007302115413224406.Spec : Prop :=
  ∀ n, P10007302115413224406.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P1885147632031822656

`filter[A324109(n+1), A353814(#)]`
-/

namespace A389199.P1885147632031822656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A389199.P1885147632031822656

namespace A389199

/-- `filter[A324109(n+1), A353814(#)]` -/
def P1885147632031822656.Spec : Prop :=
  ∀ n, P1885147632031822656.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P7329998971063834575

`filter[A004431(n+1), A340363(#)]`
-/

namespace A389199.P7329998971063834575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A389199.P7329998971063834575

namespace A389199

/-- `filter[A004431(n+1), A340363(#)]` -/
def P7329998971063834575.Spec : Prop :=
  ∀ n, P7329998971063834575.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P1062390377065693907

`filter[A004431(n+1), A340373(#)]`
-/

namespace A389199.P1062390377065693907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389199.P1062390377065693907

namespace A389199

/-- `filter[A004431(n+1), A340373(#)]` -/
def P1062390377065693907.Spec : Prop :=
  ∀ n, P1062390377065693907.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P18235642298696309368

`∩[A004431(n+1), A070776(n+1)]`
-/

namespace A389199.P18235642298696309368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P18235642298696309368

namespace A389199

/-- `∩[A004431(n+1), A070776(n+1)]` -/
def P18235642298696309368.Spec : Prop :=
  ∀ n, (P18235642298696309368.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P10292382665304325652

`∩[A004431(n+1), A324109(n+1)]`
-/

namespace A389199.P10292382665304325652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P10292382665304325652

namespace A389199

/-- `∩[A004431(n+1), A324109(n+1)]` -/
def P10292382665304325652.Spec : Prop :=
  ∀ n, (P10292382665304325652.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P12490534399960621518

`∩[A004431(n+1), A336101(n+1)]`
-/

namespace A389199.P12490534399960621518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P12490534399960621518

namespace A389199

/-- `∩[A004431(n+1), A336101(n+1)]` -/
def P12490534399960621518.Spec : Prop :=
  ∀ n, (P12490534399960621518.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P6650418952999616406

`∩[A004431(n+1), A389197(n+1)]`
-/

namespace A389199.P6650418952999616406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P6650418952999616406

namespace A389199

/-- `∩[A004431(n+1), A389197(n+1)]` -/
def P6650418952999616406.Spec : Prop :=
  ∀ n, (P6650418952999616406.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P12760242507476952785

`filter[A221265(n+1), A340363(#)]`
-/

namespace A389199.P12760242507476952785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A389199.P12760242507476952785

namespace A389199

/-- `filter[A221265(n+1), A340363(#)]` -/
def P12760242507476952785.Spec : Prop :=
  ∀ n, P12760242507476952785.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P8222750644672582411

`filter[A221265(n+1), A340373(#)]`
-/

namespace A389199.P8222750644672582411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389199.P8222750644672582411

namespace A389199

/-- `filter[A221265(n+1), A340373(#)]` -/
def P8222750644672582411.Spec : Prop :=
  ∀ n, P8222750644672582411.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P6143176126745125008

`∩[A070776(n+1), A221265(n+1)]`
-/

namespace A389199.P6143176126745125008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221265 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P6143176126745125008

namespace A389199

/-- `∩[A070776(n+1), A221265(n+1)]` -/
def P6143176126745125008.Spec : Prop :=
  ∀ n, (P6143176126745125008.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P12714521772729425909

`∩[A221265(n+1), A336101(n+1)]`
-/

namespace A389199.P12714521772729425909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P12714521772729425909

namespace A389199

/-- `∩[A221265(n+1), A336101(n+1)]` -/
def P12714521772729425909.Spec : Prop :=
  ∀ n, (P12714521772729425909.a n : ℤ) = A389199 (n + 1)

end A389199

/-! ## A389199.P6709585655766255569

`filter[A268379(n+1), A340363(#)]`
-/

namespace A389199.P6709585655766255569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340363 (f1 j).toNat = 1) n)

end

end A389199.P6709585655766255569

namespace A389199

/-- `filter[A268379(n+1), A340363(#)]` -/
def P6709585655766255569.Spec : Prop :=
  ∀ n, P6709585655766255569.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P1809930588603717311

`filter[A268379(n+1), A340373(#)]`
-/

namespace A389199.P1809930588603717311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A389199.P1809930588603717311

namespace A389199

/-- `filter[A268379(n+1), A340373(#)]` -/
def P1809930588603717311.Spec : Prop :=
  ∀ n, P1809930588603717311.a n = A389199 (n + 1)

end A389199

/-! ## A389199.P5541370103665688224

`∩[A070776(n+1), A268379(n+1)]`
-/

namespace A389199.P5541370103665688224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389199.P5541370103665688224

namespace A389199

/-- `∩[A070776(n+1), A268379(n+1)]` -/
def P5541370103665688224.Spec : Prop :=
  ∀ n, (P5541370103665688224.a n : ℤ) = A389199 (n + 1)

end A389199

