import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A329000: a(n) is the least positive number which yields a multiple of n when its binary digit string, S(n), is read in any numeric base; a(n) is displayed in base 10.

The programs for A329000, there is no canonical definition to state claims against.
-/

/-! ## A329000.P14143959472280820206

`A329339(record[A048379(n)])`
-/

namespace A329000.P14143959472280820206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048379 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329339 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A329000.P14143959472280820206

/-! ## A329000.P16385900928957155049

`A329339(n+1)^A001221(4^n)`
-/

namespace A329000.P16385900928957155049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329339 (n + 1) : ℚ) ^ (A001221 (4 ^ n) : ℤ)

end

end A329000.P16385900928957155049

/-!
# A329003: Numbers k such that the coefficient of x^k in the expansion of Product_{j>=2} (1 - x^Fibonacci(j)) is zero.

The programs for A329003, there is no canonical definition to state claims against.
-/

/-! ## A329003.P16816867588631670651

`eq[0, A093996(n)]`
-/

namespace A329003.P16816867588631670651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093996 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A329003.P16816867588631670651

/-! ## A329003.P3898776747217603768

`eq[A093997(n), A093998(n)]`
-/

namespace A329003.P3898776747217603768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093997 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093998 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A329003.P3898776747217603768

/-! ## A329003.P12213014855133958214

`eq[0, A000119(n)%2]`
-/

namespace A329003.P12213014855133958214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000119 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A329003.P12213014855133958214

/-! ## A329003.P9952436966981828707

`eq[0, A000035(A000119(n))]`
-/

namespace A329003.P9952436966981828707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000119 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A329003.P9952436966981828707

/-! ## A329003.P6230940307605842353

`eq[2, A020639(A000119(n)²)]`
-/

namespace A329003.P6230940307605842353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000119 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A329003.P6230940307605842353

/-! ## A329003.P3227423744173878659

`lt[2, A020639(A000119(n)+1)]`
-/

namespace A329003.P3227423744173878659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000119 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A329003.P3227423744173878659

/-! ## A329003.P5329254242175055474

`lt[(A000121(n)-a(n-1))%2, 1]` with `a(0)=1, a(1)=1`
-/

namespace A329003.P5329254242175055474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Int.tmod (A000121 n - f1 (n - 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A329003.P5329254242175055474

/-! ## A329003.P15048439796468712375

`comp[A151661(n+1)]`
-/

namespace A329003.P15048439796468712375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151661 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A329003.P15048439796468712375

/-!
# A329004: a(n) is the largest index in [n] that maximizes tau.

The programs for A329004, there is no canonical definition to state claims against.
-/

/-! ## A329004.P12799864538051907124

`n+1-A369183(n+1)`
-/

namespace A329004.P12799864538051907124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A369183 (n + 1)

end

end A329004.P12799864538051907124

/-! ## A329004.P17292669018421399346

`1-A369183(1+n)+n`
-/

namespace A329004.P17292669018421399346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A369183 (1 + n) + (n : ℤ)

end

end A329004.P17292669018421399346

/-! ## A329004.P18121841067732751562

`fp[A112275(n+1)-1]+1`
-/

namespace A329004.P18121841067732751562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112275 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A329004.P18121841067732751562

/-! ## A329004.P16423132147179785319

`A067128(∑[char[A067128(n+1)-1]])`
-/

namespace A329004.P16423132147179785319
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A329004.P16423132147179785319

/-! ## A329004.P12666412909304416169

`abs(A369183(n+1)+A001478(n+1))`
-/

namespace A329004.P12666412909304416169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A369183 (n + 1) + A001478 (n + 1)|

end

end A329004.P12666412909304416169

/-!
# A329005: a(n) = p(0,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(2) as in A327320.

The programs for A329005, the canonical program `A329005.P16125171765231099424` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329005 has offset 1).

The definition of A329005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329005.P16125171765231099424

`abs(∑[(-2)^n]/3^val(n+1, 3))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329005

/-- `abs(∑[(-2)^n]/3^val(n+1, 3))` -/
def P16125171765231099424.Spec : Prop :=
  ∀ n, P16125171765231099424.a n = (A329005 (n + 1) : ℚ)

end A329005

/-! ## A329005.P12129680604586143746

`ceil(∑[2^n]/3^(val(n+1, 3)+1))`
-/

namespace A329005.P12129680604586143746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (3 ^ (SequenceMachineLib.valuation (n + 1) 3 + 1) : ℚ)⌉

end

end A329005.P12129680604586143746

namespace A329005

/-- `ceil(∑[2^n]/3^(val(n+1, 3)+1))` -/
def P12129680604586143746.Spec : Prop :=
  ∀ n, P12129680604586143746.a n = A329005 (n + 1)

end A329005

/-! ## A329005.P3236602005946458817

`Δ[floor(∑[2^n/3])]/3^val(n+1, 3)`
-/

namespace A329005.P3236602005946458817
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ)

end

end A329005.P3236602005946458817

namespace A329005

/-- `Δ[floor(∑[2^n/3])]/3^val(n+1, 3)` -/
def P3236602005946458817.Spec : Prop :=
  ∀ n, P3236602005946458817.a n = (A329005 (n + 1) : ℚ)

end A329005

/-! ## A329005.P3849776653739294613

`floor((∑[2^n]+2)/3^(val(n+1, 3)+1))`
-/

namespace A329005.P3849776653739294613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℕ) : ℚ) / (3 ^ (SequenceMachineLib.valuation (n + 1) 3 + 1) : ℚ)⌋

end

end A329005.P3849776653739294613

namespace A329005

/-- `floor((∑[2^n]+2)/3^(val(n+1, 3)+1))` -/
def P3849776653739294613.Spec : Prop :=
  ∀ n, P3849776653739294613.a n = A329005 (n + 1)

end A329005

/-! ## A329005.P13060545822536458817

`gcd(A077925(n), A329006(n+1))`
-/

namespace A329005.P13060545822536458817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A077925 n) (A329006 (n + 1))

end

end A329005.P13060545822536458817

namespace A329005

/-- `gcd(A077925(n), A329006(n+1))` -/
def P13060545822536458817.Spec : Prop :=
  ∀ n, (P13060545822536458817.a n : ℤ) = A329005 (n + 1)

end A329005

/-! ## A329005.P2775290379790156085

`A327320(∑[n]+1)`
-/

namespace A329005.P2775290379790156085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327320 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329005.P2775290379790156085

namespace A329005

/-- `A327320(∑[n]+1)` -/
def P2775290379790156085.Spec : Prop :=
  ∀ n, P2775290379790156085.a n = A329005 (n + 1)

end A329005

/-!
# A329006: a(n) = p(1,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(2) as in A327320.

The programs for A329006, the canonical program `A329006.P7470807437295010792` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329006 has offset 1).

The definition of A329006 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329006.P7470807437295010792

`A059990(2*(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A329006

/-- `A059990(2*(n+1))` -/
def P7470807437295010792.Spec : Prop :=
  ∀ n, P7470807437295010792.a n = A329006 (n + 1)

theorem P7470807437295010792.correct : P7470807437295010792.Spec := by
  intro n
  simp only [A329006, Nat.add_sub_cancel]

end A329006

/-! ## A329006.P12221837302389481492

`A329005(2*(n+1))`
-/

namespace A329006.P12221837302389481492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329005 (2 * (n + 1))

end

end A329006.P12221837302389481492

namespace A329006

/-- `A329005(2*(n+1))` -/
def P12221837302389481492.Spec : Prop :=
  ∀ n, P12221837302389481492.a n = A329006 (n + 1)

end A329006

/-! ## A329006.P9305383180140132125

`∑{d}[2*(n+1), #*A060480(#)]`
-/

namespace A329006.P9305383180140132125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A060480 d

end

end A329006.P9305383180140132125

namespace A329006

/-- `∑{d}[2*(n+1), #*A060480(#)]` -/
def P9305383180140132125.Spec : Prop :=
  ∀ n, P9305383180140132125.a n = A329006 (n + 1)

end A329006

/-! ## A329006.P11117580224741920887

`∑[A000302(n)]/3^val(n+1, 3)`
-/

namespace A329006.P11117580224741920887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ)

end

end A329006.P11117580224741920887

namespace A329006

/-- `∑[A000302(n)]/3^val(n+1, 3)` -/
def P11117580224741920887.Spec : Prop :=
  ∀ n, P11117580224741920887.a n = (A329006 (n + 1) : ℚ)

end A329006

/-! ## A329006.P1446416341834461294

`A001045(2*(n+1))/3^val(n+1, 3)`
-/

namespace A329006.P1446416341834461294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001045 (2 * (n + 1)) : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ)

end

end A329006.P1446416341834461294

namespace A329006

/-- `A001045(2*(n+1))/3^val(n+1, 3)` -/
def P1446416341834461294.Spec : Prop :=
  ∀ n, P1446416341834461294.a n = (A329006 (n + 1) : ℚ)

end A329006

/-! ## A329006.P8502032915905298979

`A001045(2*(n+1))/A038500(n+1)`
-/

namespace A329006.P8502032915905298979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001045 (2 * (n + 1)) : ℚ) / (A038500 (n + 1) : ℚ)

end

end A329006.P8502032915905298979

namespace A329006

/-- `A001045(2*(n+1))/A038500(n+1)` -/
def P8502032915905298979.Spec : Prop :=
  ∀ n, P8502032915905298979.a n = (A329006 (n + 1) : ℚ)

end A329006

/-! ## A329006.P6894357934656701620

`A327320(A130883(n+1))`
-/

namespace A329006.P6894357934656701620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327320 (A130883 (n + 1)).toNat

end

end A329006.P6894357934656701620

namespace A329006

/-- `A327320(A130883(n+1))` -/
def P6894357934656701620.Spec : Prop :=
  ∀ n, P6894357934656701620.a n = A329006 (n + 1)

end A329006

/-!
# A329007: a(n) = p(2,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(2) as in A327320.

The programs for A329007, the canonical program `A329007.P10860584110608907465` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329007 has offset 1).

The definition of A329007 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329007.P10860584110608907465

`3^n*∑[2^n]/3^val(n+1, 3)`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329007

/-- `3^n*∑[2^n]/3^val(n+1, 3)` -/
def P10860584110608907465.Spec : Prop :=
  ∀ n, P10860584110608907465.a n = (A329007 (n + 1) : ℚ)

end A329007

/-! ## A329007.P7165810600037221012

`3^n*∑[2^n]/A038500(n+1)`
-/

namespace A329007.P7165810600037221012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) / (A038500 (n + 1) : ℚ)

end

end A329007.P7165810600037221012

namespace A329007

/-- `3^n*∑[2^n]/A038500(n+1)` -/
def P7165810600037221012.Spec : Prop :=
  ∀ n, P7165810600037221012.a n = (A329007 (n + 1) : ℚ)

end A329007

/-! ## A329007.P807212875921934067

`A016137(n)/A051176(A074724(n+1))`
-/

namespace A329007.P807212875921934067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016137 n : ℚ) / (A051176 (A074724 (n + 1)).toNat : ℚ)

end

end A329007.P807212875921934067

namespace A329007

/-- `A016137(n)/A051176(A074724(n+1))` -/
def P807212875921934067.Spec : Prop :=
  ∀ n, P807212875921934067.a n = (A329007 (n + 1) : ℚ)

end A329007

/-!
# A329008: a(n) = p(0,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3) as in A327321.

The programs for A329008, the canonical program `A329008.P4665706162119701224` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329008 has offset 1).

The definition of A329008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329008.P4665706162119701224

`ceil(∑[3^n]/(xor(n, n+1)+1))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329008

/-- `ceil(∑[3^n]/(xor(n, n+1)+1))` -/
def P4665706162119701224.Spec : Prop :=
  ∀ n, P4665706162119701224.a n = A329008 (n + 1)

theorem P4665706162119701224.correct : P4665706162119701224.Spec := by
  intro n
  simp only [A329008, Nat.add_sub_cancel]

end A329008

/-! ## A329008.P15080948437707973061

`round(∑[3^n]/(xor(n, n+1)+1))`
-/

namespace A329008.P15080948437707973061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))

end

end A329008.P15080948437707973061

namespace A329008

/-- `round(∑[3^n]/(xor(n, n+1)+1))` -/
def P15080948437707973061.Spec : Prop :=
  ∀ n, P15080948437707973061.a n = A329008 (n + 1)

end A329008

/-! ## A329008.P7712005747928227573

`∑[(-3)^n]/xor(1, and(n, n+1)-n)`
-/

namespace A329008.P7712005747928227573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (Int.xor 1 ((Nat.land n (n + 1) : ℤ) - (n : ℤ)) : ℚ)

end

end A329008.P7712005747928227573

namespace A329008

/-- `∑[(-3)^n]/xor(1, and(n, n+1)-n)` -/
def P7712005747928227573.Spec : Prop :=
  ∀ n, P7712005747928227573.a n = (A329008 (n + 1) : ℚ)

end A329008

/-! ## A329008.P15094244346214046002

`∑[abs((-3)^n+1)]/(xor(n, n+1)+1)`
-/

namespace A329008.P15094244346214046002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(-3) ^ n + 1|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)

end

end A329008.P15094244346214046002

namespace A329008

/-- `∑[abs((-3)^n+1)]/(xor(n, n+1)+1)` -/
def P15094244346214046002.Spec : Prop :=
  ∀ n, P15094244346214046002.a n = (A329008 (n + 1) : ℚ)

end A329008

/-! ## A329008.P13563076611280713961

`A327321(∑[n]+1)`
-/

namespace A329008.P13563076611280713961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327321 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329008.P13563076611280713961

namespace A329008

/-- `A327321(∑[n]+1)` -/
def P13563076611280713961.Spec : Prop :=
  ∀ n, P13563076611280713961.a n = A329008 (n + 1)

end A329008

/-!
# A329009: a(n) = p(1,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3) as in A327321.

The programs for A329009, the canonical program `A329009.P8846123619679108642` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329009 has offset 1).

The definition of A329009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329009.P8846123619679108642

`2^(n-A001511(n+1))*(3^(n+1)-1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A329009

/-- `2^(n-A001511(n+1))*(3^(n+1)-1)` -/
def P8846123619679108642.Spec : Prop :=
  ∀ n, P8846123619679108642.a n = (A329009 (n + 1) : ℚ)

end A329009

/-! ## A329009.P6167184035452256037

`lcm(4^∑[n%2], record[A140313(n)])`
-/

namespace A329009.P6167184035452256037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140313 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (4 ^ (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A329009.P6167184035452256037

namespace A329009

/-- `lcm(4^∑[n%2], record[A140313(n)])` -/
def P6167184035452256037.Spec : Prop :=
  ∀ n, (P6167184035452256037.a n : ℤ) = A329009 (n + 1)

end A329009

/-! ## A329009.P3978027272768367501

`lcm(∑[A000244(n)], A056450(n))`
-/

namespace A329009.P3978027272768367501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A056450 n)

end

end A329009.P3978027272768367501

namespace A329009

/-- `lcm(∑[A000244(n)], A056450(n))` -/
def P3978027272768367501.Spec : Prop :=
  ∀ n, (P3978027272768367501.a n : ℤ) = A329009 (n + 1)

end A329009

/-! ## A329009.P1347795447413411836

`∑[A000244(n)]*A084623(n+1)`
-/

namespace A329009.P1347795447413411836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A084623 (n + 1)

end

end A329009.P1347795447413411836

namespace A329009

/-- `∑[A000244(n)]*A084623(n+1)` -/
def P1347795447413411836.Spec : Prop :=
  ∀ n, P1347795447413411836.a n = A329009 (n + 1)

end A329009

/-! ## A329009.P10999179231719486595

`record[A140313(n)]*A084623(n+1)`
-/

namespace A329009.P10999179231719486595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140313 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A084623 (n + 1)

end

end A329009.P10999179231719486595

namespace A329009

/-- `record[A140313(n)]*A084623(n+1)` -/
def P10999179231719486595.Spec : Prop :=
  ∀ n, P10999179231719486595.a n = A329009 (n + 1)

end A329009

/-! ## A329009.P8540112445805117546

`∑[A038754(2*n)]*A084623(n+1)`
-/

namespace A329009.P8540112445805117546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A084623 (n + 1)

end

end A329009.P8540112445805117546

namespace A329009

/-- `∑[A038754(2*n)]*A084623(n+1)` -/
def P8540112445805117546.Spec : Prop :=
  ∀ n, P8540112445805117546.a n = A329009 (n + 1)

end A329009

/-!
# A329010: a(n) = p(2,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3) as in A327321.

The programs for A329010, the canonical program `A329010.P8378662535212093943` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329010 has offset 1).

The definition of A329010 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329010.P8378662535212093943

`A016163(n)/A006519(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A329010

/-- `A016163(n)/A006519(n+1)` -/
def P8378662535212093943.Spec : Prop :=
  ∀ n, P8378662535212093943.a n = (A329010 (n + 1) : ℚ)

end A329010

/-! ## A329010.P3932154986512920009

`A016163(n)/A011782(A001511(n+1))`
-/

namespace A329010.P3932154986512920009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016163 n : ℚ) / (A011782 (A001511 (n + 1)).toNat : ℚ)

end

end A329010.P3932154986512920009

namespace A329010

/-- `A016163(n)/A011782(A001511(n+1))` -/
def P3932154986512920009.Spec : Prop :=
  ∀ n, P3932154986512920009.a n = (A329010 (n + 1) : ℚ)

end A329010

/-! ## A329010.P10058876720306378977

`A016163(n)/gcd(A001018(n), A016163(n))`
-/

namespace A329010.P10058876720306378977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016163 n : ℚ) / (Int.gcd (A001018 n) (A016163 n) : ℚ)

end

end A329010.P10058876720306378977

namespace A329010

/-- `A016163(n)/gcd(A001018(n), A016163(n))` -/
def P10058876720306378977.Spec : Prop :=
  ∀ n, P10058876720306378977.a n = (A329010 (n + 1) : ℚ)

end A329010

/-! ## A329010.P17006979362795316062

`A016163(n)/∑{d}[A001511(n+1), A000740(#)]`
-/

namespace A329010.P17006979362795316062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016163 n : ℚ) / ((∑ d ∈ Nat.divisors (f1 n).natAbs, A000740 d : ℤ) : ℚ)

end

end A329010.P17006979362795316062

namespace A329010

/-- `A016163(n)/∑{d}[A001511(n+1), A000740(#)]` -/
def P17006979362795316062.Spec : Prop :=
  ∀ n, P17006979362795316062.a n = (A329010 (n + 1) : ℚ)

end A329010

/-! ## A329010.P12858753007341493786

`lcm(A016163(n), A037239(n+1))/A037239(n+1)`
-/

namespace A329010.P12858753007341493786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A016163 n) (A037239 (n + 1)) : ℚ) / (A037239 (n + 1) : ℚ)

end

end A329010.P12858753007341493786

namespace A329010

/-- `lcm(A016163(n), A037239(n+1))/A037239(n+1)` -/
def P12858753007341493786.Spec : Prop :=
  ∀ n, P12858753007341493786.a n = (A329010 (n + 1) : ℚ)

end A329010

/-!
# A329011: a(n) = p(0,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(5) as in A327322.

The programs for A329011, the canonical program `A329011.P2923782427057190503` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329011 has offset 1).

The definition of A329011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329011.P2923782427057190503

`A083425(n)/A065331(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A329011

/-- `A083425(n)/A065331(n+1)` -/
def P2923782427057190503.Spec : Prop :=
  ∀ n, P2923782427057190503.a n = (A329011 (n + 1) : ℚ)

end A329011

/-! ## A329011.P11846463024511795336

`∑[A083217(n)]/A065331(n+1)`
-/

namespace A329011.P11846463024511795336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083217 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A065331 (n + 1) : ℚ)

end

end A329011.P11846463024511795336

namespace A329011

/-- `∑[A083217(n)]/A065331(n+1)` -/
def P11846463024511795336.Spec : Prop :=
  ∀ n, P11846463024511795336.a n = (A329011 (n + 1) : ℚ)

end A329011

/-! ## A329011.P15687060224566078664

`A015531(n+1)/A065331(n+1)`
-/

namespace A329011.P15687060224566078664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015531 (n + 1) : ℚ) / (A065331 (n + 1) : ℚ)

end

end A329011.P15687060224566078664

namespace A329011

/-- `A015531(n+1)/A065331(n+1)` -/
def P15687060224566078664.Spec : Prop :=
  ∀ n, P15687060224566078664.a n = (A329011 (n + 1) : ℚ)

end A329011

/-! ## A329011.P775673792460780592

`abs(A014986(n+1)/A065331(n+1))`
-/

namespace A329011.P775673792460780592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A014986 (n + 1) : ℚ) / (A065331 (n + 1) : ℚ)|

end

end A329011.P775673792460780592

namespace A329011

/-- `abs(A014986(n+1)/A065331(n+1))` -/
def P775673792460780592.Spec : Prop :=
  ∀ n, P775673792460780592.a n = (A329011 (n + 1) : ℚ)

end A329011

/-! ## A329011.P5336102894547989517

`A083425(n)/gcd(n+1, A000400(n))`
-/

namespace A329011.P5336102894547989517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083425 n : ℚ) / (Int.gcd (n + 1 : ℤ) (A000400 n) : ℚ)

end

end A329011.P5336102894547989517

namespace A329011

/-- `A083425(n)/gcd(n+1, A000400(n))` -/
def P5336102894547989517.Spec : Prop :=
  ∀ n, P5336102894547989517.a n = (A329011 (n + 1) : ℚ)

end A329011

/-! ## A329011.P14474938762638605171

`A327322(∑[n]+1)`
-/

namespace A329011.P14474938762638605171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327322 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329011.P14474938762638605171

namespace A329011

/-- `A327322(∑[n]+1)` -/
def P14474938762638605171.Spec : Prop :=
  ∀ n, P14474938762638605171.a n = A329011 (n + 1)

end A329011

/-!
# A329012: a(n) = p(1,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(5) as in A327322.

The programs for A329012, the canonical program `A329012.P9323880511641465089` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329012 has offset 1).

The definition of A329012 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329012.P9323880511641465089

`A016157(n)/A065331(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A329012

/-- `A016157(n)/A065331(n+1)` -/
def P9323880511641465089.Spec : Prop :=
  ∀ n, P9323880511641465089.a n = (A329012 (n + 1) : ℚ)

end A329012

/-! ## A329012.P16641652139587420317

`A016157(n)/gcd(n+1, A000400(n))`
-/

namespace A329012.P16641652139587420317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016157 n : ℚ) / (Int.gcd (n + 1 : ℤ) (A000400 n) : ℚ)

end

end A329012.P16641652139587420317

namespace A329012

/-- `A016157(n)/gcd(n+1, A000400(n))` -/
def P16641652139587420317.Spec : Prop :=
  ∀ n, P16641652139587420317.a n = (A329012 (n + 1) : ℚ)

end A329012

/-! ## A329012.P6989546996218856138

`A329011(n+1)/A083425(n)*A016157(n)`
-/

namespace A329012.P6989546996218856138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329011 (n + 1) : ℚ) / (A083425 n : ℚ) * (A016157 n : ℚ)

end

end A329012.P6989546996218856138

namespace A329012

/-- `A329011(n+1)/A083425(n)*A016157(n)` -/
def P6989546996218856138.Spec : Prop :=
  ∀ n, P6989546996218856138.a n = (A329012 (n + 1) : ℚ)

end A329012

/-!
# A329014: a(n) = p(0,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(6) as in A327323.

The programs for A329014, there is no canonical definition to state claims against.
-/

/-! ## A329014.P14819817161309251485

`A327323(∑[n]+1)`
-/

namespace A329014.P14819817161309251485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327323 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329014.P14819817161309251485

/-! ## A329014.P239761564614903152

`A106637(3*a(n-1))` with `a(0)=1`
-/

namespace A329014.P239761564614903152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A106637 (3 * a (n - 1)).toNat

end

end A329014.P239761564614903152

/-!
# A329015: a(n) = p(1,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(6) as in A327323.

The programs for A329015, there is no canonical definition to state claims against.
-/

/-! ## A329015.P1539505578702915476

`A016166(n)/A127296(A036676(n))`
-/

namespace A329015.P1539505578702915476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016166 n : ℚ) / (A127296 (A036676 n).toNat : ℚ)

end

end A329015.P1539505578702915476

/-! ## A329015.P18280574968763369947

`A016166(n)/A362329(A227117(n+1))`
-/

namespace A329015.P18280574968763369947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016166 n : ℚ) / (A362329 (A227117 (n + 1)).toNat : ℚ)

end

end A329015.P18280574968763369947

/-!
# A329017: a(n) = p(0,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3/2) as in A328644.

The programs for A329017, the canonical program `A329017.P5979387619708502582` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329017 has offset 1).

The definition of A329017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329017.P5979387619708502582

`∑[A102901(n)]/A060904(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A329017

/-- `∑[A102901(n)]/A060904(n+1)` -/
def P5979387619708502582.Spec : Prop :=
  ∀ n, P5979387619708502582.a n = (A329017 (n + 1) : ℚ)

end A329017

/-! ## A329017.P13836124930577148411

`A015441(n+1)/A060904(n+1)`
-/

namespace A329017.P13836124930577148411
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015441 (n + 1) : ℚ) / (A060904 (n + 1) : ℚ)

end

end A329017.P13836124930577148411

namespace A329017

/-- `A015441(n+1)/A060904(n+1)` -/
def P13836124930577148411.Spec : Prop :=
  ∀ n, P13836124930577148411.a n = (A329017 (n + 1) : ℚ)

end A329017

/-! ## A329017.P475903829920083221

`(A087451(n)-A102901(n))/A060904(n+1)`
-/

namespace A329017.P475903829920083221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087451 n - A102901 n : ℚ) / (A060904 (n + 1) : ℚ)

end

end A329017.P475903829920083221

namespace A329017

/-- `(A087451(n)-A102901(n))/A060904(n+1)` -/
def P475903829920083221.Spec : Prop :=
  ∀ n, P475903829920083221.a n = (A329017 (n + 1) : ℚ)

end A329017

/-! ## A329017.P3470442744751384702

`A328644(∑[n]+1)`
-/

namespace A329017.P3470442744751384702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328644 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329017.P3470442744751384702

namespace A329017

/-- `A328644(∑[n]+1)` -/
def P3470442744751384702.Spec : Prop :=
  ∀ n, P3470442744751384702.a n = A329017 (n + 1)

end A329017

/-! ## A329017.P13567147939846583874

`gcd(∑[A102901(n)], A329019(n+1))`
-/

namespace A329017.P13567147939846583874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A329019 (n + 1))

end

end A329017.P13567147939846583874

namespace A329017

/-- `gcd(∑[A102901(n)], A329019(n+1))` -/
def P13567147939846583874.Spec : Prop :=
  ∀ n, (P13567147939846583874.a n : ℤ) = A329017 (n + 1)

end A329017

/-!
# A329018: a(n) = p(1,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3/2) as in A328644.

The programs for A329018, the canonical program `A329018.P3934892139956618711` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329018 has offset 1).

The definition of A329018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329018.P3934892139956618711

`∑[A000400(n)]/A060904(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A329018

/-- `∑[A000400(n)]/A060904(n+1)` -/
def P3934892139956618711.Spec : Prop :=
  ∀ n, P3934892139956618711.a n = (A329018 (n + 1) : ℚ)

end A329018

/-! ## A329018.P8368834499943439885

`A003464(n+1)/A060904(n+1)`
-/

namespace A329018.P8368834499943439885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003464 (n + 1) : ℚ) / (A060904 (n + 1) : ℚ)

end

end A329018.P8368834499943439885

namespace A329018

/-- `A003464(n+1)/A060904(n+1)` -/
def P8368834499943439885.Spec : Prop :=
  ∀ n, P8368834499943439885.a n = (A329018 (n + 1) : ℚ)

end A329018

/-!
# A329019: a(n) = p(2,n), where p(x,n) is the strong divisibility sequence of polynomials based on sqrt(3/2) as in A328644.

The programs for A329019, the canonical program `A329019.P12630573637329410270` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329019 has offset 1).

The definition of A329019 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329019.P12630573637329410270

`A329017(2*(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A329019

/-- `A329017(2*(n+1))` -/
def P12630573637329410270.Spec : Prop :=
  ∀ n, P12630573637329410270.a n = A329019 (n + 1)

theorem P12630573637329410270.correct : P12630573637329410270.Spec := by
  intro n
  simp only [A329019, Nat.add_sub_cancel]

end A329019

/-! ## A329019.P4333086350951465583

`A015441(2*(n+1))/A060904(n+1)`
-/

namespace A329019.P4333086350951465583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015441 (2 * (n + 1)) : ℚ) / (A060904 (n + 1) : ℚ)

end

end A329019.P4333086350951465583

namespace A329019

/-- `A015441(2*(n+1))/A060904(n+1)` -/
def P4333086350951465583.Spec : Prop :=
  ∀ n, P4333086350951465583.a n = (A329019 (n + 1) : ℚ)

end A329019

/-! ## A329019.P6869057673788822839

`(A087451(2*n+1)-A102901(2*n+1))/A060904(n+1)`
-/

namespace A329019.P6869057673788822839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087451 (2 * n + 1) - A102901 (2 * n + 1) : ℚ) / (A060904 (n + 1) : ℚ)

end

end A329019.P6869057673788822839

namespace A329019

/-- `(A087451(2*n+1)-A102901(2*n+1))/A060904(n+1)` -/
def P6869057673788822839.Spec : Prop :=
  ∀ n, P6869057673788822839.a n = (A329019 (n + 1) : ℚ)

end A329019

/-! ## A329019.P14303857966044053227

`A328644(A130883(n+1))`
-/

namespace A329019.P14303857966044053227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328644 (A130883 (n + 1)).toNat

end

end A329019.P14303857966044053227

namespace A329019

/-- `A328644(A130883(n+1))` -/
def P14303857966044053227.Spec : Prop :=
  ∀ n, P14303857966044053227.a n = A329019 (n + 1)

end A329019

/-!
# A329020: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(n,k) is the constant term in the expansion of ( Sum_{j=1..k} x_j^(2*j-1) + x_j^(-(2*j-1)) )^(2*n).

The programs for A329020, there is no canonical definition to state claims against.
-/

/-! ## A329020.P6992998115920266399

`A138234(A287318(n))`
-/

namespace A329020.P6992998115920266399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138234 (A287318 n).toNat

end

end A329020.P6992998115920266399

/-! ## A329020.P8000729079979023163

`lcm(A003992(n), A012265(A059300(n)))`
-/

namespace A329020.P8000729079979023163
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A003992 n) (A012265 (A059300 n).toNat)

end

end A329020.P8000729079979023163

/-! ## A329020.P13081980445956412683

`A287318(n)+A096794(A199986(A119326(n)))`
-/

namespace A329020.P13081980445956412683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287318 n + A096794 (A199986 (A119326 n).toNat).toNat

end

end A329020.P13081980445956412683

/-!
# A329021: a(n) is the constant term in the expansion of ( Sum_{k=1..n} x_k^(2*k-1) + x_k^(-(2*k-1)) )^(2*n).

The programs for A329021, there is no canonical definition to state claims against.
-/

/-! ## A329021.P10807343965783199184

`A077045(2*n)`
-/

namespace A329021.P10807343965783199184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077045 (2 * n)

end

end A329021.P10807343965783199184

/-! ## A329021.P18092258246069733331

`A329020(∑[4*n])`
-/

namespace A329021.P18092258246069733331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A329021.P18092258246069733331

/-! ## A329021.P6491588369115312117

`A077042(4*C(Δ[n²], 2))`
-/

namespace A329021.P6491588369115312117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077042 (4 * Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2)

end

end A329021.P6491588369115312117

/-! ## A329021.P264560671840506199

`A163269(A140064(n))`
-/

namespace A329021.P264560671840506199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163269 (A140064 n).toNat

end

end A329021.P264560671840506199

/-!
# A329022: Squares visited by a knight moving on a diagonal spiral numbered board and moving to the lowest available unvisited square at each step.

The programs for A329022, there is no canonical definition to state claims against.
-/

/-! ## A329022.P797724207837600311

`A397183(n)+1`
-/

namespace A329022.P797724207837600311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397183 n + 1

end

end A329022.P797724207837600311

/-! ## A329022.P8807932923410148042

`A317105(n)/2+1`
-/

namespace A329022.P8807932923410148042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317105 n : ℚ) / 2 + 1

end

end A329022.P8807932923410148042

/-! ## A329022.P10085703331104251952

`ceil(A317106(1+n)/2)`
-/

namespace A329022.P10085703331104251952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A317106 (1 + n) : ℚ) / 2⌉

end

end A329022.P10085703331104251952

/-! ## A329022.P16524387542442368938

`(A317106(n+1)+1)/2`
-/

namespace A329022.P16524387542442368938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317106 (n + 1) + 1 : ℚ) / 2

end

end A329022.P16524387542442368938

/-! ## A329022.P1994202828127998088

`A008619(A317105(n))`
-/

namespace A329022.P1994202828127998088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A317105 n).toNat

end

end A329022.P1994202828127998088

/-! ## A329022.P14273639402447634138

`A000463(A317105(n)+1)`
-/

namespace A329022.P14273639402447634138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A317105 n + 1).toNat

end

end A329022.P14273639402447634138

/-! ## A329022.P8970350165040220818

`A004524(A317105(n)+3)`
-/

namespace A329022.P8970350165040220818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A317105 n + 3).toNat

end

end A329022.P8970350165040220818

/-!
# A329023: Number of length-n ternary words having at most 5 palindromic subwords (including the empty word).

The programs for A329023, the canonical program `A329023.P6064614357364525899` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329023 has offset 0).

The definition of A329023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329023.P6064614357364525899

`a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=81, a(5)=42, a(6)=54, a(7)=66, a(8)=78`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329023

/-- `a(n-3)+a(n-4)` -/
def P6064614357364525899.Spec : Prop :=
  ∀ n, (P6064614357364525899.a n : ℤ) = A329023 n

theorem P6064614357364525899.correct : P6064614357364525899.Spec := by
  intro n
  simp only [A329023]

end A329023

/-! ## A329023.P10691632685477305674

`ogf((1+3x+9x^2+26x^3+77x^4+30x^5+18x^6-42x^7-45x^8)/(1-x^3-x^4))`
-/

namespace A329023.P10691632685477305674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 9, 26, 77, 30, 18, -42, -45] [1, 0, 0, -1, -1] n

end

end A329023.P10691632685477305674

namespace A329023

/-- `ogf((1+3x+9x^2+26x^3+77x^4+30x^5+18x^6-42x^7-45x^8)/(1-x^3-x^4))` -/
def P10691632685477305674.Spec : Prop :=
  ∀ n, P10691632685477305674.a n = A329023 n

/-- Found by the tactic `generating_function`. -/
theorem P10691632685477305674.correct : P10691632685477305674.Spec := by
  sequence_tactic Tactics.generating_function [A329023] [A329023.P10691632685477305674.a, A329023.P6064614357364525899.a] [] {numerator := [1, 3, 9, 26, 77, 30, 18, -42, -45], denominator := [1, 0, 0, -1, -1], expansion := "program", seeds := 9, shifts := [3, 4], features := []}

end A329023

/-!
# A329024: Constant term in the expansion of ((x^3 + x + 1/x + 1/x^3)*(y^3 + y + 1/y + 1/y^3) - (x + 1/x)*(y + 1/y))^(2*n).

The programs for A329024, there is no canonical definition to state claims against.
-/

/-! ## A329024.P16355169791071276572

`A329066(∑[n+1]+1)`
-/

namespace A329024.P16355169791071276572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329066 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A329024.P16355169791071276572

/-! ## A329024.P15725431515092012543

`A329078(A100037(n+2))`
-/

namespace A329024.P15725431515092012543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A100037 (n + 2)).toNat

end

end A329024.P15725431515092012543

/-! ## A329024.P15401376015816510855

`record[A329078(A167614(n+1))]`
-/

namespace A329024.P15401376015816510855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A167614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329024.P15401376015816510855

/-! ## A329024.P9776613134661815960

`record[A329078(A057944(n)+3)]`
-/

namespace A329024.P9776613134661815960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A057944 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329024.P9776613134661815960

/-! ## A329024.P5443865421932278412

`record[A329078(A167499(n)+n)]`
-/

namespace A329024.P5443865421932278412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A167499 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329024.P5443865421932278412

/-!
# A329025: If n = Product (p_j^k_j) then a(n) = concatenation (pi(p_j)), where pi = A000720.

The programs for A329025, there is no canonical definition to state claims against.
-/

/-! ## A329025.P14145573028450064351

`A087712(∏{p}[n+1, #])%(7^n)`
-/

namespace A329025.P14145573028450064351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087712 (∏ p ∈ Nat.primeFactors (f1 n), p)) (7 ^ n : ℤ)

end

end A329025.P14145573028450064351

/-! ## A329025.P3716398373912500279

`A087712(∏{p}[n+1, #])-A000007(n)`
-/

namespace A329025.P3716398373912500279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (∏ p ∈ Nat.primeFactors (f1 n), p) - A000007 n

end

end A329025.P3716398373912500279

/-! ## A329025.P929060755882095707

`and(A000225(n), A087712(∏{p}[n+1, #]))`
-/

namespace A329025.P929060755882095707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000225 n) (A087712 (∏ p ∈ Nat.primeFactors (f1 n), p))

end

end A329025.P929060755882095707

/-! ## A329025.P7084908724662451911

`A087712(∏{p}[n+1, #])-A010051(2*(n+1))`
-/

namespace A329025.P7084908724662451911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (∏ p ∈ Nat.primeFactors (f1 n), p) - A010051 (2 * (n + 1))

end

end A329025.P7084908724662451911

/-! ## A329025.P1354779973780368087

`A087712(A007947(n+1))-A000007(n)`
-/

namespace A329025.P1354779973780368087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (A007947 (n + 1)).toNat - A000007 n

end

end A329025.P1354779973780368087

/-! ## A329025.P3343643727392903413

`A087712(A007947(n+1))-A151909(n)`
-/

namespace A329025.P3343643727392903413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (A007947 (n + 1)).toNat - A151909 n

end

end A329025.P3343643727392903413

/-! ## A329025.P9022720836060660237

`A087712(A007947(n+1))-A355449(2*n)`
-/

namespace A329025.P9022720836060660237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (A007947 (n + 1)).toNat - A355449 (2 * n)

end

end A329025.P9022720836060660237

/-!
# A329027: The least missing digit in the primorial base expansion of n. Only significant digits are considered, as the leading zeros are ignored.

The programs for A329027, the canonical program `A329027.P8604329334091328745` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329027 has offset 1).

The definition of A329027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 598 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329027.P8604329334091328745

`A276084(∏{digits}[A049345(n+1), A000040(#+1)])`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A329027

/-- `A276084(∏{digits}[A049345(n+1), A000040(#+1)])` -/
def P8604329334091328745.Spec : Prop :=
  ∀ n, P8604329334091328745.a n = A329027 (n + 1)

theorem P8604329334091328745.correct : P8604329334091328745.Spec := by
  intro n
  simp only [A329027, Nat.add_sub_cancel]

end A329027

/-! ## A329027.P12349263440399005432

`A067898(A049345(n+1))`
-/

namespace A329027.P12349263440399005432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067898 (A049345 (n + 1)).toNat

end

end A329027.P12349263440399005432

namespace A329027

/-- `A067898(A049345(n+1))` -/
def P12349263440399005432.Spec : Prop :=
  ∀ n, P12349263440399005432.a n = A329027 (n + 1)

end A329027

/-! ## A329027.P4939687306860593971

`A212193(A187829(n+1)+A065033(n))`
-/

namespace A329027.P4939687306860593971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 (A187829 (n + 1) + A065033 n).toNat

end

end A329027.P4939687306860593971

namespace A329027

/-- `A212193(A187829(n+1)+A065033(n))` -/
def P4939687306860593971.Spec : Prop :=
  ∀ n, P4939687306860593971.a n = A329027 (n + 1)

end A329027

/-! ## A329027.P15610544348028643295

`A170906(A001632(n+5))%A167447(n+3)`
-/

namespace A329027.P15610544348028643295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A170906 (A001632 (n + 5)).toNat) (A167447 (n + 3))

end

end A329027.P15610544348028643295

namespace A329027

/-- `A170906(A001632(n+5))%A167447(n+3)` -/
def P15610544348028643295.Spec : Prop :=
  ∀ n, P15610544348028643295.a n = A329027 (n + 1)

end A329027

/-! ## A329027.P10685038644769580220

`A285936(A211032(n+2))`
-/

namespace A329027.P10685038644769580220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285936 ((A211032 (n + 2)).toNat + 10)

end

end A329027.P10685038644769580220

namespace A329027

/-- `A285936(A211032(n+2))` -/
def P10685038644769580220.Spec : Prop :=
  ∀ n, P10685038644769580220.a n = A329027 (n + 1)

end A329027

/-!
# A329028: The least missing nonzero digit in the primorial base expansion of n.

The programs for A329028, the canonical program `A329028.P13478774231691289180` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329028 has offset 0).

The definition of A329028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329028.P13478774231691289180

`A257993(A328835(n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329028

/-- `A257993(A328835(n))` -/
def P13478774231691289180.Spec : Prop :=
  ∀ n, P13478774231691289180.a n = A329028 n

theorem P13478774231691289180.correct : P13478774231691289180.Spec := by
  intro n
  simp only [A329028]

end A329028

/-! ## A329028.P9479241091928250988

`A134193(A276086(n))`
-/

namespace A329028.P9479241091928250988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134193 (A276086 n).toNat

end

end A329028.P9479241091928250988

namespace A329028

/-- `A134193(A276086(n))` -/
def P9479241091928250988.Spec : Prop :=
  ∀ n, P9479241091928250988.a n = A329028 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9479241091928250988.correct : P9479241091928250988.Spec := by
  sequence_tactic Tactics.offset_window_closers [A329028] [A329028.P9479241091928250988.a, A329028.P13478774231691289180.a] []

end A329028

/-! ## A329028.P8522914849098585261

`A028310(A353512(n)/A028310(n))`
-/

namespace A329028.P8522914849098585261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.roundAway ((A353512 n : ℚ) / (A028310 n : ℚ))).toNat

end

end A329028.P8522914849098585261

namespace A329028

/-- `A028310(A353512(n)/A028310(n))` -/
def P8522914849098585261.Spec : Prop :=
  ∀ n, P8522914849098585261.a n = A329028 n

end A329028

/-! ## A329028.P4670041125806572780

`A322584(∏{p}[A328835(n), #])`
-/

namespace A329028.P4670041125806572780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328835 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322584 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A329028.P4670041125806572780

namespace A329028

/-- `A322584(∏{p}[A328835(n), #])` -/
def P4670041125806572780.Spec : Prop :=
  ∀ n, P4670041125806572780.a n = A329028 n

end A329028

/-! ## A329028.P8533047727808640358

`A008486(A353512(n))/A008486(n)`
-/

namespace A329028.P8533047727808640358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008486 (A353512 n).toNat : ℚ) / (A008486 n : ℚ)

end

end A329028.P8533047727808640358

namespace A329028

/-- `A008486(A353512(n))/A008486(n)` -/
def P8533047727808640358.Spec : Prop :=
  ∀ n, P8533047727808640358.a n = (A329028 n : ℚ)

end A329028

/-! ## A329028.P12923781932527768125

`A261794(A049345(n))`
-/

namespace A329028.P12923781932527768125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261794 (A049345 n).toNat

end

end A329028.P12923781932527768125

namespace A329028

/-- `A261794(A049345(n))` -/
def P12923781932527768125.Spec : Prop :=
  ∀ n, P12923781932527768125.a n = A329028 n

end A329028

/-! ## A329028.P2045765453775270951

`A341514(A328835(n)²)+1`
-/

namespace A329028.P2045765453775270951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341514 (A328835 n ^ 2).toNat + 1

end

end A329028.P2045765453775270951

namespace A329028

/-- `A341514(A328835(n)²)+1` -/
def P2045765453775270951.Spec : Prop :=
  ∀ n, P2045765453775270951.a n = A329028 n

end A329028

/-!
# A329029: a(n) = A069359(A276086(n)), where A276086 is the primorial base exp-function and A069359(n) = n * Sum_{p|n} 1/p.

The programs for A329029, the canonical program `A329029.P9265916596987507697` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329029 has offset 0).

The definition of A329029 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A069359(A276086(n))` (program `A329029.P9265916596987507697`, by `A329029.P9265916596987507697.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A329029.P2589642118807065538

`A328572(n)*A329031(n)`
-/

namespace A329029.P2589642118807065538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n * A329031 n

end

end A329029.P2589642118807065538

namespace A329029

/-- `A328572(n)*A329031(n)` -/
def P2589642118807065538.Spec : Prop :=
  ∀ n, P2589642118807065538.a n = A329029 n

end A329029

/-! ## A329029.P9265916596987507697

`A069359(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A329029

/-- `A069359(A276086(n))` -/
def P9265916596987507697.Spec : Prop :=
  ∀ n, P9265916596987507697.a n = A329029 n

theorem P9265916596987507697.correct : P9265916596987507697.Spec := by
  intro n
  simp only [A329029]

end A329029

/-! ## A329029.P1390083927521836940

`∑{p}[A328571(n), A276086(n)/#]`
-/

namespace A329029.P1390083927521836940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A276086 n : ℚ) / (p : ℚ)

end

end A329029.P1390083927521836940

namespace A329029

/-- `∑{p}[A328571(n), A276086(n)/#]` -/
def P1390083927521836940.Spec : Prop :=
  ∀ n, P1390083927521836940.a n = (A329029 n : ℚ)

end A329029

/-! ## A329029.P10408366756424673343

`A276086(A328842(n))*A329031(n)`
-/

namespace A329029.P10408366756424673343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A328842 n).toNat * A329031 n

end

end A329029.P10408366756424673343

namespace A329029

/-- `A276086(A328842(n))*A329031(n)` -/
def P10408366756424673343.Spec : Prop :=
  ∀ n, P10408366756424673343.a n = A329029 n

end A329029

/-! ## A329029.P14274428236056945674

`A327860(n)-A328571(n)*A329032(n)`
-/

namespace A329029.P14274428236056945674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A328571 n * A329032 n

end

end A329029.P14274428236056945674

namespace A329029

/-- `A327860(n)-A328571(n)*A329032(n)` -/
def P14274428236056945674.Spec : Prop :=
  ∀ n, P14274428236056945674.a n = A329029 n

end A329029

/-! ## A329029.P7616621420304260891

`A276086(n)/A328571(n)*A329031(n)`
-/

namespace A329029.P7616621420304260891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328571 n : ℚ) * (A329031 n : ℚ)

end

end A329029.P7616621420304260891

namespace A329029

/-- `A276086(n)/A328571(n)*A329031(n)` -/
def P7616621420304260891.Spec : Prop :=
  ∀ n, P7616621420304260891.a n = (A329029 n : ℚ)

end A329029

/-! ## A329029.P17473155320708396194

`A328572(n)*A340070(A276086(n)/A328572(n))`
-/

namespace A329029.P17473155320708396194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n * A340070 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat

end

end A329029.P17473155320708396194

namespace A329029

/-- `A328572(n)*A340070(A276086(n)/A328572(n))` -/
def P17473155320708396194.Spec : Prop :=
  ∀ n, P17473155320708396194.a n = A329029 n

end A329029

/-! ## A329029.P14723546540167993678

`A328572(n)*A342001(A276086(n)/A328572(n))`
-/

namespace A329029.P14723546540167993678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n * A342001 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat

end

end A329029.P14723546540167993678

namespace A329029

/-- `A328572(n)*A342001(A276086(n)/A328572(n))` -/
def P14723546540167993678.Spec : Prop :=
  ∀ n, P14723546540167993678.a n = A329029 n

end A329029

/-! ## A329029.P17901561593312577271

`A003415(A328571(n))*A328572(n)`
-/

namespace A329029.P17901561593312577271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A328571 n).toNat * A328572 n

end

end A329029.P17901561593312577271

namespace A329029

/-- `A003415(A328571(n))*A328572(n)` -/
def P17901561593312577271.Spec : Prop :=
  ∀ n, P17901561593312577271.a n = A329029 n

end A329029

/-! ## A329029.P11852843678821765630

`A003415(A276086(n)/A328572(n))*A328572(n)`
-/

namespace A329029.P11852843678821765630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat * A328572 n

end

end A329029.P11852843678821765630

namespace A329029

/-- `A003415(A276086(n)/A328572(n))*A328572(n)` -/
def P11852843678821765630.Spec : Prop :=
  ∀ n, P11852843678821765630.a n = A329029 n

end A329029

/-! ## A329029.P8498402997681319446

`A344028(A277022(n))`
-/

namespace A329029.P8498402997681319446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344028 (A277022 n).toNat

end

end A329029.P8498402997681319446

namespace A329029

/-- `A344028(A277022(n))` -/
def P8498402997681319446.Spec : Prop :=
  ∀ n, P8498402997681319446.a n = A329029 n

end A329029

/-!
# A329030: The least missing nonzero digit in the primorial base expansion of A276086(n).

The programs for A329030, the canonical program `A329030.P15729566923499223907` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329030 has offset 0).

The definition of A329030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329030.P15729566923499223907

`A329028(A276086(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A329030

/-- `A329028(A276086(n))` -/
def P15729566923499223907.Spec : Prop :=
  ∀ n, P15729566923499223907.a n = A329030 n

theorem P15729566923499223907.correct : P15729566923499223907.Spec := by
  intro n
  simp only [A329030]

end A329030

/-!
# A329031: a(n) = A327860(A328841(n)).

The programs for A329031, the canonical program `A329031.P14966194854080924690` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329031 has offset 0).

The definition of A329031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329031.P125332216864309638

`A327860(A328841(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A329031.P125332216864309638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 (A328841 n).toNat

end

end A329031.P125332216864309638

namespace A329031

/-- `A327860(A328841(n))` -/
def P125332216864309638.Spec : Prop :=
  ∀ n, P125332216864309638.a n = A329031 n

end A329031

/-! ## A329031.P14966194854080924690

`A069359(A328571(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A329031

/-- `A069359(A328571(n))` -/
def P14966194854080924690.Spec : Prop :=
  ∀ n, P14966194854080924690.a n = A329031 n

theorem P14966194854080924690.correct : P14966194854080924690.Spec := by
  intro n
  simp only [A329031]

end A329031

/-! ## A329031.P18361576125650722916

`A003415(A328571(n))`
-/

namespace A329031.P18361576125650722916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A328571 n).toNat

end

end A329031.P18361576125650722916

namespace A329031

/-- `A003415(A328571(n))` -/
def P18361576125650722916.Spec : Prop :=
  ∀ n, P18361576125650722916.a n = A329031 n

end A329031

/-! ## A329031.P18209605576250216218

`A003415(A276086(A328841(n)))`
-/

namespace A329031.P18209605576250216218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A276086 (A328841 n).toNat).toNat

end

end A329031.P18209605576250216218

namespace A329031

/-- `A003415(A276086(A328841(n)))` -/
def P18209605576250216218.Spec : Prop :=
  ∀ n, P18209605576250216218.a n = A329031 n

end A329031

/-! ## A329031.P11527792251752763178

`A329029(n-A328842(n))`
-/

namespace A329031.P11527792251752763178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329029 ((n : ℤ) - A328842 n).toNat

end

end A329031.P11527792251752763178

namespace A329031

/-- `A329029(n-A328842(n))` -/
def P11527792251752763178.Spec : Prop :=
  ∀ n, P11527792251752763178.a n = A329031 n

end A329031

/-! ## A329031.P538487816807640985

`A342002(n-A328842(n))`
-/

namespace A329031.P538487816807640985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342002 ((n : ℤ) - A328842 n).toNat

end

end A329031.P538487816807640985

namespace A329031

/-- `A342002(n-A328842(n))` -/
def P538487816807640985.Spec : Prop :=
  ∀ n, P538487816807640985.a n = A329031 n

end A329031

/-! ## A329031.P3542251699681081751

`A344760(n-A328842(n))`
-/

namespace A329031.P3542251699681081751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344760 ((n : ℤ) - A328842 n).toNat

end

end A329031.P3542251699681081751

namespace A329031

/-- `A344760(n-A328842(n))` -/
def P3542251699681081751.Spec : Prop :=
  ∀ n, P3542251699681081751.a n = A329031 n

end A329031

/-! ## A329031.P2927009697008826969

`A329029(n)/A328572(n)`
-/

namespace A329031.P2927009697008826969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329029 n : ℚ) / (A328572 n : ℚ)

end

end A329031.P2927009697008826969

namespace A329031

/-- `A329029(n)/A328572(n)` -/
def P2927009697008826969.Spec : Prop :=
  ∀ n, P2927009697008826969.a n = (A329031 n : ℚ)

end A329031

/-! ## A329031.P224486203715456462

`A340070(A276086(n)/A328572(n))`
-/

namespace A329031.P224486203715456462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340070 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat

end

end A329031.P224486203715456462

namespace A329031

/-- `A340070(A276086(n)/A328572(n))` -/
def P224486203715456462.Spec : Prop :=
  ∀ n, P224486203715456462.a n = A329031 n

end A329031

/-! ## A329031.P14973932697543028992

`A329029(n)/gcd(A276086(n), A329029(n))`
-/

namespace A329031.P14973932697543028992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329029 n : ℚ) / (Int.gcd (A276086 n) (A329029 n) : ℚ)

end

end A329031.P14973932697543028992

namespace A329031

/-- `A329029(n)/gcd(A276086(n), A329029(n))` -/
def P14973932697543028992.Spec : Prop :=
  ∀ n, P14973932697543028992.a n = (A329031 n : ℚ)

end A329031

/-! ## A329031.P7514891460438745455

`A342001(A276086(n)/A328572(n))`
-/

namespace A329031.P7514891460438745455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat

end

end A329031.P7514891460438745455

namespace A329031

/-- `A342001(A276086(n)/A328572(n))` -/
def P7514891460438745455.Spec : Prop :=
  ∀ n, P7514891460438745455.a n = A329031 n

end A329031

/-! ## A329031.P10641280473176951722

`A340070(A328571(n)²)/A328571(n)`
-/

namespace A329031.P10641280473176951722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A340070 (A328571 n ^ 2).toNat : ℚ) / (A328571 n : ℚ)

end

end A329031.P10641280473176951722

namespace A329031

/-- `A340070(A328571(n)²)/A328571(n)` -/
def P10641280473176951722.Spec : Prop :=
  ∀ n, P10641280473176951722.a n = (A329031 n : ℚ)

end A329031

/-!
# A329032: a(n) = A327860(A328842(n)).

The programs for A329032, the canonical program `A329032.P13751965331796078040` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329032 has offset 0).

The definition of A329032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329032.P10152307736674141653

`A327860(A328842(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A329032.P10152307736674141653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 (A328842 n).toNat

end

end A329032.P10152307736674141653

namespace A329032

/-- `A327860(A328842(n))` -/
def P10152307736674141653.Spec : Prop :=
  ∀ n, P10152307736674141653.a n = A329032 n

end A329032

/-! ## A329032.P13751965331796078040

`A003415(A328572(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A329032

/-- `A003415(A328572(n))` -/
def P13751965331796078040.Spec : Prop :=
  ∀ n, P13751965331796078040.a n = A329032 n

theorem P13751965331796078040.correct : P13751965331796078040.Spec := by
  intro n
  simp only [A329032]

end A329032

/-! ## A329032.P9582345523497783881

`A003415(A276086(A328842(n)))`
-/

namespace A329032.P9582345523497783881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A276086 (A328842 n).toNat).toNat

end

end A329032.P9582345523497783881

namespace A329032

/-- `A003415(A276086(A328842(n)))` -/
def P9582345523497783881.Spec : Prop :=
  ∀ n, P9582345523497783881.a n = A329032 n

end A329032

/-! ## A329032.P9214746650194029537

`A342016(A328842(n))+A328572(n)`
-/

namespace A329032.P9214746650194029537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342016 (A328842 n).toNat + A328572 n

end

end A329032.P9214746650194029537

namespace A329032

/-- `A342016(A328842(n))+A328572(n)` -/
def P9214746650194029537.Spec : Prop :=
  ∀ n, P9214746650194029537.a n = A329032 n

end A329032

/-! ## A329032.P18279793299336374003

`A342016(A328842(n))+A328575(A109613(n))`
-/

namespace A329032.P18279793299336374003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342016 (A328842 n).toNat + A328575 (A109613 n).toNat

end

end A329032.P18279793299336374003

namespace A329032

/-- `A342016(A328842(n))+A328575(A109613(n))` -/
def P18279793299336374003.Spec : Prop :=
  ∀ n, P18279793299336374003.a n = A329032 n

end A329032

/-! ## A329032.P377726761527274761

`A342016(A328842(n))+A328575(A063196(n+1))`
-/

namespace A329032.P377726761527274761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342016 (A328842 n).toNat + A328575 (A063196 (n + 1)).toNat

end

end A329032.P377726761527274761

namespace A329032

/-- `A342016(A328842(n))+A328575(A063196(n+1))` -/
def P377726761527274761.Spec : Prop :=
  ∀ n, P377726761527274761.a n = A329032 n

end A329032

/-! ## A329032.P2581886913339841127

`∑{d}[A328572(n), A300251(#)]`
-/

namespace A329032.P2581886913339841127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A329032.P2581886913339841127

namespace A329032

/-- `∑{d}[A328572(n), A300251(#)]` -/
def P2581886913339841127.Spec : Prop :=
  ∀ n, P2581886913339841127.a n = A329032 n

end A329032

/-! ## A329032.P6996442237180116109

`∑{d}[A328572(n), A348976(#)]-A328572(n)`
-/

namespace A329032.P6996442237180116109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A348976 d - A328572 n

end

end A329032.P6996442237180116109

namespace A329032

/-- `∑{d}[A328572(n), A348976(#)]-A328572(n)` -/
def P6996442237180116109.Spec : Prop :=
  ∀ n, P6996442237180116109.a n = A329032 n

end A329032

/-! ## A329032.P5065336122443945132

`A319703(2*A328572(n))`
-/

namespace A329032.P5065336122443945132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319703 (2 * A328572 n).toNat

end

end A329032.P5065336122443945132

namespace A329032

/-- `A319703(2*A328572(n))` -/
def P5065336122443945132.Spec : Prop :=
  ∀ n, P5065336122443945132.a n = A329032 n

end A329032

/-! ## A329032.P5244907914566648455

`A379967(A276086(n))`
-/

namespace A329032.P5244907914566648455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379967 (A276086 n).toNat

end

end A329032.P5244907914566648455

namespace A329032

/-- `A379967(A276086(n))` -/
def P5244907914566648455.Spec : Prop :=
  ∀ n, P5244907914566648455.a n = A329032 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5244907914566648455.correct : P5244907914566648455.Spec := by
  sequence_tactic Tactics.offset_window_closers [A329032] [A329032.P5244907914566648455.a, A329032.P13751965331796078040.a] []

end A329032

/-!
# A329033: a(n) = A003415(A122111(n)).

The programs for A329033, the canonical program `A329033.P17652981235182846265` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329033 has offset 1).

The definition of A329033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329033.P11945034032665708963

`A122111(A064989(n+1))+A105560(n+1)*a(A064989(n+1)-1)` with `a(0)=0, a(1)=1`
-/

namespace A329033.P11945034032665708963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A122111 (A064989 (n + 1)).toNat + A105560 (n + 1) * a (A064989 (n + 1) - 1).toNat

end

end A329033.P11945034032665708963

namespace A329033

/-- `A122111(A064989(n+1))+A105560(n+1)*a(A064989(n+1)-1)` -/
def P11945034032665708963.Spec : Prop :=
  ∀ n, P11945034032665708963.a n = A329033 (n + 1)

end A329033

/-! ## A329033.P17652981235182846265

`A003415(A122111(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A329033

/-- `A003415(A122111(n+1))` -/
def P17652981235182846265.Spec : Prop :=
  ∀ n, P17652981235182846265.a n = A329033 (n + 1)

theorem P17652981235182846265.correct : P17652981235182846265.Spec := by
  intro n
  simp only [A329033, Nat.add_sub_cancel]

end A329033

/-! ## A329033.P7622981546922063535

`∑{d}[A122111(n+1), A300251(#)]`
-/

namespace A329033.P7622981546922063535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A329033.P7622981546922063535

namespace A329033

/-- `∑{d}[A122111(n+1), A300251(#)]` -/
def P7622981546922063535.Spec : Prop :=
  ∀ n, P7622981546922063535.a n = A329033 (n + 1)

end A329033

/-! ## A329033.P15378643907124816507

`∑{d}[A243070(∑[4*n]+1), A300251(#)]`
-/

namespace A329033.P15378643907124816507
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243070 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A329033.P15378643907124816507

namespace A329033

/-- `∑{d}[A243070(∑[4*n]+1), A300251(#)]` -/
def P15378643907124816507.Spec : Prop :=
  ∀ n, P15378643907124816507.a n = A329033 (n + 1)

end A329033

/-! ## A329033.P12199370658673982689

`∑{d}[A354867(n+1)-A354866(n+1), A300251(#)]`
-/

namespace A329033.P12199370658673982689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354867 (n + 1) - A354866 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A329033.P12199370658673982689

namespace A329033

/-- `∑{d}[A354867(n+1)-A354866(n+1), A300251(#)]` -/
def P12199370658673982689.Spec : Prop :=
  ∀ n, P12199370658673982689.a n = A329033 (n + 1)

end A329033

/-!
# A329034: Möbius transform of A122111.

The programs for A329034, the canonical program `A329034.P16401860315630756047` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329034 has offset 1).

The definition of A329034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329034.P16401860315630756047

`∑{d}[n+1, A008683((n+1)/#)*A122111(#)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A329034

/-- `∑{d}[n+1, A008683((n+1)/#)*A122111(#)]` -/
def P16401860315630756047.Spec : Prop :=
  ∀ n, P16401860315630756047.a n = A329034 (n + 1)

theorem P16401860315630756047.correct : P16401860315630756047.Spec := by
  intro n
  simp only [A329034, Nat.add_sub_cancel]

end A329034

/-! ## A329034.P8406258875862002445

`A350872(A334319(n+1))+A297172(n+1)`
-/

namespace A329034.P8406258875862002445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350872 (A334319 (n + 1)).toNat + A297172 (n + 1)

end

end A329034.P8406258875862002445

namespace A329034

/-- `A350872(A334319(n+1))+A297172(n+1)` -/
def P8406258875862002445.Spec : Prop :=
  ∀ n, P8406258875862002445.a n = A329034 (n + 1)

end A329034

/-! ## A329034.P6520188136112365486

`A297172(n+1)+A173677(A167051(2*(n+1)))`
-/

namespace A329034.P6520188136112365486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297172 (n + 1) + A173677 (A167051 (2 * (n + 1))).toNat

end

end A329034.P6520188136112365486

namespace A329034

/-- `A297172(n+1)+A173677(A167051(2*(n+1)))` -/
def P6520188136112365486.Spec : Prop :=
  ∀ n, P6520188136112365486.a n = A329034 (n + 1)

end A329034

/-! ## A329034.P2326468383933867253

`A340134(A223925(n+2))%A028310(3*n+2)`
-/

namespace A329034.P2326468383933867253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340134 (A223925 (n + 2)).toNat) (A028310 (3 * n + 2))

end

end A329034.P2326468383933867253

namespace A329034

/-- `A340134(A223925(n+2))%A028310(3*n+2)` -/
def P2326468383933867253.Spec : Prop :=
  ∀ n, P2326468383933867253.a n = A329034 (n + 1)

end A329034

/-!
# A329035: Lexicographically earliest infinite sequence such that a(i) = a(j) => A329034(i) = A329034(j) for all i, j, where A329034 is the Möbius transform of A122111.

The programs for A329035, there is no canonical definition to state claims against.
-/

/-! ## A329035.P1827659035447526575

`A295989(n)+A146094(A188367(n+1))`
-/

namespace A329035.P1827659035447526575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295989 n + A146094 (A188367 (n + 1)).toNat

end

end A329035.P1827659035447526575

/-! ## A329035.P15334945814164976451

`A328315(n+2)-A328306(A328318(n))`
-/

namespace A329035.P15334945814164976451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328315 (n + 2) - A328306 (A328318 n).toNat

end

end A329035.P15334945814164976451

/-! ## A329035.P9258255357128788070

`A353494(A103774(n+3))+A175126(n+2)`
-/

namespace A329035.P9258255357128788070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353494 (A103774 (n + 3)).toNat + A175126 (n + 2)

end

end A329035.P9258255357128788070

/-! ## A329035.P17149553294375754392

`gcd(A157684(2*n+1), A324851(A134126(n+1)))`
-/

namespace A329035.P17149553294375754392
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A157684 (2 * n + 1)) (A324851 (A134126 (n + 1)).toNat)

end

end A329035.P17149553294375754392

/-!
# A329036: Number of common divisors of n and A122111(n).

The programs for A329036, the canonical program `A329036.P16887448839036286075` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329036 has offset 1).

The definition of A329036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329036.P16887448839036286075

`A000005(A280491(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329036

/-- `A000005(A280491(n+1))` -/
def P16887448839036286075.Spec : Prop :=
  ∀ n, P16887448839036286075.a n = A329036 (n + 1)

theorem P16887448839036286075.correct : P16887448839036286075.Spec := by
  intro n
  simp only [A329036, Nat.add_sub_cancel]

end A329036

/-! ## A329036.P2093294215190878089

`A000005(gcd(n+1, A122111(n+1)))`
-/

namespace A329036.P2093294215190878089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (n + 1 : ℤ) (A122111 (n + 1)))

end

end A329036.P2093294215190878089

namespace A329036

/-- `A000005(gcd(n+1, A122111(n+1)))` -/
def P2093294215190878089.Spec : Prop :=
  ∀ n, P2093294215190878089.a n = A329036 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2093294215190878089.correct : P2093294215190878089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A329036] [A329036.P2093294215190878089.a, A329036.P16887448839036286075.a] [A000005, A000005.P16091521709108585461.a, A122111, A122111.P18124015185857335041.a, A280491, A280491.P4937932659771709306.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A158611, A158611.P9275629407611603775.a]

end A329036

/-! ## A329036.P1823581040502765382

`1+A001222(A329042(n+1))`
-/

namespace A329036.P1823581040502765382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001222 (A329042 (n + 1)).toNat

end

end A329036.P1823581040502765382

namespace A329036

/-- `1+A001222(A329042(n+1))` -/
def P1823581040502765382.Spec : Prop :=
  ∀ n, P1823581040502765382.a n = A329036 (n + 1)

end A329036

/-! ## A329036.P12459640422651472769

`1+A001222(A329043(n+1))`
-/

namespace A329036.P12459640422651472769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001222 (A329043 (n + 1)).toNat

end

end A329036.P12459640422651472769

namespace A329036

/-- `1+A001222(A329043(n+1))` -/
def P12459640422651472769.Spec : Prop :=
  ∀ n, P12459640422651472769.a n = A329036 (n + 1)

end A329036

/-! ## A329036.P14757678910249432976

`∏{e}[A280491(n+1), #+1]`
-/

namespace A329036.P14757678910249432976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280491 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A329036.P14757678910249432976

namespace A329036

/-- `∏{e}[A280491(n+1), #+1]` -/
def P14757678910249432976.Spec : Prop :=
  ∀ n, (P14757678910249432976.a n : ℤ) = A329036 (n + 1)

end A329036

/-! ## A329036.P11176645290296738501

`A073093(A329042(n+1))`
-/

namespace A329036.P11176645290296738501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (A329042 (n + 1)).toNat

end

end A329036.P11176645290296738501

namespace A329036

/-- `A073093(A329042(n+1))` -/
def P11176645290296738501.Spec : Prop :=
  ∀ n, P11176645290296738501.a n = A329036 (n + 1)

end A329036

/-! ## A329036.P9574560677183070778

`A322813(A122111(A280491(n+1))²)`
-/

namespace A329036.P9574560677183070778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322813 (A122111 (A280491 (n + 1)).toNat ^ 2).toNat

end

end A329036.P9574560677183070778

namespace A329036

/-- `A322813(A122111(A280491(n+1))²)` -/
def P9574560677183070778.Spec : Prop :=
  ∀ n, P9574560677183070778.a n = A329036 (n + 1)

end A329036

/-!
# A329038: a(n) = A246277(A276086(n)).

The programs for A329038, the canonical program `A329038.P8802876146737808629` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329038 has offset 0).

The definition of A329038 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A246277, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A329038.P8802876146737808629

`A246277(A276086(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A329038

/-- `A246277(A276086(n))` -/
def P8802876146737808629.Spec : Prop :=
  ∀ n, P8802876146737808629.a n = A329038 n

theorem P8802876146737808629.correct : P8802876146737808629.Spec := by
  intro n
  simp only [A329038]

end A329038

/-! ## A329038.P4347761294554881550

`A305897(A351225(n)+n)-1`
-/

namespace A329038.P4347761294554881550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (A351225 n + (n : ℤ)).toNat - 1

end

end A329038.P4347761294554881550

namespace A329038

/-- `A305897(A351225(n)+n)-1` -/
def P4347761294554881550.Spec : Prop :=
  ∀ n, P4347761294554881550.a n = A329038 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4347761294554881550.correct : P4347761294554881550.Spec := by
  sequence_tactic Tactics.window7_closers_references [A329038] [A329038.P4347761294554881550.a, A329038.P8802876146737808629.a] [A246277, A246277.P3450750564944014413.a, A276086, A276086.P2628529171982043184.a, A305897, A305897.P5485760769053305634.a, A351225, A351225.P10708990294611385540.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A348717, A348717.P703712104273003584.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A122111, A122111.P18124015185857335041.a, A243074, A243074.P6910029884229255604.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006530, A006530.P7497384957521200611.a, A051119, A051119.P33126866714900772.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a]

end A329038

/-!
# A329039: If n = Product p_i^e_i, a(n) = n * Sum ((e_i - 1)/p_i).

The programs for A329039, the canonical program `A329039.P4210899274647080376` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329039 has offset 1).

The definition of A329039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329039.P4210899274647080376

`A003415(n+1)-A069359(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A329039

/-- `A003415(n+1)-A069359(n+1)` -/
def P4210899274647080376.Spec : Prop :=
  ∀ n, P4210899274647080376.a n = A329039 (n + 1)

theorem P4210899274647080376.correct : P4210899274647080376.Spec := by
  intro n
  simp only [A329039, Nat.add_sub_cancel]

end A329039

/-! ## A329039.P5787430647607829489

`∑[A258057(n)]-∑{p}[n+1, (n+1)/#]`
-/

namespace A329039.P5787430647607829489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) - ∑ p ∈ Nat.primeFactors (f2 n), (n + 1 : ℚ) / (p : ℚ)

end

end A329039.P5787430647607829489

namespace A329039

/-- `∑[A258057(n)]-∑{p}[n+1, (n+1)/#]` -/
def P5787430647607829489.Spec : Prop :=
  ∀ n, P5787430647607829489.a n = (A329039 (n + 1) : ℚ)

end A329039

/-! ## A329039.P2079971333268642155

`∏{p}[n+1, #]*A003415((n+1)/∏{p}[n+1, #])`
-/

namespace A329039.P2079971333268642155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) * A003415 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat

end

end A329039.P2079971333268642155

namespace A329039

/-- `∏{p}[n+1, #]*A003415((n+1)/∏{p}[n+1, #])` -/
def P2079971333268642155.Spec : Prop :=
  ∀ n, P2079971333268642155.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P12809018599962837050

`∑[A258057(n)]-A069359(n+1)`
-/

namespace A329039.P12809018599962837050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A069359 (n + 1)

end

end A329039.P12809018599962837050

namespace A329039

/-- `∑[A258057(n)]-A069359(n+1)` -/
def P12809018599962837050.Spec : Prop :=
  ∀ n, P12809018599962837050.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P5914725603689799209

`A129283(n+1)-A230593(n+1)`
-/

namespace A329039.P5914725603689799209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129283 (n + 1) - A230593 (n + 1)

end

end A329039.P5914725603689799209

namespace A329039

/-- `A129283(n+1)-A230593(n+1)` -/
def P5914725603689799209.Spec : Prop :=
  ∀ n, P5914725603689799209.a n = A329039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5914725603689799209.correct : P5914725603689799209.Spec := by
  sequence_tactic Tactics.unfold_references [A329039] [A329039.P5914725603689799209.a, A329039.P4210899274647080376.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A069359, A069359.P17776763206282082862.f1, A069359.P17776763206282082862.a, A129283, A129283.P3962818557550655141.a, A230593, A230593.P566366063280719726.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A329039

/-! ## A329039.P12862459574768092755

`A007947(n+1)*A379967(n+1)`
-/

namespace A329039.P12862459574768092755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A379967 (n + 1)

end

end A329039.P12862459574768092755

namespace A329039

/-- `A007947(n+1)*A379967(n+1)` -/
def P12862459574768092755.Spec : Prop :=
  ∀ n, P12862459574768092755.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P11729344870111110047

`A089384(n+1)*A379967(n+1)`
-/

namespace A329039.P11729344870111110047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089384 (n + 1) * A379967 (n + 1)

end

end A329039.P11729344870111110047

namespace A329039

/-- `A089384(n+1)*A379967(n+1)` -/
def P11729344870111110047.Spec : Prop :=
  ∀ n, P11729344870111110047.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P701162964354346069

`A334085(n+1)*A379967(n+1)`
-/

namespace A329039.P701162964354346069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334085 (n + 1) * A379967 (n + 1)

end

end A329039.P701162964354346069

namespace A329039

/-- `A334085(n+1)*A379967(n+1)` -/
def P701162964354346069.Spec : Prop :=
  ∀ n, P701162964354346069.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P2488533208786796730

`A003415((n+1)/∏{p}[n+1, #])*A007947(n+1)`
-/

namespace A329039.P2488533208786796730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat * A007947 (n + 1)

end

end A329039.P2488533208786796730

namespace A329039

/-- `A003415((n+1)/∏{p}[n+1, #])*A007947(n+1)` -/
def P2488533208786796730.Spec : Prop :=
  ∀ n, P2488533208786796730.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P3902681876010629748

`A003415(gcd(n+1, ∑{p}[n+1, (n+1)/#]))*A007947(n+1)`
-/

namespace A329039.P3902681876010629748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f1 n), (n + 1 : ℚ) / (p : ℚ)))) * A007947 (n + 1)

end

end A329039.P3902681876010629748

namespace A329039

/-- `A003415(gcd(n+1, ∑{p}[n+1, (n+1)/#]))*A007947(n+1)` -/
def P3902681876010629748.Spec : Prop :=
  ∀ n, P3902681876010629748.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P17113496965754948582

`A003415(A003557(n+1))*A007947(n+1)`
-/

namespace A329039.P17113496965754948582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A003557 (n + 1)).toNat * A007947 (n + 1)

end

end A329039.P17113496965754948582

namespace A329039

/-- `A003415(A003557(n+1))*A007947(n+1)` -/
def P17113496965754948582.Spec : Prop :=
  ∀ n, P17113496965754948582.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P7802959467547375069

`A015052(A015052(n+1))*A379967(n+1)`
-/

namespace A329039.P7802959467547375069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 (A015052 (n + 1)).toNat * A379967 (n + 1)

end

end A329039.P7802959467547375069

namespace A329039

/-- `A015052(A015052(n+1))*A379967(n+1)` -/
def P7802959467547375069.Spec : Prop :=
  ∀ n, P7802959467547375069.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P15071479461192733971

`A015053(A015053(n+1))*A379967(n+1)`
-/

namespace A329039.P15071479461192733971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015053 (A015053 (n + 1)).toNat * A379967 (n + 1)

end

end A329039.P15071479461192733971

namespace A329039

/-- `A015053(A015053(n+1))*A379967(n+1)` -/
def P15071479461192733971.Spec : Prop :=
  ∀ n, P15071479461192733971.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P15156527883004038792

`A003415(n+1)-A003557(n+1)*A028235(n+1)`
-/

namespace A329039.P15156527883004038792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) - A003557 (n + 1) * A028235 (n + 1)

end

end A329039.P15156527883004038792

namespace A329039

/-- `A003415(n+1)-A003557(n+1)*A028235(n+1)` -/
def P15156527883004038792.Spec : Prop :=
  ∀ n, P15156527883004038792.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P5317709674206401879

`A083345(n+1)*A085731(n+1)-A069359(n+1)`
-/

namespace A329039.P5317709674206401879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083345 (n + 1) * A085731 (n + 1) - A069359 (n + 1)

end

end A329039.P5317709674206401879

namespace A329039

/-- `A083345(n+1)*A085731(n+1)-A069359(n+1)` -/
def P5317709674206401879.Spec : Prop :=
  ∀ n, P5317709674206401879.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P15746857884798365235

`(A342001(n+1)-A028235(n+1))*A003557(n+1)`
-/

namespace A329039.P15746857884798365235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A342001 (n + 1) - A028235 (n + 1)) * A003557 (n + 1)

end

end A329039.P15746857884798365235

namespace A329039

/-- `(A342001(n+1)-A028235(n+1))*A003557(n+1)` -/
def P15746857884798365235.Spec : Prop :=
  ∀ n, P15746857884798365235.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P9309617134158196084

`A003557(n+1)*A342001(n+1)-A069359(n+1)`
-/

namespace A329039.P9309617134158196084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A342001 (n + 1) - A069359 (n + 1)

end

end A329039.P9309617134158196084

namespace A329039

/-- `A003557(n+1)*A342001(n+1)-A069359(n+1)` -/
def P9309617134158196084.Spec : Prop :=
  ∀ n, P9309617134158196084.a n = A329039 (n + 1)

end A329039

/-! ## A329039.P14003366671233625489

`A003415(n+1)+A322068(n)-A322068(n+1)`
-/

namespace A329039.P14003366671233625489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) + (A322068 n - A322068 (n + 1))

end

end A329039.P14003366671233625489

namespace A329039

/-- `A003415(n+1)+A322068(n)-A322068(n+1)` -/
def P14003366671233625489.Spec : Prop :=
  ∀ n, P14003366671233625489.a n = A329039 (n + 1)

end A329039

/-!
# A329040: Number of distinct primorials in the greedy sum of primorials adding to A108951(n).

The programs for A329040, the canonical program `A329040.P4209285757116994422` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329040 has offset 1).

The definition of A329040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 288 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329040.P4209285757116994422

`∑{e}[A346091(1+n), #]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329040

/-- `∑{e}[A346091(1+n), #]` -/
def P4209285757116994422.Spec : Prop :=
  ∀ n, (P4209285757116994422.a n : ℤ) = A329040 (n + 1)

theorem P4209285757116994422.correct : P4209285757116994422.Spec := by
  intro n
  simp only [A329040, Nat.add_sub_cancel]

end A329040

/-! ## A329040.P9847055220684963759

`∑{p}[A346091(n+1), A001222(#)]`
-/

namespace A329040.P9847055220684963759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A329040.P9847055220684963759

namespace A329040

/-- `∑{p}[A346091(n+1), A001222(#)]` -/
def P9847055220684963759.Spec : Prop :=
  ∀ n, P9847055220684963759.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P9417652101164185213

`∑{p}[A346091(n+1), A056169(#)]`
-/

namespace A329040.P9417652101164185213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A056169 p

end

end A329040.P9417652101164185213

namespace A329040

/-- `∑{p}[A346091(n+1), A056169(#)]` -/
def P9417652101164185213.Spec : Prop :=
  ∀ n, P9417652101164185213.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P16238077288163082631

`∑{p}[A346091(n+1), A071625(#)]`
-/

namespace A329040.P16238077288163082631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A071625 p

end

end A329040.P16238077288163082631

namespace A329040

/-- `∑{p}[A346091(n+1), A071625(#)]` -/
def P16238077288163082631.Spec : Prop :=
  ∀ n, P16238077288163082631.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P16617631157703049874

`∑{p}[A346091(1+n), A276088(#)]`
-/

namespace A329040.P16617631157703049874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A276088 p

end

end A329040.P16617631157703049874

namespace A329040

/-- `∑{p}[A346091(1+n), A276088(#)]` -/
def P16617631157703049874.Spec : Prop :=
  ∀ n, P16617631157703049874.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P14858418702365677166

`∑{p}[A346091(n+1), A344592(#)]`
-/

namespace A329040.P14858418702365677166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A344592 p

end

end A329040.P14858418702365677166

namespace A329040

/-- `∑{p}[A346091(n+1), A344592(#)]` -/
def P14858418702365677166.Spec : Prop :=
  ∀ n, P14858418702365677166.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P9057587257338662153

`∑{p}[A346091(n+1), gcd(#, A064989(n+1))]`
-/

namespace A329040.P9057587257338662153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Int.gcd (p : ℤ) (A064989 (n + 1))

end

end A329040.P9057587257338662153

namespace A329040

/-- `∑{p}[A346091(n+1), gcd(#, A064989(n+1))]` -/
def P9057587257338662153.Spec : Prop :=
  ∀ n, (P9057587257338662153.a n : ℤ) = A329040 (n + 1)

end A329040

/-! ## A329040.P294638507585033638

`A000005(∏{p}[A346091(n+1), A000005(#)])-1`
-/

namespace A329040.P294638507585033638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000005 p).toNat - 1

end

end A329040.P294638507585033638

namespace A329040

/-- `A000005(∏{p}[A346091(n+1), A000005(#)])-1` -/
def P294638507585033638.Spec : Prop :=
  ∀ n, P294638507585033638.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P12691991698718501136

`A001221(A346091(n+1))`
-/

namespace A329040.P12691991698718501136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A346091 (n + 1)).toNat

end

end A329040.P12691991698718501136

namespace A329040

/-- `A001221(A346091(n+1))` -/
def P12691991698718501136.Spec : Prop :=
  ∀ n, P12691991698718501136.a n = A329040 (n + 1)

end A329040

/-! ## A329040.P10344475998849808029

`A001222(A324886(n+1)/A344592(n+1))`
-/

namespace A329040.P10344475998849808029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A324886 (n + 1) : ℚ) / (A344592 (n + 1) : ℚ))).toNat

end

end A329040.P10344475998849808029

namespace A329040

/-- `A001222(A324886(n+1)/A344592(n+1))` -/
def P10344475998849808029.Spec : Prop :=
  ∀ n, P10344475998849808029.a n = A329040 (n + 1)

end A329040

/-!
# A329041: Square array read by antidiagonals: A(n, k) = A327936(A276086(n) * A276086(k)).

The programs for A329041, the canonical program `A329041.P11018525678688930348` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329041 has offset 0).

The definition of A329041 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A327936, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A329041.P11018525678688930348

`A327936(A276086(col(n))*A276086(row(n)-col(n)))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A329041

/-- `A327936(A276086(col(n))*A276086(row(n)-col(n)))` -/
def P11018525678688930348.Spec : Prop :=
  ∀ n, P11018525678688930348.a n = A329041 n

theorem P11018525678688930348.correct : P11018525678688930348.Spec := by
  intro n
  simp only [A329041]

end A329041

/-! ## A329041.P8683220813992391934

`A327936(A276086(row(n)-col(n))*A276086(col(n)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A329041.P8683220813992391934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327936 (A276086 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) * A276086 (SequenceMachineLib.triCol n)).toNat

end

end A329041.P8683220813992391934

namespace A329041

/-- `A327936(A276086(row(n)-col(n))*A276086(col(n)))` -/
def P8683220813992391934.Spec : Prop :=
  ∀ n, P8683220813992391934.a n = A329041 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8683220813992391934.correct : P8683220813992391934.Spec := by
  sequence_tactic Tactics.unfold_ring [A329041] [A329041.P8683220813992391934.a, A329041.P11018525678688930348.a] []

end A329041

/-! ## A329041.P14757881885771583680

`gcd(A185382(A304355(1+n)), A324350(n))`
-/

namespace A329041.P14757881885771583680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185382 (A304355 (1 + n)).toNat) (A324350 n)

end

end A329041.P14757881885771583680

namespace A329041

/-- `gcd(A185382(A304355(1+n)), A324350(n))` -/
def P14757881885771583680.Spec : Prop :=
  ∀ n, (P14757881885771583680.a n : ℤ) = A329041 n

end A329041

/-! ## A329041.P7846057650909072839

`gcd(A324339(A008459(n)), A324350(n))`
-/

namespace A329041.P7846057650909072839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A324339 (A008459 n).toNat) (A324350 n)

end

end A329041.P7846057650909072839

namespace A329041

/-- `gcd(A324339(A008459(n)), A324350(n))` -/
def P7846057650909072839.Spec : Prop :=
  ∀ n, (P7846057650909072839.a n : ℤ) = A329041 n

end A329041

/-! ## A329041.P3998008154056498585

`and(A007623(A022166(n)), A324350(n))`
-/

namespace A329041.P3998008154056498585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007623 (A022166 n).toNat) (A324350 n)

end

end A329041.P3998008154056498585

namespace A329041

/-- `and(A007623(A022166(n)), A324350(n))` -/
def P3998008154056498585.Spec : Prop :=
  ∀ n, P3998008154056498585.a n = A329041 n

end A329041

/-!
# A329042: a(n) = Product_{d|n, d>1} A008578(1+A286561(A122111(n),d)), where A286561(x,d) gives the exponent of the highest power of d dividing x.

The programs for A329042, there is no canonical definition to state claims against.
-/

/-! ## A329042.P10677094214980753559

`A329043(A122111(n+1))`
-/

namespace A329042.P10677094214980753559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329043 (A122111 (n + 1)).toNat

end

end A329042.P10677094214980753559

/-!
# A329043: a(n) = Product_{d|A122111(n), d>1} A008578(1+A286561(n,d)), where A286561(n,d) gives the exponent of the highest power of d dividing n.

The programs for A329043, there is no canonical definition to state claims against.
-/

/-! ## A329043.P4895731188383941194

`A329042(A122111(n+1))`
-/

namespace A329043.P4895731188383941194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329042 (A122111 (n + 1)).toNat

end

end A329043.P4895731188383941194

/-!
# A329044: a(n) = A064989(A324886(n)).

The programs for A329044, the canonical program `A329044.P4108098572926152405` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329044 has offset 1).

The definition of A329044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329044.P4108098572926152405

`A064989(A324886(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329044

/-- `A064989(A324886(n+1))` -/
def P4108098572926152405.Spec : Prop :=
  ∀ n, P4108098572926152405.a n = A329044 (n + 1)

theorem P4108098572926152405.correct : P4108098572926152405.Spec := by
  intro n
  simp only [A329044, Nat.add_sub_cancel]

end A329044

/-! ## A329044.P15985518551289772896

`A345941(n+1)*A345943(n+1)`
-/

namespace A329044.P15985518551289772896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345941 (n + 1) * A345943 (n + 1)

end

end A329044.P15985518551289772896

namespace A329044

/-- `A345941(n+1)*A345943(n+1)` -/
def P15985518551289772896.Spec : Prop :=
  ∀ n, P15985518551289772896.a n = A329044 (n + 1)

end A329044

/-! ## A329044.P13240286798741793025

`A346095(n+1)*A346097(n+1)`
-/

namespace A329044.P13240286798741793025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346095 (n + 1) * A346097 (n + 1)

end

end A329044.P13240286798741793025

namespace A329044

/-- `A346095(n+1)*A346097(n+1)` -/
def P13240286798741793025.Spec : Prop :=
  ∀ n, P13240286798741793025.a n = A329044 (n + 1)

end A329044

/-! ## A329044.P18170596625900488124

`lcm(A345943(n+1), A346097(n+1))`
-/

namespace A329044.P18170596625900488124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A345943 (n + 1)) (A346097 (n + 1))

end

end A329044.P18170596625900488124

namespace A329044

/-- `lcm(A345943(n+1), A346097(n+1))` -/
def P18170596625900488124.Spec : Prop :=
  ∀ n, (P18170596625900488124.a n : ℤ) = A329044 (n + 1)

end A329044

/-! ## A329044.P7761593056730729886

`(n+1)/A345942(n+1)*A345943(n+1)`
-/

namespace A329044.P7761593056730729886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A345942 (n + 1) : ℚ) * (A345943 (n + 1) : ℚ)

end

end A329044.P7761593056730729886

namespace A329044

/-- `(n+1)/A345942(n+1)*A345943(n+1)` -/
def P7761593056730729886.Spec : Prop :=
  ∀ n, P7761593056730729886.a n = (A329044 (n + 1) : ℚ)

end A329044

/-! ## A329044.P13009352065453500593

`A324886(n+1)/A346096(n+1)*A346097(n+1)`
-/

namespace A329044.P13009352065453500593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324886 (n + 1) : ℚ) / (A346096 (n + 1) : ℚ) * (A346097 (n + 1) : ℚ)

end

end A329044.P13009352065453500593

namespace A329044

/-- `A324886(n+1)/A346096(n+1)*A346097(n+1)` -/
def P13009352065453500593.Spec : Prop :=
  ∀ n, P13009352065453500593.a n = (A329044 (n + 1) : ℚ)

end A329044

/-! ## A329044.P9240055860331162078

`A219158(A345942(n+1)+A000217(n))*A345943(n+1)`
-/

namespace A329044.P9240055860331162078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219158 (A345942 (n + 1) + A000217 n).toNat * A345943 (n + 1)

end

end A329044.P9240055860331162078

namespace A329044

/-- `A219158(A345942(n+1)+A000217(n))*A345943(n+1)` -/
def P9240055860331162078.Spec : Prop :=
  ∀ n, P9240055860331162078.a n = A329044 (n + 1)

end A329044

/-! ## A329044.P16343095693828144547

`A126988(A345942(n+1)+∑[n])*A345943(n+1)`
-/

namespace A329044.P16343095693828144547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A345942 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat * A345943 (n + 1)

end

end A329044.P16343095693828144547

namespace A329044

/-- `A126988(A345942(n+1)+∑[n])*A345943(n+1)` -/
def P16343095693828144547.Spec : Prop :=
  ∀ n, P16343095693828144547.a n = A329044 (n + 1)

end A329044

/-! ## A329044.P9737706141614021578

`A054531(A345942(n+1)+A000217(n))*A345943(n+1)`
-/

namespace A329044.P9737706141614021578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A345942 (n + 1) + A000217 n).toNat * A345943 (n + 1)

end

end A329044.P9737706141614021578

namespace A329044

/-- `A054531(A345942(n+1)+A000217(n))*A345943(n+1)` -/
def P9737706141614021578.Spec : Prop :=
  ∀ n, P9737706141614021578.a n = A329044 (n + 1)

end A329044

/-! ## A329044.P3280509832216989425

`A064989(A346095(n+1))*A346098(n+1)`
-/

namespace A329044.P3280509832216989425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A346095 (n + 1)).toNat * A346098 (n + 1)

end

end A329044.P3280509832216989425

namespace A329044

/-- `A064989(A346095(n+1))*A346098(n+1)` -/
def P3280509832216989425.Spec : Prop :=
  ∀ n, P3280509832216989425.a n = A329044 (n + 1)

end A329044

/-!
# A329045: Lexicographically earliest infinite sequence such that a(i) = a(j) => A046523(A329044(i)) = A046523(A329044(j)) for all i, j.

The programs for A329045, there is no canonical definition to state claims against.
-/

/-! ## A329045.P7441730718446418922

`A329345(n+1)%A115425(A299772(n+1))`
-/

namespace A329045.P7441730718446418922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A329345 (n + 1)) (A115425 (A299772 (n + 1)).toNat)

end

end A329045.P7441730718446418922

/-! ## A329045.P16823226590968593162

`and(A152388(n+1), A329345(n+1))`
-/

namespace A329045.P16823226590968593162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152388 (n + 1)) (A329345 (n + 1))

end

end A329045.P16823226590968593162

/-! ## A329045.P4174107945258481094

`and(A273236(n+1), A329345(n+1))`
-/

namespace A329045.P4174107945258481094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A273236 (n + 1)) (A329345 (n + 1))

end

end A329045.P4174107945258481094

/-! ## A329045.P16282232828441671464

`and(A329345(n+1), A383046(n+3))`
-/

namespace A329045.P16282232828441671464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A329345 (n + 1)) (A383046 (n + 3))

end

end A329045.P16282232828441671464

/-! ## A329045.P15212199946747504695

`A329345(A325709(n+1))`
-/

namespace A329045.P15212199946747504695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329345 (A325709 (n + 1)).toNat

end

end A329045.P15212199946747504695

/-!
# A329046: a(n) = A000005(A324886(n)).

The programs for A329046, the canonical program `A329046.P240865213134692799` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329046 has offset 1).

The definition of A329046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329046.P2563639544270466077

`A324655(A108951(n+1))`
-/

namespace A329046.P2563639544270466077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324655 (A108951 (n + 1)).toNat

end

end A329046.P2563639544270466077

namespace A329046

/-- `A324655(A108951(n+1))` -/
def P2563639544270466077.Spec : Prop :=
  ∀ n, P2563639544270466077.a n = A329046 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2563639544270466077.correct : P2563639544270466077.Spec := by
  sequence_tactic Tactics.offset_window_closers [A329046] [A329046.P2563639544270466077.a, A329046.P240865213134692799.a] []

end A329046

/-! ## A329046.P240865213134692799

`A000005(A324886(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329046

/-- `A000005(A324886(n+1))` -/
def P240865213134692799.Spec : Prop :=
  ∀ n, P240865213134692799.a n = A329046 (n + 1)

theorem P240865213134692799.correct : P240865213134692799.Spec := by
  intro n
  simp only [A329046, Nat.add_sub_cancel]

end A329046

/-! ## A329046.P8905680899769318767

`∏{e}[A324886(n+1), #+1]`
-/

namespace A329046.P8905680899769318767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324886 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A329046.P8905680899769318767

namespace A329046

/-- `∏{e}[A324886(n+1), #+1]` -/
def P8905680899769318767.Spec : Prop :=
  ∀ n, (P8905680899769318767.a n : ℤ) = A329046 (n + 1)

end A329046

/-! ## A329046.P5999516420719383646

`A307408(A329044(n+1))`
-/

namespace A329046.P5999516420719383646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307408 (A329044 (n + 1)).toNat

end

end A329046.P5999516420719383646

namespace A329046

/-- `A307408(A329044(n+1))` -/
def P5999516420719383646.Spec : Prop :=
  ∀ n, P5999516420719383646.a n = A329046 (n + 1)

end A329046

/-! ## A329046.P17442913484199892294

`A289052(A187829(n+2))`
-/

namespace A329046.P17442913484199892294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289052 (A187829 (n + 2)).toNat

end

end A329046.P17442913484199892294

namespace A329046

/-- `A289052(A187829(n+2))` -/
def P17442913484199892294.Spec : Prop :=
  ∀ n, P17442913484199892294.a n = A329046 (n + 1)

end A329046

/-!
# A329047: a(n) = A003415(A324886(n)).

The programs for A329047, the canonical program `A329047.P3441208082010572538` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329047 has offset 1).

The definition of A329047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329047.P3441208082010572538

`A003415(A324886(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A329047

/-- `A003415(A324886(n+1))` -/
def P3441208082010572538.Spec : Prop :=
  ∀ n, P3441208082010572538.a n = A329047 (n + 1)

theorem P3441208082010572538.correct : P3441208082010572538.Spec := by
  intro n
  simp only [A329047, Nat.add_sub_cancel]

end A329047

/-! ## A329047.P11389489153451749272

`A342920(n+1)*A344592(n+1)`
-/

namespace A329047.P11389489153451749272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342920 (n + 1) * A344592 (n + 1)

end

end A329047.P11389489153451749272

namespace A329047

/-- `A342920(n+1)*A344592(n+1)` -/
def P11389489153451749272.Spec : Prop :=
  ∀ n, P11389489153451749272.a n = A329047 (n + 1)

end A329047

/-! ## A329047.P1444574097957214950

`lcm(A342920(A000027(n+1)), A344592(n+1))`
-/

namespace A329047.P1444574097957214950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A342920 (A000027 (n + 1)).toNat) (A344592 (n + 1))

end

end A329047.P1444574097957214950

namespace A329047

/-- `lcm(A342920(A000027(n+1)), A344592(n+1))` -/
def P1444574097957214950.Spec : Prop :=
  ∀ n, (P1444574097957214950.a n : ℤ) = A329047 (n + 1)

end A329047

/-! ## A329047.P7723699979719968415

`A324886(n+1)/A346091(n+1)*A342920(n+1)`
-/

namespace A329047.P7723699979719968415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324886 (n + 1) : ℚ) / (A346091 (n + 1) : ℚ) * (A342920 (n + 1) : ℚ)

end

end A329047.P7723699979719968415

namespace A329047

/-- `A324886(n+1)/A346091(n+1)*A342920(n+1)` -/
def P7723699979719968415.Spec : Prop :=
  ∀ n, P7723699979719968415.a n = (A329047 (n + 1) : ℚ)

end A329047

/-! ## A329047.P6095623333692749821

`lcm(A344592(n+1)%A324886(n+1), A342920(n+1))`
-/

namespace A329047.P6095623333692749821
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Int.tmod (A344592 (n + 1)) (A324886 (n + 1))) (A342920 (n + 1))

end

end A329047.P6095623333692749821

namespace A329047

/-- `lcm(A344592(n+1)%A324886(n+1), A342920(n+1))` -/
def P6095623333692749821.Spec : Prop :=
  ∀ n, (P6095623333692749821.a n : ℤ) = A329047 (n + 1)

end A329047

/-!
# A329048: Lexicographically earliest infinite sequence such that a(i) = a(j) => A329038(i) = A329038(j) for all i, j.

The programs for A329048, there is no canonical definition to state claims against.
-/

/-! ## A329048.P4692272684312753151

`A276951(n)+A008833(A101692(n))`
-/

namespace A329048.P4692272684312753151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276951 n + A008833 (A101692 n).toNat

end

end A329048.P4692272684312753151

/-! ## A329048.P6533730867996142819

`A276951(n)-A033999(A081275(n))`
-/

namespace A329048.P6533730867996142819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276951 n - A033999 (A081275 n).toNat

end

end A329048.P6533730867996142819

/-! ## A329048.P12387275437208197168

`A276951(n)+A000035(A000978(n+1))`
-/

namespace A329048.P12387275437208197168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276951 n + A000035 (A000978 (n + 1)).toNat

end

end A329048.P12387275437208197168

/-! ## A329048.P12799960222057005489

`A276951(n)+A057427(A108284(n+1))`
-/

namespace A329048.P12799960222057005489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276951 n + A057427 (A108284 (n + 1)).toNat

end

end A329048.P12799960222057005489

/-!
# A329049: Transpose of square array A329050.

The programs for A329049, there is no canonical definition to state claims against.
-/

/-! ## A329049.P5402311224537038831

`A000040(row(n)+1-col(n))^2^col(n)`
-/

namespace A329049.P5402311224537038831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n) ^ 2 ^ SequenceMachineLib.triCol n

end

end A329049.P5402311224537038831

/-! ## A329049.P4893682250984539300

`A219669(row(n)+1-col(n))^2^col(n)`
-/

namespace A329049.P4893682250984539300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219669 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n) ^ 2 ^ SequenceMachineLib.triCol n

end

end A329049.P4893682250984539300

/-! ## A329049.P4680928741789183858

`A019565(2^(row(n)-col(n)))^2^col(n)`
-/

namespace A329049.P4680928741789183858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))).toNat ^ 2 ^ SequenceMachineLib.triCol n

end

end A329049.P4680928741789183858

/-! ## A329049.P16104989046013145314

`A246029(2^(row(n)+1)-2^col(n))^2^col(n)`
-/

namespace A329049.P16104989046013145314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246029 (2 ^ (SequenceMachineLib.triRow n + 1) - 2 ^ SequenceMachineLib.triCol n) ^ 2 ^ SequenceMachineLib.triCol n

end

end A329049.P16104989046013145314

/-! ## A329049.P3943584366769651891

`A104887(n+1)^A059268(n)`
-/

namespace A329049.P3943584366769651891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104887 (n + 1) : ℚ) ^ (A059268 n : ℤ)

end

end A329049.P3943584366769651891

/-! ## A329049.P10373247063573153867

`A020639(A083140(n+2))^2^col(n)`
-/

namespace A329049.P10373247063573153867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A083140 (n + 2)).toNat ^ 2 ^ SequenceMachineLib.triCol n

end

end A329049.P10373247063573153867

/-! ## A329049.P3637530077602547825

`A019565(A130321(n))^A059268(n)`
-/

namespace A329049.P3637530077602547825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019565 (A130321 n).toNat : ℚ) ^ (A059268 n : ℤ)

end

end A329049.P3637530077602547825

/-! ## A329049.P8546286943921639845

`A037126(A278818(n))^A059268(n)`
-/

namespace A329049.P8546286943921639845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037126 (A278818 n).toNat : ℚ) ^ (A059268 n : ℤ)

end

end A329049.P8546286943921639845

/-! ## A329049.P17484343585563674959

`A000040(A004736(n+1))^A059268(n)`
-/

namespace A329049.P17484343585563674959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A004736 (n + 1)).toNat : ℚ) ^ (A059268 n : ℤ)

end

end A329049.P17484343585563674959

/-! ## A329049.P12805168707434413455

`A037126(A038722(n+1))^A059268(n)`
-/

namespace A329049.P12805168707434413455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037126 (A038722 (n + 1)).toNat : ℚ) ^ (A059268 n : ℤ)

end

end A329049.P12805168707434413455

/-!
# A329050: Square array A(n,k) = prime(n+1)^(2^k), read by descending antidiagonals (0,0), (0,1), (1,0), (0,2), (1,1), (2,0), ...; Fermi-Dirac primes (A050376) in matrix form, sorted into rows by their prime divisor.

The programs for A329050, the canonical program `A329050.P9287876200792538397` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329050 has offset 0).

The definition of A329050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329050.P9287876200792538397

`A000040(col(n)+1)^2^(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A329050

/-- `A000040(col(n)+1)^2^(row(n)-col(n))` -/
def P9287876200792538397.Spec : Prop :=
  ∀ n, P9287876200792538397.a n = (A329050 n : ℝ)

end A329050

/-! ## A329050.P8585444918866588066

`A329332(C(2^col(n)+2^(row(n)-col(n))+1, 2)+2^col(n))`
-/

namespace A329050.P8585444918866588066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329332 (Nat.choose (SequenceMachineLib.roundAway ((2 ^ SequenceMachineLib.triCol n : ℚ) + (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1)).toNat 2 + 2 ^ SequenceMachineLib.triCol n)

end

end A329050.P8585444918866588066

namespace A329050

/-- `A329332(C(2^col(n)+2^(row(n)-col(n))+1, 2)+2^col(n))` -/
def P8585444918866588066.Spec : Prop :=
  ∀ n, P8585444918866588066.a n = A329050 n

end A329050

/-! ## A329050.P15650271493365088055

`A037126(n+1)^2^(row(n)-col(n))`
-/

namespace A329050.P15650271493365088055
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A037126 (n + 1) : ℝ) ^ ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) : ℝ)

end

end A329050.P15650271493365088055

namespace A329050

/-- `A037126(n+1)^2^(row(n)-col(n))` -/
def P15650271493365088055.Spec : Prop :=
  ∀ n, P15650271493365088055.a n = (A329050 n : ℝ)

end A329050

/-! ## A329050.P13199618631779455678

`A038616(col(n)+1)^2^(row(n)-col(n))`
-/

namespace A329050.P13199618631779455678
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A038616 (SequenceMachineLib.triCol n + 1) : ℝ) ^ ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) : ℝ)

end

end A329050.P13199618631779455678

namespace A329050

/-- `A038616(col(n)+1)^2^(row(n)-col(n))` -/
def P13199618631779455678.Spec : Prop :=
  ∀ n, P13199618631779455678.a n = (A329050 n : ℝ)

end A329050

/-! ## A329050.P15358007877505143262

`A069675(col(n)+1)^2^(row(n)-col(n))`
-/

namespace A329050.P15358007877505143262
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A069675 (SequenceMachineLib.triCol n + 1) : ℝ) ^ ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) : ℝ)

end

end A329050.P15358007877505143262

namespace A329050

/-- `A069675(col(n)+1)^2^(row(n)-col(n))` -/
def P15358007877505143262.Spec : Prop :=
  ∀ n, P15358007877505143262.a n = (A329050 n : ℝ)

end A329050

/-!
# A329051: Positions of records in A329040.

The programs for A329051, there is no canonical definition to state claims against.
-/

/-! ## A329051.P2953232912439009750

`∑[A177407(8^n)]`
-/

namespace A329051.P2953232912439009750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177407 (8 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A329051.P2953232912439009750

/-!
# A329052: Array read by antidiagonals: T(n,m) is the number of unlabeled bicolored acyclic graphs with n nodes of one color and m of the other.

The programs for A329052, there is no canonical definition to state claims against.
-/

/-! ## A329052.P701516940023684273

`A347621(A014473(n))+A014473(n)`
-/

namespace A329052.P701516940023684273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347621 (A014473 n).toNat + A014473 n

end

end A329052.P701516940023684273

/-! ## A329052.P16016605446416175682

`A117297(A333159(n))+A014473(n)`
-/

namespace A329052.P16016605446416175682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117297 (A333159 n).toNat + A014473 n

end

end A329052.P16016605446416175682

/-! ## A329052.P6255789447123451037

`A347621(A007318(n)-1)+A007318(n)-1`
-/

namespace A329052.P6255789447123451037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347621 (A007318 n - 1).toNat + (A007318 n - 1)

end

end A329052.P6255789447123451037

/-! ## A329052.P12787053943843059084

`A347621(abs(A130595(n))-1)+(A131060(n)-1)/3`
-/

namespace A329052.P12787053943843059084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A347621 (|A130595 n| - 1).toNat : ℚ) + (A131060 n - 1 : ℚ) / 3

end

end A329052.P12787053943843059084

/-! ## A329052.P7540652995496525005

`A130299(A100862(n))`
-/

namespace A329052.P7540652995496525005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130299 (A100862 n).toNat

end

end A329052.P7540652995496525005

/-!
# A329053: Number of bicolored acyclic graphs on n unlabeled nodes.

The programs for A329053, there is no canonical definition to state claims against.
-/

/-! ## A329053.P452578945660382352

`∑[A172471(A151477(n))]`
-/

namespace A329053.P452578945660382352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A151477 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A329053.P452578945660382352

/-! ## A329053.P5806473303639097522

`∑[A257639(A150510(n))]`
-/

namespace A329053.P5806473303639097522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A150510 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A329053.P5806473303639097522

/-! ## A329053.P9829288831430236393

`∑[A257639(A150541(n))]`
-/

namespace A329053.P9829288831430236393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A150541 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A329053.P9829288831430236393

/-! ## A329053.P1113755546400506626

`A098051(A004903(n+1)+2)`
-/

namespace A329053.P1113755546400506626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098051 (A004903 (n + 1) + 2).toNat

end

end A329053.P1113755546400506626

/-!
# A329054: Array read by antidiagonals: T(n,m) is the number of unlabeled bicolored trees with n nodes of one color and m of the other.

The programs for A329054, there is no canonical definition to state claims against.
-/

/-! ## A329054.P12971426067613535898

`∑{e}[A071731(A099766(n)), #]`
-/

namespace A329054.P12971426067613535898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071731 (A099766 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A329054.P12971426067613535898

/-! ## A329054.P11975711061409740139

`A104484(A014681(A099766(n)²))`
-/

namespace A329054.P11975711061409740139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104484 (A014681 (A099766 n ^ 2).toNat).toNat

end

end A329054.P11975711061409740139

/-! ## A329054.P15328537337696866845

`A001842(3^A099766(n))`
-/

namespace A329054.P15328537337696866845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A099766 n : ℤ))).toNat

end

end A329054.P15328537337696866845

/-! ## A329054.P16074643657061647128

`A099766(n)/A036453(A022166(n))`
-/

namespace A329054.P16074643657061647128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099766 n : ℚ) / (A036453 (A022166 n).toNat : ℚ)

end

end A329054.P16074643657061647128

/-! ## A329054.P7545464949173754874

`A099766(n)/A036453(A059922(n))`
-/

namespace A329054.P7545464949173754874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099766 n : ℚ) / (A036453 (A059922 n).toNat : ℚ)

end

end A329054.P7545464949173754874

/-!
# A329055: Number of unlabeled bicolored acyclic graphs with n nodes of each color.

The programs for A329055, there is no canonical definition to state claims against.
-/

/-! ## A329055.P14201395295880101254

`A329052(∑[4*n])`
-/

namespace A329055.P14201395295880101254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329052 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A329055.P14201395295880101254

/-! ## A329055.P14761553818903644979

`record[A329052(∑[A071045(n)])]`
-/

namespace A329055.P14761553818903644979
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329052 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329055.P14761553818903644979

/-! ## A329055.P8563601949522775832

`record[A329052(4*A091018(n))]`
-/

namespace A329055.P8563601949522775832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329052 (4 * A091018 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329055.P8563601949522775832

/-! ## A329055.P17516700882791104353

`record[gcd(A112467(n), A329052(n))]`
-/

namespace A329055.P17516700882791104353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112467 n) (A329052 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329055.P17516700882791104353

/-! ## A329055.P6473959522079153699

`record[A077606(n+1)*A329052(n)]`
-/

namespace A329055.P6473959522079153699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A329052 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329055.P6473959522079153699

/-!
# A329056: a(n) is the integer nearest to the result of raising n to the power of the fraction that is the natural logarithm of n over the natural logarithm of the golden ratio.

The programs for A329056, the canonical program `A329056.P15101219524489561516` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329056 has offset 1).

The definition of A329056 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329056.P15101219524489561516

`round((n+1)^(log(n+1)/log(ϕ)))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329056

/-- `round((n+1)^(log(n+1)/log(ϕ)))` -/
def P15101219524489561516.Spec : Prop :=
  ∀ n, P15101219524489561516.a n = A329056 (n + 1)

theorem P15101219524489561516.correct : P15101219524489561516.Spec := by
  intro n
  simp only [A329056, Nat.add_sub_cancel]

end A329056

/-! ## A329056.P4401907428694461025

`A080686(A132608(n+1))+∑[n]`
-/

namespace A329056.P4401907428694461025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080686 (A132608 (n + 1)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A329056.P4401907428694461025

namespace A329056

/-- `A080686(A132608(n+1))+∑[n]` -/
def P4401907428694461025.Spec : Prop :=
  ∀ n, P4401907428694461025.a n = A329056 (n + 1)

end A329056

/-!
# A329057: 1-parking triangle T(r, i, 1) read by rows: T(r, i, k) = (r + 1)^(i-1)*binomial(k*(r + 1) + r - i - 1, r - i) with k = 1 and 0 <= i <= r.

The programs for A329057, the canonical program `A329057.P2592229041065503421` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329057 has offset 0).

The definition of A329057 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1766 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A329057.P2592229041065503421

`(row(n)+1)^(col(n)-1)*C(2*row(n)-col(n), row(n))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329057

/-- `(row(n)+1)^(col(n)-1)*C(2*row(n)-col(n), row(n))` -/
def P2592229041065503421.Spec : Prop :=
  ∀ n, P2592229041065503421.a n = (A329057 n : ℚ)

end A329057

/-!
# A329061: Greatest k such that A002805(k) is not divisible by n, or a(n) = 0 if there's no such k.

The programs for A329061, there is no canonical definition to state claims against.
-/

/-! ## A329061.P17097198409379403801

`A151761(A218722(n))+n`
-/

namespace A329061.P17097198409379403801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151761 (A218722 n).toNat + (n : ℤ)

end

end A329061.P17097198409379403801

/-!
# A329063: a(n) = a(n-1)! + a(n-1) with a(1)=1.

The programs for A329063, there is no canonical definition to state claims against.
-/

/-! ## A329063.P8393341991963297960

`∑[∑[∑{e}[n², #!]]!]`
-/

namespace A329063.P8393341991963297960
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorial (Nat.factorization (f3 n) p)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A329063.P8393341991963297960

/-!
# A329065: Smallest m_0 such that A118106(m_0) = n; smallest m_0 such that if we write m_0 = Product_{i=1..t} p_i^e_i, then lcm_{1<=i,j<=t, i!=j} ord(p_i,p_j^e_j) = n, where ord(a,r) is the multiplicative order of a modulo r.

The programs for A329065, there is no canonical definition to state claims against.
-/

/-! ## A329065.P9015267147962420525

`fo[A118106(n+1)-1]+1`
-/

namespace A329065.P9015267147962420525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118106 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A329065.P9015267147962420525

/-!
# A329066: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(n,k) is the constant term in the expansion of ( (Sum_{j=0..n} x^(2*j+1)+1/x^(2*j+1)) * (Sum_{j=0..n} y^(2*j+1)+1/y^(2*j+1)) - (Sum_{j=0..n-1} x^(2*j+1)+1/x^(2*j+1)) * (Sum_{j=0..n-1} y^(2*j+1)+1/y^(2*j+1)) )^(2*k).

The programs for A329066, there is no canonical definition to state claims against.
-/

/-! ## A329066.P12614634349674163191

`A329078(A185869(n+1))`
-/

namespace A329066.P12614634349674163191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A185869 (n + 1)).toNat

end

end A329066.P12614634349674163191

/-!
# A329067: Constant term in the expansion of ((x^5 + x^3 + x + 1/x + 1/x^3 + 1/x^5)*(y^5 + y^3 + y + 1/y + 1/y^3 + 1/y^5) - (x^3 + x + 1/x + 1/x^3)*(y^3 + y + 1/y + 1/y^3))^(2*n).

The programs for A329067, there is no canonical definition to state claims against.
-/

/-! ## A329067.P10088503985822839333

`A329066(∑[n+2]+3)`
-/

namespace A329067.P10088503985822839333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329066 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A329067.P10088503985822839333

/-! ## A329067.P6825619750013311921

`record[gcd(A329066(n+4), A329074(n))]`
-/

namespace A329067.P6825619750013311921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A329066 (n + 4)) (A329074 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329067.P6825619750013311921

/-! ## A329067.P12576578782232400198

`record[A329078(A167499(n))]`
-/

namespace A329067.P12576578782232400198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A167499 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329067.P12576578782232400198

/-! ## A329067.P16044049026133958637

`A329078(A100038(n+2))`
-/

namespace A329067.P16044049026133958637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A100038 (n + 2)).toNat

end

end A329067.P16044049026133958637

/-! ## A329067.P10954648622007344541

`record[A329078(A000096(n)+6)]`
-/

namespace A329067.P10954648622007344541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A000096 n + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329067.P10954648622007344541

/-!
# A329069: Expansion of Product_{k>=1} 1 / (1 + mu(k)^2 * x^k).

The programs for A329069, there is no canonical definition to state claims against.
-/

/-! ## A329069.P11262976700615240575

`A033999(A000129(n))*A305632(n)`
-/

namespace A329069.P11262976700615240575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A000129 n).toNat * A305632 n

end

end A329069.P11262976700615240575

/-! ## A329069.P17815985128777885271

`xor(A112609(A252433(2*n+5)), A261734(n))`
-/

namespace A329069.P17815985128777885271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A112609 (A252433 (2 * n + 5)).toNat) (A261734 n)

end

end A329069.P17815985128777885271

/-!
# A329070: Array read by ascending antidiagonals: T(n, k) = (k*n)!/(k^n*(1/k)_n) with (n >= 0 and k >= 1), where (x)_n = x*(x + 1)*...*(x + n - 1) is the Pochhammer symbol.

The programs for A329070, there is no canonical definition to state claims against.
-/

/-! ## A329070.P5565044553192117295

`A239304(A145033(n)!)`
-/

namespace A329070.P5565044553192117295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239304 (Nat.factorial (A145033 n).toNat)

end

end A329070.P5565044553192117295

/-! ## A329070.P13691368531923749006

`A081728(A156882(n+1))`
-/

namespace A329070.P13691368531923749006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081728 (A156882 (n + 1)).toNat

end

end A329070.P13691368531923749006

/-! ## A329070.P3732874088831859324

`A205810(A119727(n+1))`
-/

namespace A329070.P3732874088831859324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205810 (A119727 (n + 1)).toNat

end

end A329070.P3732874088831859324

/-! ## A329070.P11461394246362694980

`A123050(A245111(n+1))`
-/

namespace A329070.P11461394246362694980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123050 (A245111 (n + 1)).toNat

end

end A329070.P11461394246362694980

/-! ## A329070.P8290402863815717468

`A393258(A156883(n+1))`
-/

namespace A329070.P8290402863815717468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393258 (A156883 (n + 1)).toNat

end

end A329070.P8290402863815717468

/-!
# A329071: a(n) = phi(A275314(n)) - mu(A275314(n)), where A275314(n) is Euler's gradus function.

The programs for A329071, the canonical program `A329071.P11483321151575477981` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329071 has offset 1).

The definition of A329071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329071.P11483321151575477981

`A000010(A275314(n+1))-A008683(A275314(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A329071

/-- `A000010(A275314(n+1))-A008683(A275314(n+1))` -/
def P11483321151575477981.Spec : Prop :=
  ∀ n, P11483321151575477981.a n = A329071 (n + 1)

theorem P11483321151575477981.correct : P11483321151575477981.Spec := by
  intro n
  simp only [A329071, Nat.add_sub_cancel]

end A329071

/-! ## A329071.P1001389803585783502

`A053139(∑{p}[n+1, #*val(n+1, #)]+1-∑{e}[n+1, #])`
-/

namespace A329071.P1001389803585783502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053139 (∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p + 1 - ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A329071.P1001389803585783502

namespace A329071

/-- `A053139(∑{p}[n+1, #*val(n+1, #)]+1-∑{e}[n+1, #])` -/
def P1001389803585783502.Spec : Prop :=
  ∀ n, P1001389803585783502.a n = A329071 (n + 1)

end A329071

/-!
# A329074: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(n,k) is the constant term in the expansion of ((Sum_{j=-n..n} x^j) * (Sum_{j=-n..n} y^j) - (Sum_{j=-n+1..n-1} x^j) * (Sum_{j=-n+1..n-1} y^j))^k.

The programs for A329074, there is no canonical definition to state claims against.
-/

/-! ## A329074.P8205597206297873628

`A329078(A245300(n)+A002262(n))`
-/

namespace A329074.P8205597206297873628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A245300 n + A002262 n).toNat

end

end A329074.P8205597206297873628

/-! ## A329074.P4146627858717904158

`and(25, A090963(A080510(n+1)))`
-/

namespace A329074.P4146627858717904158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 25 (A090963 (A080510 (n + 1)).toNat)

end

end A329074.P4146627858717904158

/-! ## A329074.P917493197539928473

`and(57, A000005(A000108(A124328(n+1))))`
-/

namespace A329074.P917493197539928473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 57 (A000005 (A000108 (A124328 (n + 1)).toNat).toNat)

end

end A329074.P917493197539928473

/-!
# A329075: Constant term in the expansion of ((Sum_{k=-2..2} x^k) * (Sum_{k=-2..2} y^k) - (Sum_{k=-1..1} x^k) * (Sum_{k=-1..1} y^k))^n.

The programs for A329075, there is no canonical definition to state claims against.
-/

/-! ## A329075.P5059575502596485949

`A329074(∑[2+n]+3)`
-/

namespace A329075.P5059575502596485949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329074 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A329075.P5059575502596485949

/-! ## A329075.P1094998240470864140

`A329078(eq[4, A002262(n)])`
-/

namespace A329075.P1094998240470864140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A329075.P1094998240470864140

/-!
# A329076: Constant term in the expansion of ((Sum_{k=-n..n} x^k) * (Sum_{k=-n..n} y^k) - (Sum_{k=-n+1..n-1} x^k) * (Sum_{k=-n+1..n-1} y^k))^n.

The programs for A329076, there is no canonical definition to state claims against.
-/

/-! ## A329076.P13889364884777644184

`A329074(∑[4*n])`
-/

namespace A329076.P13889364884777644184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329074 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A329076.P13889364884777644184

/-! ## A329076.P14434760733652633464

`A329078(A062728(n))`
-/

namespace A329076.P14434760733652633464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329078 (A062728 n).toNat

end

end A329076.P14434760733652633464

/-!
# A329077: Constant term in the expansion of ((Sum_{k=-3..3} x^k) * (Sum_{k=-3..3} y^k) - (Sum_{k=-2..2} x^k) * (Sum_{k=-2..2} y^k))^n.

The programs for A329077, there is no canonical definition to state claims against.
-/

/-! ## A329077.P6942544003850323213

`A329074(eq[1, 4-col(n)])`
-/

namespace A329077.P6942544003850323213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329074 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A329077.P6942544003850323213

/-!
# A329078: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(n,k) is the number of k-step closed paths (from origin to origin) in 2-dimensional lattice, using steps (t_1,t_2) (|t_1| + |t_2| = n).

The programs for A329078, there is no canonical definition to state claims against.
-/

/-! ## A329078.P18055188007615891387

`A059253(2^A293808(n))`
-/

namespace A329078.P18055188007615891387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059253 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A293808 n : ℤ))).toNat

end

end A329078.P18055188007615891387

/-! ## A329078.P3093880606433241220

`floor(A026386(n)^A165884(2*(n+2)))`
-/

namespace A329078.P3093880606433241220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026386 n : ℚ) ^ (A165884 (2 * (n + 2)) : ℤ)⌋

end

end A329078.P3093880606433241220

/-! ## A329078.P3438236404209290531

`and(6*n+3, A053735(A184694(n+1)))`
-/

namespace A329078.P3438236404209290531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (6 * n + 3 : ℤ) (A053735 (A184694 (n + 1)).toNat)

end

end A329078.P3438236404209290531

/-! ## A329078.P12921276246267253729

`∏{e}[A118185(n), C(#, A335330(3*n+1))]`
-/

namespace A329078.P12921276246267253729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose (Nat.factorization (f1 n).natAbs p) (A335330 (3 * n + 1)).toNat

end

end A329078.P12921276246267253729

/-!
# A329079: a(n) is the number of entries from a(0) to a(n-2) that have the same number of digits as a(n-1), with a(0) = 0.

The programs for A329079, there is no canonical definition to state claims against.
-/

/-! ## A329079.P13991388370492316587

`A025685((n^A178487(n))²)`
-/

namespace A329079.P13991388370492316587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025685 (SequenceMachineLib.roundAway (((n : ℚ) ^ (A178487 n : ℤ)) ^ 2)).toNat

end

end A329079.P13991388370492316587

/-! ## A329079.P578418651758431621

`∑{e}[floor(2^(n-1)), A259434(#)]`
-/

namespace A329079.P578418651758431621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A259434 (Nat.factorization (f1 n).natAbs p)

end

end A329079.P578418651758431621

/-!
# A329089: Decimal expansion of Sum_{k>=1} 1/(k^2-2), negated.

The programs for A329089, there is no canonical definition to state claims against.
-/

/-! ## A329089.P17339376787669469457

`A329082(n+1)`
-/

namespace A329089.P17339376787669469457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329082 (n + 1)

end

end A329089.P17339376787669469457

/-!
# A329095: Odd numbers k such that x^2 == 2 (mod k) has no solution.

The programs for A329095, there is no canonical definition to state claims against.
-/

/-! ## A329095.P17513545141719555684

`comp[∪[2*(n+1), A058529(n+1)]-1]+1`
-/

namespace A329095.P17513545141719555684
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058529 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A329095.P17513545141719555684

/-! ## A329095.P5638882318723213736

`∩[2*n+1, A025020(n+1)]`
-/

namespace A329095.P5638882318723213736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P5638882318723213736

/-! ## A329095.P7764661599948682281

`record[A000265(A025020(1+n))]`
-/

namespace A329095.P7764661599948682281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A025020 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A329095.P7764661599948682281

/-! ## A329095.P705269580464058972

`∩[A025020(n+1), A004273(n)]`
-/

namespace A329095.P705269580464058972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P705269580464058972

/-! ## A329095.P5935841006929421320

`∩[A025020(n+1), A004274(n)]`
-/

namespace A329095.P5935841006929421320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P5935841006929421320

/-! ## A329095.P2438626569823863987

`∩[A025020(n+1), A060747(n)]`
-/

namespace A329095.P2438626569823863987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P2438626569823863987

/-! ## A329095.P17347111100768879507

`∩[A025020(n+1), A144396(n+1)]`
-/

namespace A329095.P17347111100768879507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P17347111100768879507

/-! ## A329095.P7871655156322027961

`∩[A025020(n+1), A296243(n+1)]`
-/

namespace A329095.P7871655156322027961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P7871655156322027961

/-! ## A329095.P18411678247805433943

`∩[A025020(n+1), A317439(n+1)]`
-/

namespace A329095.P18411678247805433943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A329095.P18411678247805433943

/-! ## A329095.P2956753712199704439

`eq[(-1)^n+1, A020649(n+3)]+3`
-/

namespace A329095.P2956753712199704439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020649 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 3

end

end A329095.P2956753712199704439

/-! ## A329095.P8471961022841405454

`eq[0, A091396(A093178(n))]`
-/

namespace A329095.P8471961022841405454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091396 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A329095.P8471961022841405454

/-! ## A329095.P17618835327695366582

`filter[A025020(n+1), A000035(#)]`
-/

namespace A329095.P17618835327695366582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A329095.P17618835327695366582

/-! ## A329095.P18443898307445396069

`filter[A025020(n+1), A006519(#)]`
-/

namespace A329095.P18443898307445396069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006519 (f1 j).toNat = 1) n)

end

end A329095.P18443898307445396069

/-! ## A329095.P3443553782633563202

`filter[A025020(n+1), A266070(#)]`
-/

namespace A329095.P3443553782633563202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A329095.P3443553782633563202

/-! ## A329095.P10995722543832415720

`filter[A025020(n+1), A266719(#)]`
-/

namespace A329095.P10995722543832415720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A329095.P10995722543832415720

/-! ## A329095.P9884508166126403279

`filter[A025020(n+1), A296066(#)]`
-/

namespace A329095.P9884508166126403279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A329095.P9884508166126403279

/-! ## A329095.P6915623319754082750

`eq[A135523(n+1), A330174(n+1)]+1`
-/

namespace A329095.P6915623319754082750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330174 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A329095.P6915623319754082750

/-! ## A329095.P914961353208544141

`lt[A087780(n+1), A170861(a(n-1))]+1` with `a(0)=1`
-/

namespace A329095.P914961353208544141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087780 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A170861 (f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A329095.P914961353208544141

/-! ## A329095.P9590751156802830806

`eq[A087780(A029579(n)), A237420(n)]`
-/

namespace A329095.P9590751156802830806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087780 (A029579 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A329095.P9590751156802830806

/-! ## A329095.P14302902756176573069

`eq[A087780(A053438(n)-n), A237420(n)]`
-/

namespace A329095.P14302902756176573069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087780 (A053438 n - (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A329095.P14302902756176573069

/-!
# A329096: Row sums of A329057.

The programs for A329096, the canonical program `A329096.P12211021530250591698` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A329096 has offset 0).

The definition of A329096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A329096.P12211021530250591698

`∑{#}[n, C(2*n-#, n)*(n+1)^(#-1)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A329096

/-- `∑{#}[n, C(2*n-#, n)*(n+1)^(#-1)]` -/
def P12211021530250591698.Spec : Prop :=
  ∀ n, P12211021530250591698.a n = (A329096 n : ℚ)

end A329096

/-!
# A329097: Expansion of Product_{p prime, k>=1} 1 / (1 + x^(p^k)).

The programs for A329097, there is no canonical definition to state claims against.
-/

/-! ## A329097.P12934084161230648355

`A260192(A074083(n)+A000217(n))`
-/

namespace A329097.P12934084161230648355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260192 (A074083 n + A000217 n).toNat

end

end A329097.P12934084161230648355

/-! ## A329097.P6513691037871795133

`A321665(n)-A010051(A034691(n))`
-/

namespace A329097.P6513691037871795133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321665 n - A010051 (A034691 n).toNat

end

end A329097.P6513691037871795133

/-! ## A329097.P7317329858764353136

`A008683(A335274(n)+A033631(n+1))`
-/

namespace A329097.P7317329858764353136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A335274 n + A033631 (n + 1)).toNat

end

end A329097.P7317329858764353136

/-! ## A329097.P4239299644011220429

`A049347(A085833(n+4)+A050226(n+1))`
-/

namespace A329097.P4239299644011220429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A085833 (n + 4) + A050226 (n + 1)).toNat

end

end A329097.P4239299644011220429

/-! ## A329097.P3286991889124204390

`A054354(A057548(n)*A063845(3*n+1))`
-/

namespace A329097.P3286991889124204390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054354 (A057548 n * A063845 (3 * n + 1)).toNat

end

end A329097.P3286991889124204390

/-!
# A329099: Expansion of 1 / (1 + Sum_{k>=1} mu(k)^2 * x^k).

The programs for A329099, there is no canonical definition to state claims against.
-/

/-! ## A329099.P11980695379492687942

`A093873(n+1)-A124010(A377322(n))`
-/

namespace A329099.P11980695379492687942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093873 (n + 1) - A124010 (A377322 n).toNat

end

end A329099.P11980695379492687942

