import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A377300: G.f.: Sum_{k>=1} k * x^(k*(7*k - 7 + 2)/2) / (1 - x^k).

The programs for A377300, there is no canonical definition to state claims against.
-/

/-! ## A377300.P9936327826352871314

`A000203(A023126(n+1)%A210895(n+1))`
-/

namespace A377300.P9936327826352871314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (Int.tmod (A023126 (n + 1)) (A210895 (n + 1))).toNat

end

end A377300.P9936327826352871314

/-! ## A377300.P3237969296706914427

`C(A032552(∑{d}[n+1, #]), (n+1)%2)`
-/

namespace A377300.P3237969296706914427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A032552 (∑ d ∈ Nat.divisors (f1 n), d)).toNat ((n + 1) % 2)

end

end A377300.P3237969296706914427

/-! ## A377300.P10803843014779295377

`A110268(A275807(n+1))`
-/

namespace A377300.P10803843014779295377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110268 (A275807 (n + 1)).toNat

end

end A377300.P10803843014779295377

/-! ## A377300.P10173379918549035945

`or(1, A031346(A140730(n)))`
-/

namespace A377300.P10173379918549035945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A031346 (A140730 n).toNat)

end

end A377300.P10173379918549035945

/-! ## A377300.P9233349140164270758

`A091084(A046961(n))`
-/

namespace A377300.P9233349140164270758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091084 (A046961 n).toNat

end

end A377300.P9233349140164270758

/-!
# A377301: G.f.: Sum_{k>=1} k * x^(k*(4*k-3)) / (1 - x^k).

The programs for A377301, there is no canonical definition to state claims against.
-/

/-! ## A377301.P12076551953810832742

`and(2, A327082(2*n+5))+1`
-/

namespace A377301.P12076551953810832742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A327082 (2 * n + 5)) + 1

end

end A377301.P12076551953810832742

/-! ## A377301.P11839192170387385435

`gcd(3, A276871(2*(n+2))-n)`
-/

namespace A377301.P11839192170387385435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A276871 (2 * (n + 2)) - (n : ℤ))

end

end A377301.P11839192170387385435

/-! ## A377301.P7052932996167949496

`A055229(A000792(n))`
-/

namespace A377301.P7052932996167949496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055229 (A000792 n).toNat

end

end A377301.P7052932996167949496

/-! ## A377301.P9648153411130529524

`A040226(A128271(n+1))`
-/

namespace A377301.P9648153411130529524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040226 (A128271 (n + 1)).toNat

end

end A377301.P9648153411130529524

/-! ## A377301.P5896412545449166000

`A365426(A209725(n+1))`
-/

namespace A377301.P5896412545449166000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365426 (A209725 (n + 1)).toNat

end

end A377301.P5896412545449166000

/-!
# A377304: a(n) is the number of distinct cuboids whose edges are divisors of n.

The programs for A377304, the canonical program `A377304.P8947951460209608358` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377304 has offset 1).

The definition of A377304 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377304.P8947951460209608358

`C(A000005(n+1)+2, 3)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A377304

/-- `C(A000005(n+1)+2, 3)` -/
def P8947951460209608358.Spec : Prop :=
  ∀ n, (P8947951460209608358.a n : ℤ) = A377304 (n + 1)

theorem P8947951460209608358.correct : P8947951460209608358.Spec := by
  intro n
  simp only [A377304, Nat.add_sub_cancel]

end A377304

/-! ## A377304.P7889406037184865803

`(A000005(n+1)^3+3*A000005(n+1)²+2*A000005(n+1))/6`
-/

namespace A377304.P7889406037184865803
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) ^ 3 + 3 * A000005 (n + 1) ^ 2 + 2 * A000005 (n + 1) : ℚ) / 6

end

end A377304.P7889406037184865803

namespace A377304

/-- `(A000005(n+1)^3+3*A000005(n+1)²+2*A000005(n+1))/6` -/
def P7889406037184865803.Spec : Prop :=
  ∀ n, P7889406037184865803.a n = (A377304 (n + 1) : ℚ)

end A377304

/-! ## A377304.P2043924642906037945

`C(2+∏{e}[1+n, #+1], 3)`
-/

namespace A377304.P2043924642906037945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) 3

end

end A377304.P2043924642906037945

namespace A377304

/-- `C(2+∏{e}[1+n, #+1], 3)` -/
def P2043924642906037945.Spec : Prop :=
  ∀ n, (P2043924642906037945.a n : ℤ) = A377304 (n + 1)

end A377304

/-! ## A377304.P11428820778765000682

`C(∑{d}[n+1, gcd(n, #)]+2, 3)`
-/

namespace A377304.P11428820778765000682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d + 2) 3

end

end A377304.P11428820778765000682

namespace A377304

/-- `C(∑{d}[n+1, gcd(n, #)]+2, 3)` -/
def P11428820778765000682.Spec : Prop :=
  ∀ n, (P11428820778765000682.a n : ℤ) = A377304 (n + 1)

end A377304

/-! ## A377304.P8766024404034760293

`C(∑{d}[n+1, ceil(2/#)]+1, 3)`
-/

namespace A377304.P8766024404034760293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), ⌈2 / (d : ℚ)⌉ + 1).toNat 3

end

end A377304.P8766024404034760293

namespace A377304

/-- `C(∑{d}[n+1, ceil(2/#)]+1, 3)` -/
def P8766024404034760293.Spec : Prop :=
  ∀ n, (P8766024404034760293.a n : ℤ) = A377304 (n + 1)

end A377304

/-! ## A377304.P17916413649398192966

`∑{d}[n+1, A086222(#)]`
-/

namespace A377304.P17916413649398192966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A086222 d

end

end A377304.P17916413649398192966

namespace A377304

/-- `∑{d}[n+1, A086222(#)]` -/
def P17916413649398192966.Spec : Prop :=
  ∀ n, P17916413649398192966.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P2194903288510923318

`C(2+Δ[A006218(n)], 3)`
-/

namespace A377304.P2194903288510923318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + (f1 (n + 1) - f1 n)).toNat 3

end

end A377304.P2194903288510923318

namespace A377304

/-- `C(2+Δ[A006218(n)], 3)` -/
def P2194903288510923318.Spec : Prop :=
  ∀ n, (P2194903288510923318.a n : ℤ) = A377304 (n + 1)

end A377304

/-! ## A377304.P13988346547195304112

`A000292(∑{d}[n+1, gcd(n, #)])`
-/

namespace A377304.P13988346547195304112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d)

end

end A377304.P13988346547195304112

namespace A377304

/-- `A000292(∑{d}[n+1, gcd(n, #)])` -/
def P13988346547195304112.Spec : Prop :=
  ∀ n, P13988346547195304112.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P16472381939989372724

`A005232(A114003(n+1))`
-/

namespace A377304.P16472381939989372724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 (A114003 (n + 1)).toNat

end

end A377304.P16472381939989372724

namespace A377304

/-- `A005232(A114003(n+1))` -/
def P16472381939989372724.Spec : Prop :=
  ∀ n, P16472381939989372724.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P13372508252213603195

`A058187(A086369(n+1))`
-/

namespace A377304.P13372508252213603195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058187 (A086369 (n + 1)).toNat

end

end A377304.P13372508252213603195

namespace A377304

/-- `A058187(A086369(n+1))` -/
def P13372508252213603195.Spec : Prop :=
  ∀ n, P13372508252213603195.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P2112641256703156490

`A094415(A066446(n+1))`
-/

namespace A377304.P2112641256703156490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094415 (A066446 (n + 1)).toNat

end

end A377304.P2112641256703156490

namespace A377304

/-- `A094415(A066446(n+1))` -/
def P2112641256703156490.Spec : Prop :=
  ∀ n, P2112641256703156490.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P11477541315946966139

`A014370(A184389(n+1))`
-/

namespace A377304.P11477541315946966139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014370 (A184389 (n + 1)).toNat

end

end A377304.P11477541315946966139

namespace A377304

/-- `A014370(A184389(n+1))` -/
def P11477541315946966139.Spec : Prop :=
  ∀ n, P11477541315946966139.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P10858369594632843452

`A128505(A337175(n+1))`
-/

namespace A377304.P10858369594632843452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128505 (A337175 (n + 1)).toNat

end

end A377304.P10858369594632843452

namespace A377304

/-- `A128505(A337175(n+1))` -/
def P10858369594632843452.Spec : Prop :=
  ∀ n, P10858369594632843452.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P6554725570002890848

`A008804(A319410(n+1))`
-/

namespace A377304.P6554725570002890848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008804 (A319410 (n + 1)).toNat

end

end A377304.P6554725570002890848

namespace A377304

/-- `A008804(A319410(n+1))` -/
def P6554725570002890848.Spec : Prop :=
  ∀ n, P6554725570002890848.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P9693310074549934430

`A133826(A337524(n+1))`
-/

namespace A377304.P9693310074549934430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133826 (A337524 (n + 1)).toNat

end

end A377304.P9693310074549934430

namespace A377304

/-- `A133826(A337524(n+1))` -/
def P9693310074549934430.Spec : Prop :=
  ∀ n, P9693310074549934430.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P11118155726921827105

`C(∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]+2, 3)`
-/

namespace A377304.P11118155726921827105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋) + 2).toNat 3

end

end A377304.P11118155726921827105

namespace A377304

/-- `C(∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]+2, 3)` -/
def P11118155726921827105.Spec : Prop :=
  ∀ n, (P11118155726921827105.a n : ℤ) = A377304 (n + 1)

end A377304

/-! ## A377304.P17139643018047114479

`A007426(A100577(n+1))`
-/

namespace A377304.P17139643018047114479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007426 (A100577 (n + 1)).toNat

end

end A377304.P17139643018047114479

namespace A377304

/-- `A007426(A100577(n+1))` -/
def P17139643018047114479.Spec : Prop :=
  ∀ n, P17139643018047114479.a n = A377304 (n + 1)

end A377304

/-! ## A377304.P18068196577905365791

`A349124(A338506(n+1))`
-/

namespace A377304.P18068196577905365791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349124 (A338506 (n + 1)).toNat

end

end A377304.P18068196577905365791

namespace A377304

/-- `A349124(A338506(n+1))` -/
def P18068196577905365791.Spec : Prop :=
  ∀ n, P18068196577905365791.a n = A377304 (n + 1)

end A377304

/-!
# A377306: Numbers that are not the sum of the first k fourth powers.

The programs for A377306, the canonical program `A377306.P13501222665041084625` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377306 has offset 1).

The definition of A377306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377306.P13501222665041084625

`comp[∑[n^4]]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377306

/-- `comp[∑[n^4]]` -/
def P13501222665041084625.Spec : Prop :=
  ∀ n, (P13501222665041084625.a n : ℤ) = A377306 (n + 1)

theorem P13501222665041084625.correct : P13501222665041084625.Spec := by
  intro n
  simp only [A377306, Nat.add_sub_cancel]

end A377306

/-! ## A377306.P7635038174500740086

`and(comp[∑[n²²]], -1)`
-/

namespace A377306.P7635038174500740086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (-1)

end

end A377306.P7635038174500740086

namespace A377306

/-- `and(comp[∑[n²²]], -1)` -/
def P7635038174500740086.Spec : Prop :=
  ∀ n, P7635038174500740086.a n = A377306 (n + 1)

end A377306

/-! ## A377306.P12247313266629381794

`comp[a(n-1)+n²²]` with `a(0)=0`
-/

namespace A377306.P12247313266629381794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A377306.P12247313266629381794

namespace A377306

/-- `comp[a(n-1)+n²²]` -/
def P12247313266629381794.Spec : Prop :=
  ∀ n, (P12247313266629381794.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P11573116312306070754

`comp[∑[∑{digits}[n, #]²²]-1]+1`
-/

namespace A377306.P11573116312306070754
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P11573116312306070754

namespace A377306

/-- `comp[∑[∑{digits}[n, #]²²]-1]+1` -/
def P11573116312306070754.Spec : Prop :=
  ∀ n, (P11573116312306070754.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P10626963257913627616

`comp[∑[C(n+1, n)²²]-1]+1`
-/

namespace A377306.P10626963257913627616
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) n ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P10626963257913627616

namespace A377306

/-- `comp[∑[C(n+1, n)²²]-1]+1` -/
def P10626963257913627616.Spec : Prop :=
  ∀ n, (P10626963257913627616.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P15430702331745942094

`comp[(n+1)^4+a(n-1)]+1` with `a(0)=0`
-/

namespace A377306.P15430702331745942094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1) ^ 4 + f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A377306.P15430702331745942094

namespace A377306

/-- `comp[(n+1)^4+a(n-1)]+1` -/
def P15430702331745942094.Spec : Prop :=
  ∀ n, (P15430702331745942094.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P17959042237307767387

`comp[A000538(n)-1]+1`
-/

namespace A377306.P17959042237307767387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P17959042237307767387

namespace A377306

/-- `comp[A000538(n)-1]+1` -/
def P17959042237307767387.Spec : Prop :=
  ∀ n, (P17959042237307767387.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P10102441853443947454

`comp[∑[A000583(n)]-1]+1`
-/

namespace A377306.P10102441853443947454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P10102441853443947454

namespace A377306

/-- `comp[∑[A000583(n)]-1]+1` -/
def P10102441853443947454.Spec : Prop :=
  ∀ n, (P10102441853443947454.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P10715672229442647668

`comp[∑[A055013(n)]-1]+1`
-/

namespace A377306.P10715672229442647668
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055013 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P10715672229442647668

namespace A377306

/-- `comp[∑[A055013(n)]-1]+1` -/
def P10715672229442647668.Spec : Prop :=
  ∀ n, (P10715672229442647668.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P2905112429157721148

`comp[∑[A000290(n)²]-1]+1`
-/

namespace A377306.P2905112429157721148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P2905112429157721148

namespace A377306

/-- `comp[∑[A000290(n)²]-1]+1` -/
def P2905112429157721148.Spec : Prop :=
  ∀ n, (P2905112429157721148.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P5351135064324953812

`comp[∑[(A005563(n)+1)²]-1]+1`
-/

namespace A377306.P5351135064324953812
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005563 n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377306.P5351135064324953812

namespace A377306

/-- `comp[∑[(A005563(n)+1)²]-1]+1` -/
def P5351135064324953812.Spec : Prop :=
  ∀ n, (P5351135064324953812.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P9825113847116792314

`A028310(comp[∑[n²²]])`
-/

namespace A377306.P9825113847116792314
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A377306.P9825113847116792314

namespace A377306

/-- `A028310(comp[∑[n²²]])` -/
def P9825113847116792314.Spec : Prop :=
  ∀ n, P9825113847116792314.a n = A377306 (n + 1)

end A377306

/-! ## A377306.P16129401632306353036

`fp[fp[comp[∑[n²²]]]]`
-/

namespace A377306.P16129401632306353036
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A377306.P16129401632306353036

namespace A377306

/-- `fp[fp[comp[∑[n²²]]]]` -/
def P16129401632306353036.Spec : Prop :=
  ∀ n, (P16129401632306353036.a n : ℤ) = A377306 (n + 1)

end A377306

/-! ## A377306.P8375688784120395966

`fp[n+1-fp[∑[n²²]]]`
-/

namespace A377306.P8375688784120395966
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377306.P8375688784120395966

namespace A377306

/-- `fp[n+1-fp[∑[n²²]]]` -/
def P8375688784120395966.Spec : Prop :=
  ∀ n, (P8375688784120395966.a n : ℤ) = A377306 (n + 1)

end A377306

/-!
# A377308: All winning positions of Gordon Hamilton's Jumping Frogs game, encoded as even numbers by their prime-factorization exponents.

The programs for A377308, there is no canonical definition to state claims against.
-/

/-! ## A377308.P662657808255250806

`A005153(lt[A055830(2*n+1), A291810(n+1)])`
-/

namespace A377308.P662657808255250806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A377308.P662657808255250806

/-! ## A377308.P1826802794791787389

`A345000(A085279(n))+A139252(n+1)`
-/

namespace A377308.P1826802794791787389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345000 (A085279 n).toNat + A139252 (n + 1)

end

end A377308.P1826802794791787389

/-! ## A377308.P9097144391198545192

`A339890(A329669(n))+A000040(n+1)`
-/

namespace A377308.P9097144391198545192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339890 (A329669 n).toNat + A000040 (n + 1)

end

end A377308.P9097144391198545192

/-! ## A377308.P2145671327273774189

`A005153(lt[A262949(n), A014190(n+1)])`
-/

namespace A377308.P2145671327273774189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262949 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A377308.P2145671327273774189

/-! ## A377308.P2946496581285560333

`A062756(Δ[A122852(n)])+A000040(n+1)`
-/

namespace A377308.P2946496581285560333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062756 (f1 (n + 1) - f1 n).toNat + A000040 (n + 1)

end

end A377308.P2946496581285560333

/-!
# A377310: Divisibility sequence associated with elliptic curve y^2 + y = x^3 - x^2 - 2x + 2 and point (1, 0).

The programs for A377310, the canonical program `A377310.P8912507436105376598` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377310 has offset 0).

The definition of A377310 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377310.P8912507436105376598

`A210098(2*n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377310

/-- `A210098(2*n)` -/
def P8912507436105376598.Spec : Prop :=
  ∀ n, P8912507436105376598.a n = A377310 n

theorem P8912507436105376598.correct : P8912507436105376598.Spec := by
  intro n
  simp only [A377310]

end A377310

/-! ## A377310.P16413158638456121501

`(a(n-1)*a(n-3)-a(n-2)²)/a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=-3`
-/

namespace A377310.P16413158638456121501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 1, 1, -3] fun n a =>
  (a (n - 1) * a (n - 3) - a (n - 2) ^ 2) / a (n - 4)

end

end A377310.P16413158638456121501

namespace A377310

/-- `(a(n-1)*a(n-3)-a(n-2)²)/a(n-4)` -/
def P16413158638456121501.Spec : Prop :=
  ∀ n, P16413158638456121501.a n = (A377310 n : ℚ)

end A377310

/-! ## A377310.P18367922769531135361

`e^(a(n-1)*a(n-3)-a(n-2))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=-3, a(5)=-4, a(6)=-13, a(7)=23, a(8)=87, a(9)=415`
-/

namespace A377310.P18367922769531135361
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 1, 1, -3, -4, -13, 23, 87, 415] fun n a =>
  Real.exp 1 ^ (a (n - 1) * a (n - 3) - a (n - 2))

end

end A377310.P18367922769531135361

namespace A377310

/-- `e^(a(n-1)*a(n-3)-a(n-2))` -/
def P18367922769531135361.Spec : Prop :=
  ∀ n, P18367922769531135361.a n = (A377310 n : ℝ)

end A377310

/-!
# A377313: Numbers that are not hexateron (5-simplex) numbers.

The programs for A377313, the canonical program `A377313.P481595585610234576` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377313 has offset 1).

The definition of A377313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377313.P481595585610234576

`comp[C(n, 5)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377313

/-- `comp[C(n, 5)]` -/
def P481595585610234576.Spec : Prop :=
  ∀ n, (P481595585610234576.a n : ℤ) = A377313 (n + 1)

theorem P481595585610234576.correct : P481595585610234576.Spec := by
  intro n
  simp only [A377313, Nat.add_sub_cancel]

end A377313

/-! ## A377313.P16033697512230101700

`comp[∑[∑[∑[∑[n]]]]]`
-/

namespace A377313.P16033697512230101700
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
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A377313.P16033697512230101700

namespace A377313

/-- `comp[∑[∑[∑[∑[n]]]]]` -/
def P16033697512230101700.Spec : Prop :=
  ∀ n, (P16033697512230101700.a n : ℤ) = A377313 (n + 1)

end A377313

/-! ## A377313.P13190938061923997847

`eq[0, char[C(n, 5)]]`
-/

namespace A377313.P13190938061923997847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 5

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377313.P13190938061923997847

namespace A377313

/-- `eq[0, char[C(n, 5)]]` -/
def P13190938061923997847.Spec : Prop :=
  ∀ n, (P13190938061923997847.a n : ℤ) = A377313 (n + 1)

end A377313

/-! ## A377313.P17528449290988178428

`lt[char[C(n, 5)], 1]`
-/

namespace A377313.P17528449290988178428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 5

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A377313.P17528449290988178428

namespace A377313

/-- `lt[char[C(n, 5)], 1]` -/
def P17528449290988178428.Spec : Prop :=
  ∀ n, (P17528449290988178428.a n : ℤ) = A377313 (n + 1)

end A377313

/-! ## A377313.P12972367568616114908

`lt[char[∑[∑[∑[∑[n]]]]], 1]`
-/

namespace A377313.P12972367568616114908
noncomputable section

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f7 j) n

end

end A377313.P12972367568616114908

namespace A377313

/-- `lt[char[∑[∑[∑[∑[n]]]]], 1]` -/
def P12972367568616114908.Spec : Prop :=
  ∀ n, (P12972367568616114908.a n : ℤ) = A377313 (n + 1)

end A377313

/-! ## A377313.P2047407145229922618

`A000194(A001650(A167384(n+1)))+n`
-/

namespace A377313.P2047407145229922618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A001650 (A167384 (n + 1)).toNat).toNat + (n : ℤ)

end

end A377313.P2047407145229922618

namespace A377313

/-- `A000194(A001650(A167384(n+1)))+n` -/
def P2047407145229922618.Spec : Prop :=
  ∀ n, P2047407145229922618.a n = A377313 (n + 1)

end A377313

/-!
# A377314: a(n) = coefficient of the term that is independent of 2^(1/3) and 2^(2/3) in the expansion of (1 + 2^(1/3) + 2^(2/3))^n.

The programs for A377314, the canonical program `A377314.P2318958476718803484` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377314 has offset 0).

The definition of A377314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377314.P14554231610431719573

`ogf((1-2x-x^2)/(1-3x-3x^2-x^3))`
-/

namespace A377314.P14554231610431719573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1] [1, -3, -3, -1] n

end

end A377314.P14554231610431719573

namespace A377314

/-- `ogf((1-2x-x^2)/(1-3x-3x^2-x^3))` -/
def P14554231610431719573.Spec : Prop :=
  ∀ n, P14554231610431719573.a n = A377314 n

/-- Found by the tactic `generating_function`. -/
theorem P14554231610431719573.correct : P14554231610431719573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377314, Nat.add_sub_cancel, A377314.P14554231610431719573.a, A377314.P2318958476718803484.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A377314

/-! ## A377314.P2318958476718803484

`3*a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377314

/-- `3*a(n-1)+3*a(n-2)+a(n-3)` -/
def P2318958476718803484.Spec : Prop :=
  ∀ n, (P2318958476718803484.a n : ℤ) = A377314 n

theorem P2318958476718803484.correct : P2318958476718803484.Spec := by
  intro n
  simp only [A377314]

end A377314

/-! ## A377314.P17702336218603782411

`a(n-3)+3*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A377314.P17702336218603782411
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5] fun n a =>
  a (n - 3) + 3 * (a (n - 1) + a (n - 2))

end

end A377314.P17702336218603782411

namespace A377314

/-- `a(n-3)+3*(a(n-1)+a(n-2))` -/
def P17702336218603782411.Spec : Prop :=
  ∀ n, (P17702336218603782411.a n : ℤ) = A377314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17702336218603782411.correct : P17702336218603782411.Spec := by
  sequence_tactic Tactics.keepers_merged [A377314] [A377314.P17702336218603782411.a, A377314.P2318958476718803484.a] []

end A377314

/-! ## A377314.P7579423328812444241

`2*A195350(n)-1`
-/

namespace A377314.P7579423328812444241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A195350 n - 1

end

end A377314.P7579423328812444241

namespace A377314

/-- `2*A195350(n)-1` -/
def P7579423328812444241.Spec : Prop :=
  ∀ n, P7579423328812444241.a n = A377314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7579423328812444241.correct : P7579423328812444241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377314] [A377314.P7579423328812444241.a, A377314.P2318958476718803484.a] [A195350, A195350.P14487404060478248188.a]

end A377314

/-! ## A377314.P3163872322760469131

`A108368(n+1)-(A377315(n)+A108368(n))`
-/

namespace A377314.P3163872322760469131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108368 (n + 1) - (A377315 n + A108368 n)

end

end A377314.P3163872322760469131

namespace A377314

/-- `A108368(n+1)-(A377315(n)+A108368(n))` -/
def P3163872322760469131.Spec : Prop :=
  ∀ n, P3163872322760469131.a n = A377314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3163872322760469131.correct : P3163872322760469131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377314] [A377314.P3163872322760469131.a, A377314.P2318958476718803484.a] [A108368, A108368.P8854178705552761750.a, A377315, A377315.P15279834304925887633.a]

end A377314

/-!
# A377315: a(n) = coefficient of 2^(1/3) in the expansion of (1 + 2^(1/3) + 2^(2/3))^n.

The programs for A377315, the canonical program `A377315.P15279834304925887633` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377315 has offset 0).

The definition of A377315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377315.P3244419687707714061

`ogf((x+x^2)/(1-3x-3x^2-x^3))`
-/

namespace A377315.P3244419687707714061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1] [1, -3, -3, -1] n

end

end A377315.P3244419687707714061

namespace A377315

/-- `ogf((x+x^2)/(1-3x-3x^2-x^3))` -/
def P3244419687707714061.Spec : Prop :=
  ∀ n, P3244419687707714061.a n = A377315 n

/-- Found by the tactic `generating_function`. -/
theorem P3244419687707714061.correct : P3244419687707714061.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377315, Nat.add_sub_cancel, A377315.P3244419687707714061.a, A377315.P15279834304925887633.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A377315

/-! ## A377315.P15279834304925887633

`3*a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377315

/-- `3*a(n-1)+3*a(n-2)+a(n-3)` -/
def P15279834304925887633.Spec : Prop :=
  ∀ n, (P15279834304925887633.a n : ℤ) = A377315 n

theorem P15279834304925887633.correct : P15279834304925887633.Spec := by
  intro n
  simp only [A377315]

end A377315

/-! ## A377315.P11864088104285465734

`a(n-3)+3*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A377315.P11864088104285465734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  a (n - 3) + 3 * (a (n - 1) + a (n - 2))

end

end A377315.P11864088104285465734

namespace A377315

/-- `a(n-3)+3*(a(n-1)+a(n-2))` -/
def P11864088104285465734.Spec : Prop :=
  ∀ n, (P11864088104285465734.a n : ℤ) = A377315 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11864088104285465734.correct : P11864088104285465734.Spec := by
  sequence_tactic Tactics.keepers_merged [A377315] [A377315.P11864088104285465734.a, A377315.P15279834304925887633.a] []

end A377315

/-! ## A377315.P13582025202095214068

`A377314(n)-a(n-1)` with `a(0)=0`
-/

namespace A377315.P13582025202095214068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A377314 n - a (n - 1)

end

end A377315.P13582025202095214068

namespace A377315

/-- `A377314(n)-a(n-1)` -/
def P13582025202095214068.Spec : Prop :=
  ∀ n, P13582025202095214068.a n = A377315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13582025202095214068.correct : P13582025202095214068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377315] [A377315.P13582025202095214068.a, A377315.P15279834304925887633.a] [A377314, A377314.P2318958476718803484.a]

end A377315

/-! ## A377315.P10514782226994084192

`∑{#}[n, C(n, #)*A377118(#)]`
-/

namespace A377315.P10514782226994084192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A377118 k

end

end A377315.P10514782226994084192

namespace A377315

/-- `∑{#}[n, C(n, #)*A377118(#)]` -/
def P10514782226994084192.Spec : Prop :=
  ∀ n, P10514782226994084192.a n = A377315 n

end A377315

/-! ## A377315.P7521773199826485189

`Δ[A108368(n)]-A377314(n)`
-/

namespace A377315.P7521773199826485189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A377314 n

end

end A377315.P7521773199826485189

namespace A377315

/-- `Δ[A108368(n)]-A377314(n)` -/
def P7521773199826485189.Spec : Prop :=
  ∀ n, P7521773199826485189.a n = A377315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7521773199826485189.correct : P7521773199826485189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377315] [A377315.P7521773199826485189.f1, A377315.P7521773199826485189.a, A377315.P15279834304925887633.a] [A108368, A108368.P8854178705552761750.a, A377314, A377314.P2318958476718803484.a]

end A377315

/-! ## A377315.P5340304554112303170

`A108368(n+1)-(A377314(n)+A108368(n))`
-/

namespace A377315.P5340304554112303170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108368 (n + 1) - (A377314 n + A108368 n)

end

end A377315.P5340304554112303170

namespace A377315

/-- `A108368(n+1)-(A377314(n)+A108368(n))` -/
def P5340304554112303170.Spec : Prop :=
  ∀ n, P5340304554112303170.a n = A377315 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5340304554112303170.correct : P5340304554112303170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377315] [A377315.P5340304554112303170.a, A377315.P15279834304925887633.a] [A108368, A108368.P8854178705552761750.a, A377314, A377314.P2318958476718803484.a]

end A377315

/-!
# A377316: Orders k of groups G such that G is a non-split extension of Inn(G) by Z(G) for at least one group G of order k.

The programs for A377316, there is no canonical definition to state claims against.
-/

/-! ## A377316.P2990667322795986837

`lt[1, A051903(gcd(1+n, A009195(n+1)))]+1`
-/

namespace A377316.P2990667322795986837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (Int.gcd (1 + n : ℤ) (A009195 (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377316.P2990667322795986837

/-! ## A377316.P17464760683236391067

`lt[-A051903(gcd(A000010(n+1), n+1)), -1]+1`
-/

namespace A377316.P17464760683236391067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A051903 (Int.gcd (A000010 (n + 1)) (n + 1 : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A377316.P17464760683236391067

/-! ## A377316.P15721693613556655185

`lt[7, A364906(n+1)]+1`
-/

namespace A377316.P15721693613556655185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364906 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377316.P15721693613556655185

/-! ## A377316.P8424382440839652983

`lt[A037805(2*(n²+1)), A000720(A284345(n))]`
-/

namespace A377316.P8424382440839652983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037805 (2 * (n ^ 2 + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A284345 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377316.P8424382440839652983

/-! ## A377316.P18193477648530636802

`lt[A122282(A350656(n)), A003415(n)]`
-/

namespace A377316.P18193477648530636802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122282 (A350656 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377316.P18193477648530636802

/-!
# A377317: Numbers k such that prime(k), prime(k)+6, and prime(k)+12 are primes.

The programs for A377317, there is no canonical definition to state claims against.
-/

/-! ## A377317.P650561224136210886

`A000720(A023241(n+1))`
-/

namespace A377317.P650561224136210886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A023241 (n + 1)).toNat

end

end A377317.P650561224136210886

/-! ## A377317.P5314768439266965328

`A061395(or(1, A023241(n+1)))`
-/

namespace A377317.P5314768439266965328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A023241 (n + 1))).toNat

end

end A377317.P5314768439266965328

/-! ## A377317.P7933837065460174642

`∑{p}[A023241(n+1), A066328(#)]`
-/

namespace A377317.P7933837065460174642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A066328 p

end

end A377317.P7933837065460174642

/-! ## A377317.P505130969904181788

`A061395(2*A023241(n+1))`
-/

namespace A377317.P505130969904181788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A023241 (n + 1)).toNat

end

end A377317.P505130969904181788

/-! ## A377317.P7701744914991603617

`∑{d}[A023241(n+1), A304818(#)]`
-/

namespace A377317.P7701744914991603617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A304818 d

end

end A377317.P7701744914991603617

/-! ## A377317.P1059039431728805926

`A056239(A023241(1+n))`
-/

namespace A377317.P1059039431728805926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A023241 (1 + n)).toNat

end

end A377317.P1059039431728805926

/-! ## A377317.P5687593215249688974

`A230980(A023241(n+1)+1)`
-/

namespace A377317.P5687593215249688974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A023241 (n + 1) + 1).toNat

end

end A377317.P5687593215249688974

/-! ## A377317.P3626493435387403287

`A036234(A023241(n+1)-1)`
-/

namespace A377317.P3626493435387403287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A023241 (n + 1) - 1).toNat

end

end A377317.P3626493435387403287

/-! ## A377317.P4778036881959440680

`A204892(A023241(n+1)-2)`
-/

namespace A377317.P4778036881959440680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A023241 (n + 1) - 2).toNat

end

end A377317.P4778036881959440680

/-! ## A377317.P2519113941500345034

`A003963(or(1, A023241(n+1)))`
-/

namespace A377317.P2519113941500345034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (Int.lor 1 (A023241 (n + 1))).toNat

end

end A377317.P2519113941500345034

/-!
# A377318: Numbers k such that prime(k), prime(k)+6, prime(k)+12, and prime(k)+18 are primes.

The programs for A377318, there is no canonical definition to state claims against.
-/

/-! ## A377318.P8691975811875260478

`A000720(A023271(n+1))`
-/

namespace A377318.P8691975811875260478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A023271 (n + 1)).toNat

end

end A377318.P8691975811875260478

/-! ## A377318.P17728201411635747988

`A061395(or(1, A023271(1+n)))`
-/

namespace A377318.P17728201411635747988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A023271 (1 + n))).toNat

end

end A377318.P17728201411635747988

/-! ## A377318.P16176807671538687604

`∑{d}[A023271(n+1), A061395(#)]`
-/

namespace A377318.P16176807671538687604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A377318.P16176807671538687604

/-!
# A377319: a(n) is the smallest positive integer k such that n + k and n - k have the same number of divisors.

The programs for A377319, there is no canonical definition to state claims against.
-/

/-! ## A377319.P16860201621885388997

`A135010(A291700(n+1)+A028982(n+1))`
-/

namespace A377319.P16860201621885388997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A291700 (n + 1) + A028982 (n + 1)).toNat

end

end A377319.P16860201621885388997

/-! ## A377319.P5068934197123947498

`A374757(A184625(n+1)+A056906(n+4))`
-/

namespace A377319.P5068934197123947498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374757 (A184625 (n + 1) + A056906 (n + 4)).toNat

end

end A377319.P5068934197123947498

/-! ## A377319.P11356970518598945018

`A187447(A352297(n+5)+A122080(n+1))`
-/

namespace A377319.P11356970518598945018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187447 (A352297 (n + 5) + A122080 (n + 1)).toNat

end

end A377319.P11356970518598945018

/-! ## A377319.P17565822393999484177

`A124768(A034327(2*n)*A038722(n+1))`
-/

namespace A377319.P17565822393999484177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 (A034327 (2 * n) * A038722 (n + 1)).toNat

end

end A377319.P17565822393999484177

/-! ## A377319.P418428880975475877

`gcd(A038548(A173033(n)), A062869(2*n+3))`
-/

namespace A377319.P418428880975475877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038548 (A173033 n).toNat) (A062869 (2 * n + 3))

end

end A377319.P418428880975475877

/-!
# A377321: a(n) is the smallest positive integer k such that n + k and n - k have the same number of distinct prime factors.

The programs for A377321, there is no canonical definition to state claims against.
-/

/-! ## A377321.P17635568969708813030

`A094840(A323108(n+2))`
-/

namespace A377321.P17635568969708813030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094840 (A323108 (n + 2)).toNat

end

end A377321.P17635568969708813030

/-! ## A377321.P10239508011000625149

`A026792(A281615(n+1)^A219866(n))`
-/

namespace A377321.P10239508011000625149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026792 (SequenceMachineLib.roundAway ((A281615 (n + 1) : ℚ) ^ (A219866 n : ℤ))).toNat

end

end A377321.P10239508011000625149

/-! ## A377321.P5892628384619364416

`A084114(A046085(3*n+5))+A084114(2*n+1)`
-/

namespace A377321.P5892628384619364416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084114 (A046085 (3 * n + 5)).toNat + A084114 (2 * n + 1)

end

end A377321.P5892628384619364416

/-! ## A377321.P6479962375506818307

`A115575(A178364(n+1)+1)`
-/

namespace A377321.P6479962375506818307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115575 (A178364 (n + 1) + 1).toNat

end

end A377321.P6479962375506818307

/-! ## A377321.P1719087386816375357

`A036036(∑[A239741(n+1)+2])`
-/

namespace A377321.P1719087386816375357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239741 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036036 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A377321.P1719087386816375357

/-!
# A377322: Number of cells that are a distance of n away in an order-5 hyperbolic square tiling.

The programs for A377322, the canonical program `A377322.P371558904762661278` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377322 has offset 0).

The definition of A377322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377322.P371558904762661278

`ogf((1+2x+4x^2+2x^3+x^4)/(1-2x-2x^3+x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377322

/-- `ogf((1+2x+4x^2+2x^3+x^4)/(1-2x-2x^3+x^4))` -/
def P371558904762661278.Spec : Prop :=
  ∀ n, P371558904762661278.a n = A377322 n

theorem P371558904762661278.correct : P371558904762661278.Spec := by
  intro n
  simp only [A377322]

end A377322

/-! ## A377322.P17022841855729359354

`A316470(record[∑{p}[2*n, C(#, n-1)]]+2^n)`
-/

namespace A377322.P17022841855729359354
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p ((n : ℤ) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316470 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 ^ n)

end

end A377322.P17022841855729359354

namespace A377322

/-- `A316470(record[∑{p}[2*n, C(#, n-1)]]+2^n)` -/
def P17022841855729359354.Spec : Prop :=
  ∀ n, P17022841855729359354.a n = A377322 n

end A377322

/-!
# A377323: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x)^3)/A(x).

The programs for A377323, there is no canonical definition to state claims against.
-/

/-! ## A377323.P9355590046172384002

`A271866(A271841(n))`
-/

namespace A377323.P9355590046172384002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271866 (A271841 n).toNat

end

end A377323.P9355590046172384002

/-!
# A377324: E.g.f. satisfies A(x) = 1 + (exp(x*A(x)^3) - 1)/A(x).

The programs for A377324, there is no canonical definition to state claims against.
-/

/-! ## A377324.P18153042364803552142

`A026347(n!²)`
-/

namespace A377324.P18153042364803552142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026347 (Nat.factorial n ^ 2)

end

end A377324.P18153042364803552142

/-!
# A377325: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x))/A(x).

The programs for A377325, there is no canonical definition to state claims against.
-/

/-! ## A377325.P7352754726193972279

`A116981(A000111(n))`
-/

namespace A377325.P7352754726193972279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116981 (A000111 n).toNat

end

end A377325.P7352754726193972279

/-! ## A377325.P5713932549920121010

`A239639(A087218(n))`
-/

namespace A377325.P5713932549920121010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239639 (A087218 n).toNat

end

end A377325.P5713932549920121010

/-!
# A377326: E.g.f. satisfies A(x) = 1 + (exp(x*A(x)) - 1)/A(x).

The programs for A377326, there is no canonical definition to state claims against.
-/

/-! ## A377326.P7507763638722268262

`A065033(A189780(n)+A163626(n))`
-/

namespace A377326.P7507763638722268262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A189780 n + A163626 n).toNat

end

end A377326.P7507763638722268262

/-! ## A377326.P9316081515993542905

`A110654(A189780(n)+A163626(n))`
-/

namespace A377326.P9316081515993542905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A189780 n + A163626 n).toNat

end

end A377326.P9316081515993542905

/-!
# A377327: E.g.f. satisfies A(x) = 1 - A(x)^2 * log(1 - x*A(x)^3).

The programs for A377327, there is no canonical definition to state claims against.
-/

/-! ## A377327.P10679457004004007419

`A098238(A002275(n))+abs(A028296(n))`
-/

namespace A377327.P10679457004004007419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098238 (A002275 n).toNat + |A028296 n|

end

end A377327.P10679457004004007419

/-!
# A377328: E.g.f. satisfies A(x) = 1 + A(x)^2 * (exp(x*A(x)^3) - 1).

The programs for A377328, there is no canonical definition to state claims against.
-/

/-! ## A377328.P10604556837036625742

`A378604(A008544(n)*A165534(n+1))`
-/

namespace A377328.P10604556837036625742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378604 (A008544 n * A165534 (n + 1)).toNat

end

end A377328.P10604556837036625742

/-!
# A377329: E.g.f. satisfies A(x) = 1 - A(x)^2 * log(1 - x*A(x)^2).

The programs for A377329, there is no canonical definition to state claims against.
-/

/-! ## A377329.P5033641301763577766

`A360338(n)+A048865(A360344(n))`
-/

namespace A377329.P5033641301763577766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360338 n + A048865 (A360344 n).toNat

end

end A377329.P5033641301763577766

/-!
# A377330: E.g.f. satisfies A(x) = 1 + A(x)^2 * (exp(x*A(x)^2) - 1).

The programs for A377330, there is no canonical definition to state claims against.
-/

/-! ## A377330.P9709310567893135547

`A058183(A270923(n)-A000045(n))`
-/

namespace A377330.P9709310567893135547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058183 (A270923 n - A000045 n).toNat

end

end A377330.P9709310567893135547

/-!
# A377332: Positive integers k such that there exists a fully symmetric k-celled polycube, i.e., such that A376971(k) > 0.

The programs for A377332, there is no canonical definition to state claims against.
-/

/-! ## A377332.P2335672603588335394

`lt[0, A376971(n+1)]+1`
-/

namespace A377332.P2335672603588335394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376971 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377332.P2335672603588335394

/-!
# A377333: Positive integers k such that there does not exist a fully symmetric k-celled polycube, i.e., such that A376971(k) = 0.

The programs for A377333, there is no canonical definition to state claims against.
-/

/-! ## A377333.P8229280729143754240

`eq[0, A376971(n+1)]+1`
-/

namespace A377333.P8229280729143754240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376971 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377333.P8229280729143754240

/-! ## A377333.P16048568489739154815

`lt[A376971(n+2), 1]+2`
-/

namespace A377333.P16048568489739154815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376971 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A377333.P16048568489739154815

/-! ## A377333.P13067691881095887279

`eq[0, A376971(A028310(n))]`
-/

namespace A377333.P13067691881095887279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376971 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377333.P13067691881095887279

/-!
# A377334: Number of n-celled polycubes with full symmetry and the rotation point of the symmetries in the center of a cell (that may or may not be part of the polycube).

The programs for A377334, there is no canonical definition to state claims against.
-/

/-! ## A377334.P10899982456029048188

`C(A376971(n+1), A014963(A164020(n)))`
-/

namespace A377334.P10899982456029048188
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A376971 (n + 1)).toNat (A014963 (A164020 n).toNat).toNat

end

end A377334.P10899982456029048188

/-! ## A377334.P3468137000294937635

`and(A045598(n+1), A376971(n+1))`
-/

namespace A377334.P3468137000294937635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A045598 (n + 1)) (A376971 (n + 1))

end

end A377334.P3468137000294937635

/-! ## A377334.P376464871349546680

`and(A057296(n+1), A376971(n+1))`
-/

namespace A377334.P376464871349546680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057296 (n + 1)) (A376971 (n + 1))

end

end A377334.P376464871349546680

/-! ## A377334.P7197371710617137401

`and(A276311(n+1), A376971(n+1))`
-/

namespace A377334.P7197371710617137401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A276311 (n + 1)) (A376971 (n + 1))

end

end A377334.P7197371710617137401

/-! ## A377334.P627218393689110118

`and(A045598(n+1), A377336(A167614(n+2)))`
-/

namespace A377334.P627218393689110118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A045598 (n + 1)) (A377336 (A167614 (n + 2)).toNat)

end

end A377334.P627218393689110118

/-!
# A377336: Square array read by antidiagonals: T(n,k) is the number of fully symmetric, k-celled, n-dimensional polyhypercubes; n >= 0, k >= 1.

The programs for A377336, there is no canonical definition to state claims against.
-/

/-! ## A377336.P3810442995398612653

`A355432(n+1)^A029306(A048993(n))`
-/

namespace A377336.P3810442995398612653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A355432 (n + 1) : ℚ) ^ (A029306 (A048993 n).toNat : ℤ)

end

end A377336.P3810442995398612653

/-! ## A377336.P4087123826319162857

`A080101(A285824(n)+1)`
-/

namespace A377336.P4087123826319162857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080101 (A285824 n + 1).toNat

end

end A377336.P4087123826319162857

/-! ## A377336.P17286218974303330551

`A080225(n+1)^A028242(A123125(n))`
-/

namespace A377336.P17286218974303330551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080225 (n + 1) : ℚ) ^ (A028242 (A123125 n).toNat : ℤ)

end

end A377336.P17286218974303330551

/-! ## A377336.P1999100386584617854

`A122841(n+1)^A122849(A097805(n))`
-/

namespace A377336.P1999100386584617854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122841 (n + 1) : ℚ) ^ (A122849 (A097805 n).toNat : ℤ)

end

end A377336.P1999100386584617854

/-! ## A377336.P7390770612192174614

`A355432(n+1)^A023416(A123125(n))`
-/

namespace A377336.P7390770612192174614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A355432 (n + 1) : ℚ) ^ (A023416 (A123125 n).toNat : ℤ)

end

end A377336.P7390770612192174614

/-!
# A377339: E.g.f. satisfies A(x) = ( 1 + (exp(x*A(x)) - 1)/A(x) )^2.

The programs for A377339, there is no canonical definition to state claims against.
-/

/-! ## A377339.P13843388846638566577

`A055034(A219262(n)+A143293(n))`
-/

namespace A377339.P13843388846638566577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (A219262 n + A143293 n).toNat

end

end A377339.P13843388846638566577

/-! ## A377339.P15248737382549664701

`A276796(or(A011782(n), A135920(n+1)))`
-/

namespace A377339.P15248737382549664701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276796 (Int.lor (A011782 n) (A135920 (n + 1))).toNat

end

end A377339.P15248737382549664701

/-!
# A377340: E.g.f. satisfies A(x) = ( 1 + (exp(x*A(x)) - 1)/A(x) )^3.

The programs for A377340, there is no canonical definition to state claims against.
-/

/-! ## A377340.P8453817073467134189

`∑[A175306(A020555(n))]`
-/

namespace A377340.P8453817073467134189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175306 (A020555 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377340.P8453817073467134189

/-!
# A377347: E.g.f. satisfies A(x) = 1 + (exp(x*A(x)^2) - 1)/A(x)^2.

The programs for A377347, there is no canonical definition to state claims against.
-/

/-! ## A377347.P5973238451033456195

`A129263(A212247(n))`
-/

namespace A377347.P5973238451033456195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129263 (A212247 n).toNat

end

end A377347.P5973238451033456195

/-! ## A377347.P4180670895684549623

`A348158(A367908(n!))`
-/

namespace A377347.P4180670895684549623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348158 (A367908 (Nat.factorial n)).toNat

end

end A377347.P4180670895684549623

/-!
# A377348: E.g.f. satisfies A(x) = 1 + (exp(x*A(x)^3) - 1)/A(x)^3.

The programs for A377348, there is no canonical definition to state claims against.
-/

/-! ## A377348.P87780138134157972

`A194509(A086331(n)+n)`
-/

namespace A377348.P87780138134157972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194509 (A086331 n + (n : ℤ)).toNat

end

end A377348.P87780138134157972

/-! ## A377348.P13408020605545550925

`A145393((2-A001372(n))²)`
-/

namespace A377348.P13408020605545550925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145393 ((2 - A001372 n) ^ 2).toNat

end

end A377348.P13408020605545550925

/-!
# A377349: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x)^2)/A(x)^2.

The programs for A377349, there is no canonical definition to state claims against.
-/

/-! ## A377349.P1811651432232342739

`A400309(A369906(n))`
-/

namespace A377349.P1811651432232342739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400309 (A369906 n).toNat

end

end A377349.P1811651432232342739

/-! ## A377349.P8776687965434324878

`A241183(A186925(n)+∑[n])`
-/

namespace A377349.P8776687965434324878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241183 (A186925 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A377349.P8776687965434324878

/-!
# A377350: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x)^3)/A(x)^3.

The programs for A377350, there is no canonical definition to state claims against.
-/

/-! ## A377350.P14416034880787299898

`A238343(n)+A057355(A152554(n))`
-/

namespace A377350.P14416034880787299898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 n + A057355 (A152554 n).toNat

end

end A377350.P14416034880787299898

/-! ## A377350.P5319250393302625979

`A004396(A060223(n)*A352702(n))`
-/

namespace A377350.P5319250393302625979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A060223 n * A352702 n).toNat

end

end A377350.P5319250393302625979

/-!
# A377351: Lexicographically earliest sequence of positive integers such that the means of consecutive terms are all distinct.

The programs for A377351, there is no canonical definition to state claims against.
-/

/-! ## A377351.P8056620746052401969

`A033808(n+1)-A033808(n)`
-/

namespace A377351.P8056620746052401969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033808 (n + 1) - A033808 n

end

end A377351.P8056620746052401969

/-! ## A377351.P16234514213052085916

`Δ[A033808(n)]`
-/

namespace A377351.P16234514213052085916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377351.P16234514213052085916

/-!
# A377352: The smallest deficient number that begins a run of at least n consecutive deficient numbers with the same number of distinct prime factors.

The programs for A377352, there is no canonical definition to state claims against.
-/

/-! ## A377352.P2035478636269293417

`∑[A061133(a(n-1)+n)]` with `a(0)=1, a(1)=1`
-/

namespace A377352.P2035478636269293417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A061133 (f1 (n - 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377352.P2035478636269293417

/-! ## A377352.P11048727465009263558

`A016009(A148765(n+1))`
-/

namespace A377352.P11048727465009263558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016009 (A148765 (n + 1)).toNat

end

end A377352.P11048727465009263558

/-! ## A377352.P10459267369396838056

`A107753(A344604(n+1))`
-/

namespace A377352.P10459267369396838056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107753 (A344604 (n + 1)).toNat

end

end A377352.P10459267369396838056

/-! ## A377352.P10051292561435300880

`A131034(A133325(n+2))`
-/

namespace A377352.P10051292561435300880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131034 (A133325 (n + 2)).toNat

end

end A377352.P10051292561435300880

/-!
# A377353: The smallest deficient number that begins a run of at least n consecutive deficient numbers with the same number of prime factors (counted with multiplicity).

The programs for A377353, there is no canonical definition to state claims against.
-/

/-! ## A377353.P5610460650115838158

`ceil(∑[1+A004086(A203389(3*(n+1)))]/3)`
-/

namespace A377353.P5610460650115838158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A004086 (A203389 (3 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌉

end

end A377353.P5610460650115838158

/-!
# A377354: The smallest deficient number that begins a run of at least n consecutive deficient numbers with the same number of divisors.

The programs for A377354, there is no canonical definition to state claims against.
-/

/-! ## A377354.P13344096164584686801

`A348943(7*a(A095009(n+1)))` with `a(0)=1, a(1)=2`
-/

namespace A377354.P13344096164584686801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A348943 (7 * a (A095009 (n + 1)).toNat).toNat

end

end A377354.P13344096164584686801

/-!
# A377355: a(n) is the greatest k not yet in the sequence such that A374356(n) = A374356(k).

The programs for A377355, there is no canonical definition to state claims against.
-/

/-! ## A377355.P8912578620153429694

`xor(A154442(n), A188170(A146185(n+1)))`
-/

namespace A377355.P8912578620153429694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A154442 n) (A188170 (A146185 (n + 1)).toNat)

end

end A377355.P8912578620153429694

/-! ## A377355.P7669733052438060441

`A375183(n)+A369036(A266033(n+5))`
-/

namespace A377355.P7669733052438060441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375183 n + A369036 (A266033 (n + 5)).toNat

end

end A377355.P7669733052438060441

/-! ## A377355.P16555842062994110905

`or(A369036(A299071(2*(n+1))), A375183(n))`
-/

namespace A377355.P16555842062994110905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A369036 (A299071 (2 * (n + 1))).toNat) (A375183 n)

end

end A377355.P16555842062994110905

/-!
# A377356: a(n) = Product{i = 1..(n-1)} prime(i)^e_i, where prime(i)^e_i is the smallest power of prime(i) which exceeds prime(n).

The programs for A377356, the canonical program `A377356.P5890288277493149309` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377356 has offset 1).

The definition of A377356 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A099795, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A377356.P5890288277493149309

`A002110(n)*A099795(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A377356

/-- `A002110(n)*A099795(n+1)` -/
def P5890288277493149309.Spec : Prop :=
  ∀ n, P5890288277493149309.a n = A377356 (n + 1)

theorem P5890288277493149309.correct : P5890288277493149309.Spec := by
  intro n
  simp only [A377356, Nat.add_sub_cancel]

end A377356

/-! ## A377356.P18294269166386765372

`record[A108951(n+1)]*A099795(n+1)`
-/

namespace A377356.P18294269166386765372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108951 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A099795 (n + 1)

end

end A377356.P18294269166386765372

namespace A377356

/-- `record[A108951(n+1)]*A099795(n+1)` -/
def P18294269166386765372.Spec : Prop :=
  ∀ n, P18294269166386765372.a n = A377356 (n + 1)

end A377356

/-! ## A377356.P7001487079572619995

`A002110(n)*A002944(ratio[A002110(n)])`
-/

namespace A377356.P7001487079572619995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A002944 (SequenceMachineLib.roundAway ((f1 (n + 1) : ℚ) / (f1 n : ℚ))).toNat

end

end A377356.P7001487079572619995

namespace A377356

/-- `A002110(n)*A002944(ratio[A002110(n)])` -/
def P7001487079572619995.Spec : Prop :=
  ∀ n, P7001487079572619995.a n = A377356 (n + 1)

end A377356

/-! ## A377356.P16488288384487369157

`A002110(n)*A002944(A000040(n+1))`
-/

namespace A377356.P16488288384487369157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A002944 (A000040 (n + 1)).toNat

end

end A377356.P16488288384487369157

namespace A377356

/-- `A002110(n)*A002944(A000040(n+1))` -/
def P16488288384487369157.Spec : Prop :=
  ∀ n, P16488288384487369157.a n = A377356 (n + 1)

end A377356

/-! ## A377356.P6758166948233655824

`A002110(n)*A003418(A006093(n+1))`
-/

namespace A377356.P6758166948233655824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * A003418 (A006093 (n + 1)).toNat

end

end A377356.P6758166948233655824

namespace A377356

/-- `A002110(n)*A003418(A006093(n+1))` -/
def P6758166948233655824.Spec : Prop :=
  ∀ n, P6758166948233655824.a n = A377356 (n + 1)

end A377356

/-!
# A377357: Numbers k with the property that the smallest subpart of the symmetric representation of sigma(k) equals the denominator of the harmonic means of the divisors of k.

The programs for A377357, there is no canonical definition to state claims against.
-/

/-! ## A377357.P3220990316894675863

`eq[A099378(n+1), A296513(n+1)]+1`
-/

namespace A377357.P3220990316894675863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A377357.P3220990316894675863

/-! ## A377357.P8637473615554821322

`lt[A011861(n+1), A320246(n)%A315710(n)]`
-/

namespace A377357.P8637473615554821322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011861 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320246 n) (A315710 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377357.P8637473615554821322

/-!
# A377358: E.g.f. satisfies A(x) = ( 1 - log(1 - x*A(x))/A(x) )^2.

The programs for A377358, there is no canonical definition to state claims against.
-/

/-! ## A377358.P12831087278529887727

`A002110(n)-A002262(A001541(n))`
-/

namespace A377358.P12831087278529887727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - A002262 (A001541 n).toNat

end

end A377358.P12831087278529887727

/-!
# A377359: E.g.f. satisfies A(x) = ( 1 - log(1 - x*A(x))/A(x) )^3.

The programs for A377359, there is no canonical definition to state claims against.
-/

/-! ## A377359.P18079394020542049800

`∑[A237270(ceil(2*4^n/5)²)]`
-/

namespace A377359.P18079394020542049800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237270 (⌈2 * ((4 ^ n : ℚ) / 5)⌉ ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377359.P18079394020542049800

/-!
# A377360: E.g.f. satisfies A(x) = ( 1 - log(1 - x*A(x)) )^2.

The programs for A377360, there is no canonical definition to state claims against.
-/

/-! ## A377360.P5269197329641318833

`A266351(A316694(2*(n+1))-n)`
-/

namespace A377360.P5269197329641318833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266351 (A316694 (2 * (n + 1)) - (n : ℤ)).toNat

end

end A377360.P5269197329641318833

/-!
# A377361: E.g.f. satisfies A(x) = ( 1 - log(1 - x*A(x)) )^3.

The programs for A377361, there is no canonical definition to state claims against.
-/

/-! ## A377361.P1269723556072948143

`A380780(n)-A261090(A000108(n))`
-/

namespace A377361.P1269723556072948143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380780 n - A261090 (A000108 n).toNat

end

end A377361.P1269723556072948143

/-!
# A377364: a(n) = least k >= 1 such that 2n*3^k+1 is prime, or 0 if no prime is reached.

The programs for A377364, there is no canonical definition to state claims against.
-/

/-! ## A377364.P15552037484963022294

`A291437(3*(n+1))+1`
-/

namespace A377364.P15552037484963022294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291437 (3 * (n + 1)) + 1

end

end A377364.P15552037484963022294

/-! ## A377364.P4726630695199001678

`A271420(n+1)-A002655(A060173(n+1))`
-/

namespace A377364.P4726630695199001678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271420 (n + 1) - A002655 (A060173 (n + 1)).toNat

end

end A377364.P4726630695199001678

/-! ## A377364.P7134425980732693676

`A309956(A316074(n+4)^A074761(n+1))`
-/

namespace A377364.P7134425980732693676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309956 (SequenceMachineLib.roundAway ((A316074 (n + 4) : ℚ) ^ (A074761 (n + 1) : ℤ))).toNat

end

end A377364.P7134425980732693676

/-!
# A377365: a(n) = least k such that 2n*5^k+1 is prime, or 0 if no prime is reached.

The programs for A377365, there is no canonical definition to state claims against.
-/

/-! ## A377365.P5391926465646421253

`A304093(A075940(2*n)+A040152(n+1))`
-/

namespace A377365.P5391926465646421253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304093 (A075940 (2 * n) + A040152 (n + 1)).toNat

end

end A377365.P5391926465646421253

/-! ## A377365.P7057281871225510877

`A279387(A181138(n)+A004086(n))`
-/

namespace A377365.P7057281871225510877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279387 (A181138 n + A004086 n).toNat

end

end A377365.P7057281871225510877

/-! ## A377365.P13993656577422314999

`gcd(A001227(A113365(n)), A113365(n))`
-/

namespace A377365.P13993656577422314999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001227 (A113365 n).toNat) (A113365 n)

end

end A377365.P13993656577422314999

/-! ## A377365.P5546105862097417516

`A101211(or(A010014(n), A338850(n)))`
-/

namespace A377365.P5546105862097417516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101211 (Int.lor (A010014 n) (A338850 n)).toNat

end

end A377365.P5546105862097417516

/-! ## A377365.P11114982733973563499

`A268726(A110148(n+1))+A131534(n)`
-/

namespace A377365.P11114982733973563499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 (A110148 (n + 1)).toNat + A131534 n

end

end A377365.P11114982733973563499

/-!
# A377367: Rectangular array by antidiagonals: R(m,n) = least k such that 2n*prime(m)^k + 1 is prime.

The programs for A377367, there is no canonical definition to state claims against.
-/

/-! ## A377367.P8331358206356000753

`A336137(A242330(n+3)+A000005(2*n+3))`
-/

namespace A377367.P8331358206356000753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336137 (A242330 (n + 3) + A000005 (2 * n + 3)).toNat

end

end A377367.P8331358206356000753

/-!
# A377368: a(n) = A255978(n) + 1.

The programs for A377368, the canonical program `A377368.P9845472719769353126` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377368 has offset 0).

The definition of A377368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377368.P9466248876384193166

`ogf((1+x-x^2-2x^4)/(1-x-x^2-x^3+x^4+x^5))`
-/

namespace A377368.P9466248876384193166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 0, -2] [1, -1, -1, -1, 1, 1] n

end

end A377368.P9466248876384193166

namespace A377368

/-- `ogf((1+x-x^2-2x^4)/(1-x-x^2-x^3+x^4+x^5))` -/
def P9466248876384193166.Spec : Prop :=
  ∀ n, P9466248876384193166.a n = A377368 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9466248876384193166.correct : P9466248876384193166.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377368, Nat.add_sub_cancel, A377368.P9466248876384193166.a, A377368.P9845472719769353126.a, A255978, A255978.P10061575874709905162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, -1, 0, -2] [1, -1, -1, -1, 1, 1] [1] [1, -1, -1, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377368

/-! ## A377368.P8143612352381670510

`a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=5, a(4)=6`
-/

namespace A377368.P8143612352381670510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 5, 6] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) - a (n - 5)

end

end A377368.P8143612352381670510

namespace A377368

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` -/
def P8143612352381670510.Spec : Prop :=
  ∀ n, P8143612352381670510.a n = A377368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8143612352381670510.correct : P8143612352381670510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377368] [A377368.P8143612352381670510.a, A377368.P9845472719769353126.a] [A255978, A255978.P10061575874709905162.a]

end A377368

/-! ## A377368.P9845472719769353126

`A255978(n)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377368

/-- `A255978(n)+1` -/
def P9845472719769353126.Spec : Prop :=
  ∀ n, P9845472719769353126.a n = A377368 n

theorem P9845472719769353126.correct : P9845472719769353126.Spec := by
  intro n
  simp only [A377368]

end A377368

/-! ## A377368.P2457041180579738309

`xor(1, a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A377368.P2457041180579738309
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.xor 1 (a (n - 1) + a (n - 2))

end

end A377368.P2457041180579738309

namespace A377368

/-- `xor(1, a(n-1)+a(n-2))` -/
def P2457041180579738309.Spec : Prop :=
  ∀ n, (P2457041180579738309.a n : ℤ) = A377368 n

end A377368

/-! ## A377368.P16155810421293107545

`xor(1, a(n-1)-floor(-a(n-2)))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A377368.P16155810421293107545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.xor 1 (a (n - 1) - (-a (n - 2)))

end

end A377368.P16155810421293107545

namespace A377368

/-- `xor(1, a(n-1)-floor(-a(n-2)))` -/
def P16155810421293107545.Spec : Prop :=
  ∀ n, P16155810421293107545.a n = A377368 n

end A377368

/-! ## A377368.P1447616538240101871

`xor(1, a(n-1)-round(-a(n-2)))` with `a(0)=1, a(1)=2`

`round` is left out, it is the identity on integers.
-/

namespace A377368.P1447616538240101871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.xor 1 (a (n - 1) - (-a (n - 2)))

end

end A377368.P1447616538240101871

namespace A377368

/-- `xor(1, a(n-1)-round(-a(n-2)))` -/
def P1447616538240101871.Spec : Prop :=
  ∀ n, P1447616538240101871.a n = A377368 n

end A377368

/-! ## A377368.P10933128872261242440

`xor(1, a(n-1)-(char[1]-a(n-2)))` with `a(0)=1, a(1)=2`
-/

namespace A377368.P10933128872261242440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.xor 1 (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A377368.P10933128872261242440

namespace A377368

/-- `xor(1, a(n-1)-(char[1]-a(n-2)))` -/
def P10933128872261242440.Spec : Prop :=
  ∀ n, P10933128872261242440.a n = A377368 n

end A377368

/-! ## A377368.P6695261020573089002

`gcd(3, n)-2+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A377368.P6695261020573089002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Nat.gcd 3 n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A377368.P6695261020573089002

namespace A377368

/-- `gcd(3, n)-2+a(n-1)+a(n-2)` -/
def P6695261020573089002.Spec : Prop :=
  ∀ n, P6695261020573089002.a n = A377368 n

end A377368

/-! ## A377368.P2241973362530866654

`A104220(n)+A000045(n)`
-/

namespace A377368.P2241973362530866654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104220 n + A000045 n

end

end A377368.P2241973362530866654

namespace A377368

/-- `A104220(n)+A000045(n)` -/
def P2241973362530866654.Spec : Prop :=
  ∀ n, P2241973362530866654.a n = A377368 n

end A377368

/-! ## A377368.P2243065466131884244

`A104221(n)+A001611(n)`
-/

namespace A377368.P2243065466131884244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104221 n + A001611 n

end

end A377368.P2243065466131884244

namespace A377368

/-- `A104221(n)+A001611(n)` -/
def P2243065466131884244.Spec : Prop :=
  ∀ n, P2243065466131884244.a n = A377368 n

end A377368

/-! ## A377368.P110325567417919017

`A001588(n)-A011655(n)`
-/

namespace A377368.P110325567417919017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n - A011655 n

end

end A377368.P110325567417919017

namespace A377368

/-- `A001588(n)-A011655(n)` -/
def P110325567417919017.Spec : Prop :=
  ∀ n, P110325567417919017.a n = A377368 n

end A377368

/-! ## A377368.P7220102175042767866

`xor(A169609(n), A255978(n))`
-/

namespace A377368.P7220102175042767866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A169609 n) (A255978 n)

end

end A377368.P7220102175042767866

namespace A377368

/-- `xor(A169609(n), A255978(n))` -/
def P7220102175042767866.Spec : Prop :=
  ∀ n, P7220102175042767866.a n = A377368 n

end A377368

/-! ## A377368.P17734271342723283198

`A000045(n)+A104221(n)+1`
-/

namespace A377368.P17734271342723283198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A104221 n + 1)

end

end A377368.P17734271342723283198

namespace A377368

/-- `A000045(n)+A104221(n)+1` -/
def P17734271342723283198.Spec : Prop :=
  ∀ n, P17734271342723283198.a n = A377368 n

end A377368

/-! ## A377368.P15814562057669131842

`A001588(n)+1-A130196(n)`
-/

namespace A377368.P15814562057669131842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + (1 - A130196 n)

end

end A377368.P15814562057669131842

namespace A377368

/-- `A001588(n)+1-A130196(n)` -/
def P15814562057669131842.Spec : Prop :=
  ∀ n, P15814562057669131842.a n = A377368 n

end A377368

/-! ## A377368.P7973228832137069185

`A253198(n)+1-A022003(n)`
-/

namespace A377368.P7973228832137069185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253198 n + (1 - A022003 n)

end

end A377368.P7973228832137069185

namespace A377368

/-- `A253198(n)+1-A022003(n)` -/
def P7973228832137069185.Spec : Prop :=
  ∀ n, P7973228832137069185.a n = A377368 n

end A377368

/-! ## A377368.P3085372874853830459

`A166012(n)+1-A117447(n)`
-/

namespace A377368.P3085372874853830459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166012 n + (1 - A117447 n)

end

end A377368.P3085372874853830459

namespace A377368

/-- `A166012(n)+1-A117447(n)` -/
def P3085372874853830459.Spec : Prop :=
  ∀ n, P3085372874853830459.a n = A377368 n

end A377368

/-! ## A377368.P1518586759913766675

`A055389(n)+1-A267208(n)`
-/

namespace A377368.P1518586759913766675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 n + (1 - A267208 n)

end

end A377368.P1518586759913766675

namespace A377368

/-- `A055389(n)+1-A267208(n)` -/
def P1518586759913766675.Spec : Prop :=
  ∀ n, P1518586759913766675.a n = A377368 n

end A377368

/-! ## A377368.P14152573803494209206

`A253198(n)+A204418(n+2)`
-/

namespace A377368.P14152573803494209206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253198 n + A204418 (n + 2)

end

end A377368.P14152573803494209206

namespace A377368

/-- `A253198(n)+A204418(n+2)` -/
def P14152573803494209206.Spec : Prop :=
  ∀ n, P14152573803494209206.a n = A377368 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14152573803494209206.correct : P14152573803494209206.Spec := by
  sequence_tactic Tactics.window7_closers_references [A377368] [A377368.P14152573803494209206.a, A377368.P9845472719769353126.a] [A204418, A204418.P2456593360317761488.a, A253198, A253198.P400360302965520160.a, A255978, A255978.P10061575874709905162.a]

end A377368

/-! ## A377368.P8622633389742854420

`A001611(n)+2*A004695(n)`
-/

namespace A377368.P8622633389742854420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + 2 * A004695 n

end

end A377368.P8622633389742854420

namespace A377368

/-- `A001611(n)+2*A004695(n)` -/
def P8622633389742854420.Spec : Prop :=
  ∀ n, P8622633389742854420.a n = A377368 n

end A377368

/-! ## A377368.P12061534759072275025

`A079978(n)+2*A000045(n)`
-/

namespace A377368.P12061534759072275025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 n + 2 * A000045 n

end

end A377368.P12061534759072275025

namespace A377368

/-- `A079978(n)+2*A000045(n)` -/
def P12061534759072275025.Spec : Prop :=
  ∀ n, P12061534759072275025.a n = A377368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12061534759072275025.correct : P12061534759072275025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377368] [A377368.P12061534759072275025.a, A377368.P9845472719769353126.a] [A000045, A000045.P11838749114346432762.a, A079978, A079978.P10382542118278163374.a, A255978, A255978.P10061575874709905162.a]

end A377368

/-!
# A377369: a(n) = total number of bits in the binary representation of the prime factorization of n (including exponents > 1).

The programs for A377369, there is no canonical definition to state claims against.
-/

/-! ## A377369.P1750240413753260891

`ceil(log2(A230625(n+1)+A000035(n)))`
-/

namespace A377369.P1750240413753260891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A230625 (n + 1) + A000035 n : ℝ)⌉

end

end A377369.P1750240413753260891

/-! ## A377369.P7228408972585519720

`ceil(log2(A230625(n+1)-A014111(n)+1))`
-/

namespace A377369.P7228408972585519720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A230625 (n + 1) - A014111 n + 1 : ℝ)⌉

end

end A377369.P7228408972585519720

/-! ## A377369.P3863427144955057106

`ceil(log2(A230625(n+1)%A000960(n+1)+1))`
-/

namespace A377369.P3863427144955057106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Int.tmod (A230625 (n + 1)) (A000960 (n + 1)) + 1 : ℝ)⌉

end

end A377369.P3863427144955057106

/-! ## A377369.P3592213257887549128

`ceil(log2(A230625(n+1)+1))%A320693(n)`
-/

namespace A377369.P3592213257887549128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.logb 2 (A230625 (n + 1) + 1 : ℝ)⌉ (A320693 n)

end

end A377369.P3592213257887549128

/-! ## A377369.P16203895064306252116

`A029837(A248394(n)+A230625(n+1))`
-/

namespace A377369.P16203895064306252116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A248394 n + A230625 (n + 1)).toNat

end

end A377369.P16203895064306252116

/-! ## A377369.P1126406154538913103

`A070939(A230625(1+n))-A000007(n)`
-/

namespace A377369.P1126406154538913103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (1 + n)).toNat - A000007 n

end

end A377369.P1126406154538913103

/-! ## A377369.P10948766647853211851

`A070939(A230625(1+n))%A008778(n)`
-/

namespace A377369.P10948766647853211851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 (A230625 (1 + n)).toNat) (A008778 n)

end

end A377369.P10948766647853211851

/-! ## A377369.P16988359425905086698

`A070939(A230625(n+1))-val(A140635(n+1)+1, 2)`
-/

namespace A377369.P16988359425905086698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (n + 1)).toNat - (SequenceMachineLib.valuation (A140635 (n + 1) + 1).toNat 2 : ℤ)

end

end A377369.P16988359425905086698

/-! ## A377369.P1791633355644827189

`val(A001248(n+1)+1, 2)*A070939(A230625(n+1))`
-/

namespace A377369.P1791633355644827189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A001248 (n + 1) + 1).toNat 2 : ℤ) * A070939 (A230625 (n + 1)).toNat

end

end A377369.P1791633355644827189

/-! ## A377369.P16386825298454230975

`A070939(A230625(n+1))-A151878(A000120(n))`
-/

namespace A377369.P16386825298454230975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (n + 1)).toNat - A151878 (A000120 n).toNat

end

end A377369.P16386825298454230975

/-! ## A377369.P3283027694398009029

`A070939(A230625(n+1))-A257403(A298033(n))`
-/

namespace A377369.P3283027694398009029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (n + 1)).toNat - A257403 (A298033 n).toNat

end

end A377369.P3283027694398009029

/-! ## A377369.P1363928474161243000

`A070939(A230625(n+1))*(A029594(n)%A001359(n+1)+1)%2`
-/

namespace A377369.P1363928474161243000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (n + 1)).toNat * Int.tmod (Int.tmod (A029594 n) (A001359 (n + 1)) + 1) 2

end

end A377369.P1363928474161243000

/-! ## A377369.P6293806894277577495

`A070939(A230625(n+1))-A063665(A142006(n+1))`
-/

namespace A377369.P6293806894277577495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A230625 (n + 1)).toNat - A063665 (A142006 (n + 1)).toNat

end

end A377369.P6293806894277577495

/-!
# A377373: Expansion of e.g.f. (1/x) * Series_Reversion( x / (exp(-x) + 2*x) ).

The programs for A377373, there is no canonical definition to state claims against.
-/

/-! ## A377373.P4678480617011901320

`A376106(n+1)/(n+1)`
-/

namespace A377373.P4678480617011901320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376106 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A377373.P4678480617011901320

/-! ## A377373.P13539507952976181351

`A097992(∑[A217388(n+1)])`
-/

namespace A377373.P13539507952976181351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217388 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A377373.P13539507952976181351

/-!
# A377374: Expansion of e.g.f. (1/x) * Series_Reversion( x / (exp(-x) + 3*x) ).

The programs for A377374, there is no canonical definition to state claims against.
-/

/-! ## A377374.P14615597352381537452

`A376107(n+1)/(n+1)`
-/

namespace A377374.P14615597352381537452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376107 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A377374.P14615597352381537452

/-!
# A377375: Antidiagonal sums of A342819.

The programs for A377375, the canonical program `A377375.P13492325866131178712` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377375 has offset 0).

The definition of A377375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377375.P13492325866131178712

`ogf((4x^3+3x^4-x^5-3x^6+x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377375

/-- `ogf((4x^3+3x^4-x^5-3x^6+x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P13492325866131178712.Spec : Prop :=
  ∀ n, P13492325866131178712.a n = A377375 n

theorem P13492325866131178712.correct : P13492325866131178712.Spec := by
  intro n
  simp only [A377375]

end A377375

/-!
# A377376: Expansion of e.g.f. log( 1 - log(1 - x)^3 / 6 ).

The programs for A377376, there is no canonical definition to state claims against.
-/

/-! ## A377376.P14587116973532876276

`A397801(∑[n*a(n-1)])` with `a(0)=2`
-/

namespace A377376.P14587116973532876276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397801 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A377376.P14587116973532876276

/-! ## A377376.P1862084626263320751

`A054899(n!*∑[1/n!])`
-/

namespace A377376.P1862084626263320751
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))).toNat

end

end A377376.P1862084626263320751

/-! ## A377376.P12036100915159095300

`A111338(A303117(n))`
-/

namespace A377376.P12036100915159095300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111338 (A303117 n).toNat

end

end A377376.P12036100915159095300

/-!
# A377377: a(n) is the quotient of the practical number A005153(n) divided by its largest divisor that is primitive practical.

The programs for A377377, there is no canonical definition to state claims against.
-/

/-! ## A377377.P10253218934493845794

`A005153(1+n)/A378202(n+1)`
-/

namespace A377377.P10253218934493845794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005153 (1 + n) : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P10253218934493845794

/-! ## A377377.P5387577945511716103

`(∑[A179651(n+1)]+1-A179651(n+1))/A378202(n+1)`
-/

namespace A377377.P5387577945511716103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + (1 - A179651 (n + 1)) : ℤ) : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P5387577945511716103

/-! ## A377377.P5893845046503651789

`(eq[1, A322860(n+1)]+1)/A378202(n+1)`
-/

namespace A377377.P5893845046503651789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322860 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P5893845046503651789

/-! ## A377377.P14107996274292688350

`record[A327832(n+1)]/A378202(n+1)`
-/

namespace A377377.P14107996274292688350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327832 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P14107996274292688350

/-! ## A377377.P1992939984493471548

`(eq[1, A210445(n+1)]+1)/A378202(n+1)`
-/

namespace A377377.P1992939984493471548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210445 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P1992939984493471548

/-! ## A377377.P10065711011847625354

`record[n%A225561(n+1)+1]/A378202(n+1)`
-/

namespace A377377.P10065711011847625354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A225561 (n + 1)) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P10065711011847625354

/-! ## A377377.P2674121232059253392

`A327832(lt[n, A327832(n+1)]+1)/A378202(n+1)`
-/

namespace A377377.P2674121232059253392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327832 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327832 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P2674121232059253392

/-! ## A377377.P1153905658419014894

`A275121(record[(n+1)*A322860(n+1)])/A378202(n+1)`
-/

namespace A377377.P1153905658419014894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A322860 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275121 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P1153905658419014894

/-! ## A377377.P13978840539638716559

`(lt[A279048(n+1), 1]+1)/A378202(n+1)`
-/

namespace A377377.P13978840539638716559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279048 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℚ) / (A378202 (n + 1) : ℚ)

end

end A377377.P13978840539638716559

/-!
# A377378: a(n) = sum of row n of A376248.

The programs for A377378, there is no canonical definition to state claims against.
-/

/-! ## A377378.P16434928987498152197

`A378182(A129598(1+n))`
-/

namespace A377378.P16434928987498152197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378182 (A129598 (1 + n)).toNat

end

end A377378.P16434928987498152197

/-! ## A377378.P12939316180179154593

`A378182(n+1)+A377072(n+1)`
-/

namespace A377378.P12939316180179154593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378182 (n + 1) + A377072 (n + 1)

end

end A377378.P12939316180179154593

/-! ## A377378.P91989288449248655

`A378182(n+1)+A300383(A291441(n+1))+n`
-/

namespace A377378.P91989288449248655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378182 (n + 1) + (A300383 (A291441 (n + 1)).toNat + (n : ℤ))

end

end A377378.P91989288449248655

/-! ## A377378.P4881375156699316536

`A396292(A000203(n+1))+A300383(A291441(n+1))`
-/

namespace A377378.P4881375156699316536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396292 (A000203 (n + 1)).toNat + A300383 (A291441 (n + 1)).toNat

end

end A377378.P4881375156699316536

/-!
# A377379: a(n) = rad(n)^binomial(bigomega(n) + omega(n), omega(n) + 1), where rad = A007947, bigomega = A001222, and omega = A001221.

The programs for A377379, the canonical program `A377379.P16536510253315204524` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377379 has offset 1).

The definition of A377379 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A007947(n+1)^C(A001222(n+1)+A001221(n+1), A001221(n+1)+1)` (program `A377379.P16536510253315204524`, by `A377379.P16536510253315204524.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377379.P16536510253315204524

`A007947(n+1)^C(A001222(n+1)+A001221(n+1), A001221(n+1)+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377379

/-- `A007947(n+1)^C(A001222(n+1)+A001221(n+1), A001221(n+1)+1)` -/
def P16536510253315204524.Spec : Prop :=
  ∀ n, P16536510253315204524.a n = A377379 (n + 1)

theorem P16536510253315204524.correct : P16536510253315204524.Spec := by
  intro n
  simp only [A377379, Nat.add_sub_cancel]

end A377379

/-! ## A377379.P2300353984848373623

`A377073(1+n)*A378183(n+1)`
-/

namespace A377379.P2300353984848373623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377073 (1 + n) * A378183 (n + 1)

end

end A377379.P2300353984848373623

namespace A377379

/-- `A377073(1+n)*A378183(n+1)` -/
def P2300353984848373623.Spec : Prop :=
  ∀ n, P2300353984848373623.a n = A377379 (n + 1)

end A377379

/-! ## A377379.P12154214342028109548

`A378183(A129598(n+1))`
-/

namespace A377379.P12154214342028109548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378183 (A129598 (n + 1)).toNat

end

end A377379.P12154214342028109548

namespace A377379

/-- `A378183(A129598(n+1))` -/
def P12154214342028109548.Spec : Prop :=
  ∀ n, P12154214342028109548.a n = A377379 (n + 1)

end A377379

/-!
# A377381: a(n) is the number of divisors of n that are interprime numbers (A024675).

The programs for A377381, there is no canonical definition to state claims against.
-/

/-! ## A377381.P1244942448237506517

`A000577(A238279(n))%A001055(n+1)`
-/

namespace A377381.P1244942448237506517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000577 (A238279 n).toNat) (A001055 (n + 1))

end

end A377381.P1244942448237506517

/-! ## A377381.P4212861451201387419

`A226186(A000203(n+2))%A001055(n+1)`
-/

namespace A377381.P4212861451201387419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A226186 (A000203 (n + 2)).toNat) (A001055 (n + 1))

end

end A377381.P4212861451201387419

/-! ## A377381.P5009768533170009472

`A133717(n)%A133692(A055212(n+1))`
-/

namespace A377381.P5009768533170009472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133717 n) (A133692 (A055212 (n + 1)).toNat)

end

end A377381.P5009768533170009472

/-! ## A377381.P4454732703658891583

`A024568(A024567(n+1))%A126131(n+1)`
-/

namespace A377381.P4454732703658891583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024568 (A024567 (n + 1)).toNat) (A126131 (n + 1))

end

end A377381.P4454732703658891583

/-! ## A377381.P141516914775549901

`A048744(n+4)%A104305(A046523(n+1))`
-/

namespace A377381.P141516914775549901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048744 (n + 4)) (A104305 (A046523 (n + 1)).toNat)

end

end A377381.P141516914775549901

/-!
# A377382: a(n) is the smallest number k for which exactly n of its divisors are interprime numbers (A024675).

The programs for A377382, there is no canonical definition to state claims against.
-/

/-! ## A377382.P17531057447456556781

`A064402(n+1)*A371015(A006256(n))`
-/

namespace A377382.P17531057447456556781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064402 (n + 1) * A371015 (A006256 n).toNat

end

end A377382.P17531057447456556781

/-!
# A377385: Factorial-base Niven numbers (A118363) k such that k/f(k) is also a factorial-base Niven number, where f(k) = A034968(k) is the sum of digits in the factorial-base representation of k.

The programs for A377385, there is no canonical definition to state claims against.
-/

/-! ## A377385.P9915628624264070629

`record[A227349(A025584(n+1)+n)]`
-/

namespace A377385.P9915628624264070629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227349 (A025584 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377385.P9915628624264070629

/-! ## A377385.P13311700221042599376

`A355880(A121846(n+1))`
-/

namespace A377385.P13311700221042599376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355880 (A121846 (n + 1)).toNat

end

end A377385.P13311700221042599376

/-! ## A377385.P8997231938499221954

`A000005(record[A367761(n+1)])`
-/

namespace A377385.P8997231938499221954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A377385.P8997231938499221954

/-! ## A377385.P1027607474989190601

`record[A332294(A036693(n+1)/4)]`
-/

namespace A377385.P1027607474989190601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332294 (SequenceMachineLib.roundAway ((A036693 (n + 1) : ℚ) / 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377385.P1027607474989190601

/-!
# A377386: Factorial-base Niven numbers (A118363) k such that m = k/f(k) and m/f(m) are also factorial-base Niven numbers, where f(k) = A034968(k) is the sum of digits in the factorial-base representation of k.

The programs for A377386, there is no canonical definition to state claims against.
-/

/-! ## A377386.P14376561773424659385

`∩[A367224(n+1), A377385(n+1)]`
-/

namespace A377386.P14376561773424659385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367224 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377386.P14376561773424659385

/-! ## A377386.P11314225457613250560

`∩[A179892(n+1), A377385(n+1)]`
-/

namespace A377386.P11314225457613250560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377386.P11314225457613250560

/-! ## A377386.P5594405843507752903

`∩[A371447(n+1), A377385(n+1)]`
-/

namespace A377386.P5594405843507752903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377386.P5594405843507752903

/-! ## A377386.P13826982700798990752

`∩[A377385(n+1), A354912(n)]`
-/

namespace A377386.P13826982700798990752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354912 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377386.P13826982700798990752

/-! ## A377386.P9124986552876624663

`∩[A114149(n+1), A377385(n+1)]`
-/

namespace A377386.P9124986552876624663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114149 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377386.P9124986552876624663

/-!
# A377387: a(n) is the least number k such that A377384(k) = n, or -1 if no such number exists.

The programs for A377387, there is no canonical definition to state claims against.
-/

/-! ## A377387.P7440774320206405958

`A045917(∑[9^n]+1)`
-/

namespace A377387.P7440774320206405958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A377387.P7440774320206405958

/-!
# A377388: Infinite sequence of integers a(1), a(2), ... such that for any n > 0, a(n) is as small as possible (in absolute value) and the means of consecutive terms are all distinct; in case of a tie, preference is given to the positive value.

The programs for A377388, there is no canonical definition to state claims against.
-/

/-! ## A377388.P15478458059865304045

`Δ[A377389(A028310(n))]`
-/

namespace A377388.P15478458059865304045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377389 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377388.P15478458059865304045

/-! ## A377388.P4032666162235768654

`A377389(1+n)-A377389(A028310(n))`
-/

namespace A377388.P4032666162235768654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377389 (1 + n) - A377389 (A028310 n).toNat

end

end A377388.P4032666162235768654

/-! ## A377388.P4273347454096400632

`Δ[A377389(A065033(2*n))]`
-/

namespace A377388.P4273347454096400632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377389 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377388.P4273347454096400632

/-!
# A377389: Partial sums of A377388.

The programs for A377389, there is no canonical definition to state claims against.
-/

/-! ## A377389.P16436139434900949211

`∑[A377388(1+n)]`
-/

namespace A377389.P16436139434900949211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377388 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377389.P16436139434900949211

/-! ## A377389.P15333054021079536466

`char[A328172(n)]-A003192(n+1)`
-/

namespace A377389.P15333054021079536466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328172 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A003192 (n + 1)

end

end A377389.P15333054021079536466

/-! ## A377389.P14285286058419916291

`char[A262472(n+1)]-A003192(n+1)`
-/

namespace A377389.P14285286058419916291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262472 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A003192 (n + 1)

end

end A377389.P14285286058419916291

/-! ## A377389.P13457670177551772767

`char[A320387(2*n+1)]-A003192(n+1)`
-/

namespace A377389.P13457670177551772767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320387 (2 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A003192 (n + 1)

end

end A377389.P13457670177551772767

/-! ## A377389.P8532561153938431403

`A030341(A004080(n))-A003192(n+1)`
-/

namespace A377389.P8532561153938431403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030341 (A004080 n).toNat - A003192 (n + 1)

end

end A377389.P8532561153938431403

/-!
# A377390: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - x*log(1-x))^2 ).

The programs for A377390, there is no canonical definition to state claims against.
-/

/-! ## A377390.P16950998328725462091

`A020639(A003046(n))*A371146(n)`
-/

namespace A377390.P16950998328725462091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003046 n).toNat * A371146 n

end

end A377390.P16950998328725462091

/-! ## A377390.P13575375470597348606

`A357026(n)*A357071(A007088(n))`
-/

namespace A377390.P13575375470597348606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357026 n * A357071 (A007088 n).toNat

end

end A377390.P13575375470597348606

/-!
# A377391: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - x*log(1-x))^3 ).

The programs for A377391, there is no canonical definition to state claims against.
-/

/-! ## A377391.P2385304966397572605

`A290103(A000351(n))*A371232(n)`
-/

namespace A377391.P2385304966397572605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (A000351 n).toNat * A371232 n

end

end A377391.P2385304966397572605

/-! ## A377391.P11708622896991517600

`A006368(A137921(n+1)*A371232(n))`
-/

namespace A377391.P11708622896991517600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 (A137921 (n + 1) * A371232 n).toNat

end

end A377391.P11708622896991517600

/-!
# A377392: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x*(exp(x) - 1))^2 ).

The programs for A377392, there is no canonical definition to state claims against.
-/

/-! ## A377392.P1147634060552611059

`A020639(A003046(n))*A371023(n)`
-/

namespace A377392.P1147634060552611059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003046 n).toNat * A371023 n

end

end A377392.P1147634060552611059

/-! ## A377392.P1772752574794547240

`A038041(A075900(n))*A371023(n)`
-/

namespace A377392.P1772752574794547240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038041 (A075900 n).toNat * A371023 n

end

end A377392.P1772752574794547240

/-!
# A377393: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x*(exp(x) - 1))^3 ).

The programs for A377393, there is no canonical definition to state claims against.
-/

/-! ## A377393.P12293787274923129349

`A060296(A208675(n))*A371273(n)`
-/

namespace A377393.P12293787274923129349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060296 (A208675 n).toNat * A371273 n

end

end A377393.P12293787274923129349

/-! ## A377393.P16929750898871160066

`A006368(A137921(n+1)*A371273(n))`
-/

namespace A377393.P16929750898871160066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 (A137921 (n + 1) * A371273 n).toNat

end

end A377393.P16929750898871160066

/-!
# A377394: Expansion of e.g.f. (1 - log(1-x))^3.

The programs for A377394, there is no canonical definition to state claims against.
-/

/-! ## A377394.P3710237287178318376

`A352493(A045905(n))+A297202(n)`
-/

namespace A377394.P3710237287178318376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352493 (A045905 n).toNat + A297202 n

end

end A377394.P3710237287178318376

/-! ## A377394.P5660880258375586200

`A297202(n)+A025441(A137747(2*n))`
-/

namespace A377394.P5660880258375586200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297202 n + A025441 (A137747 (2 * n)).toNat

end

end A377394.P5660880258375586200

/-! ## A377394.P13242886107778709776

`A335446(A250351(2*n+5))+A297202(n)`
-/

namespace A377394.P13242886107778709776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335446 (A250351 (2 * n + 5)).toNat + A297202 n

end

end A377394.P13242886107778709776

/-!
# A377398: Expansion of e.g.f. (2 - exp(x))^3.

The programs for A377398, the canonical program `A377398.P17489594873205496758` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377398 has offset 0).

The definition of A377398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377398.P4924058433395182049

`ogf((1-9x+32x^2-48x^3)/(1-6x+11x^2-6x^3))`
-/

namespace A377398.P4924058433395182049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, 32, -48] [1, -6, 11, -6] n

end

end A377398.P4924058433395182049

namespace A377398

/-- `ogf((1-9x+32x^2-48x^3)/(1-6x+11x^2-6x^3))` -/
def P4924058433395182049.Spec : Prop :=
  ∀ n, P4924058433395182049.a n = A377398 n

/-- Found by the tactic `generating_function`. -/
theorem P4924058433395182049.correct : P4924058433395182049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377398, Nat.add_sub_cancel, A377398.P4924058433395182049.a, A377398.P17489594873205496758.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A377398

/-! ## A377398.P17489594873205496758

`5*a(n-1)-6*a(n-2)-24` with `a(0)=1, a(1)=-3, a(2)=3`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377398

/-- `5*a(n-1)-6*a(n-2)-24` -/
def P17489594873205496758.Spec : Prop :=
  ∀ n, P17489594873205496758.a n = A377398 n

theorem P17489594873205496758.correct : P17489594873205496758.Spec := by
  intro n
  simp only [A377398]

end A377398

/-! ## A377398.P12907125640313159637

`∑{#}[3, (-1)^#*2^(3-#)*C(3, #)*#^n]`
-/

namespace A377398.P12907125640313159637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k : ℚ) * (2 : ℚ) ^ (3 - (k : ℤ) : ℤ) * (Nat.choose 3 k : ℚ) * (k ^ n : ℚ)

end

end A377398.P12907125640313159637

namespace A377398

/-- `∑{#}[3, (-1)^#*2^(3-#)*C(3, #)*#^n]` -/
def P12907125640313159637.Spec : Prop :=
  ∀ n, P12907125640313159637.a n = (A377398 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12907125640313159637.correct : P12907125640313159637.Spec := by
  sequence_tactic Tactics.keepers_merged [A377398] [A377398.P12907125640313159637.f1, A377398.P12907125640313159637.a, A377398.P17489594873205496758.a] []

end A377398

/-! ## A377398.P12608584368559261288

`A094729(n+1)-4*(3^n-abs(4-3*2^n))`
-/

namespace A377398.P12608584368559261288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094729 (n + 1) - 4 * ((3 ^ n : ℤ) - |4 - (3 * 2 ^ n : ℤ)|)

end

end A377398.P12608584368559261288

namespace A377398

/-- `A094729(n+1)-4*(3^n-abs(4-3*2^n))` -/
def P12608584368559261288.Spec : Prop :=
  ∀ n, P12608584368559261288.a n = A377398 n

end A377398

/-!
# A377399: Expansion of e.g.f. (2 - exp(x))^4.

The programs for A377399, the canonical program `A377399.P14007955703071434024` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377399 has offset 0).

The definition of A377399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377399.P9776348727855384989

`∑{#}[4, (-1)^#*2^(4-#)*C(4, #)*#^n]`
-/

namespace A377399.P9776348727855384989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k : ℚ) * (2 : ℚ) ^ (4 - (k : ℤ) : ℤ) * (Nat.choose 4 k : ℚ) * (k ^ n : ℚ)

end

end A377399.P9776348727855384989

namespace A377399

/-- `∑{#}[4, (-1)^#*2^(4-#)*C(4, #)*#^n]` -/
def P9776348727855384989.Spec : Prop :=
  ∀ n, P9776348727855384989.a n = (A377399 n : ℚ)

end A377399

/-! ## A377399.P4896114718019225115

`ogf((1-14x+83x^2-262x^3+384x^4)/(1-10x+35x^2-50x^3+24x^4))`
-/

namespace A377399.P4896114718019225115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -14, 83, -262, 384] [1, -10, 35, -50, 24] n

end

end A377399.P4896114718019225115

namespace A377399

/-- `ogf((1-14x+83x^2-262x^3+384x^4)/(1-10x+35x^2-50x^3+24x^4))` -/
def P4896114718019225115.Spec : Prop :=
  ∀ n, P4896114718019225115.a n = A377399 n

/-- Found by the tactic `generating_function`. -/
theorem P4896114718019225115.correct : P4896114718019225115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377399, Nat.add_sub_cancel, A377399.P4896114718019225115.a, A377399.P14007955703071434024.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A377399

/-! ## A377399.P14007955703071434024

`9*a(n-1)-26*a(n-2)+24*a(n-3)+192` with `a(0)=1, a(1)=-4, a(2)=8, a(3)=8`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A377399

/-- `9*a(n-1)-26*a(n-2)+24*a(n-3)+192` -/
def P14007955703071434024.Spec : Prop :=
  ∀ n, P14007955703071434024.a n = A377399 n

theorem P14007955703071434024.correct : P14007955703071434024.Spec := by
  intro n
  simp only [A377399]

end A377399

