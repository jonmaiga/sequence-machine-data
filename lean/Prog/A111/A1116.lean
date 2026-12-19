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
import Seq.B000.C017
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
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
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
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A111600: Lah numbers: a(n) = n!*binomial(n-1,9)/10!.

The programs for A111600, the canonical program `A111600.P1075587007999054353` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111600 has offset 10).

The definition of A111600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111600.P1075587007999054353

`(n+10)!*C(n+9, 9)/10!`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111600

/-- `(n+10)!*C(n+9, 9)/10!` -/
def P1075587007999054353.Spec : Prop :=
  ∀ n, P1075587007999054353.a n = (A111600 (n + 10) : ℚ)

end A111600

/-! ## A111600.P3484729927145053050

`∏[n+9]/9*C(n+10, 10)`
-/

namespace A111600.P3484729927145053050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 9 * (Nat.choose (n + 10) 10 : ℚ)

end

end A111600.P3484729927145053050

namespace A111600

/-- `∏[n+9]/9*C(n+10, 10)` -/
def P3484729927145053050.Spec : Prop :=
  ∀ n, P3484729927145053050.a n = (A111600 (n + 10) : ℚ)

end A111600

/-! ## A111600.P14895076015053254443

`(1+n)!*A134291(n)`
-/

namespace A111600.P14895076015053254443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) * A134291 n

end

end A111600.P14895076015053254443

namespace A111600

/-- `(1+n)!*A134291(n)` -/
def P14895076015053254443.Spec : Prop :=
  ∀ n, P14895076015053254443.a n = A111600 (n + 10)

end A111600

/-! ## A111600.P6048873614039249542

`C(n+9, 9)*A051431(n)`
-/

namespace A111600.P6048873614039249542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 9) 9 : ℤ) * A051431 n

end

end A111600.P6048873614039249542

namespace A111600

/-- `C(n+9, 9)*A051431(n)` -/
def P6048873614039249542.Spec : Prop :=
  ∀ n, P6048873614039249542.a n = A111600 (n + 10)

end A111600

/-! ## A111600.P4384326870424544907

`C(n+10, 10)*A049398(n)`
-/

namespace A111600.P4384326870424544907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 10) 10 : ℤ) * A049398 n

end

end A111600.P4384326870424544907

namespace A111600

/-- `C(n+10, 10)*A049398(n)` -/
def P4384326870424544907.Spec : Prop :=
  ∀ n, P4384326870424544907.a n = A111600 (n + 10)

end A111600

/-! ## A111600.P16845093054927966839

`A271703(eq[10, A002262(n)])`
-/

namespace A111600.P16845093054927966839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271703 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A111600.P16845093054927966839

namespace A111600

/-- `A271703(eq[10, A002262(n)])` -/
def P16845093054927966839.Spec : Prop :=
  ∀ n, P16845093054927966839.a n = A111600 (n + 10)

end A111600

/-! ## A111600.P18331121316510027819

`A105278(eq[11, A131818(n+1)])`
-/

namespace A111600.P18331121316510027819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105278 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A111600.P18331121316510027819

namespace A111600

/-- `A105278(eq[11, A131818(n+1)])` -/
def P18331121316510027819.Spec : Prop :=
  ∀ n, P18331121316510027819.a n = A111600 (n + 10)

end A111600

/-! ## A111600.P6302300907518194941

`A000142(n)*A132813(A056000(n+6))`
-/

namespace A111600.P6302300907518194941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A132813 (A056000 (n + 6)).toNat

end

end A111600.P6302300907518194941

namespace A111600

/-- `A000142(n)*A132813(A056000(n+6))` -/
def P6302300907518194941.Spec : Prop :=
  ∀ n, P6302300907518194941.a n = A111600 (n + 10)

end A111600

/-!
# A111601: Exponential (binomial) convolution of A001818 (with interspersed zeros) and A000142 (factorials).

The programs for A111601, the canonical program `A111601.P5183517941115278546` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111601 has offset 1).

The definition of A111601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111601.P5183517941115278546

`(n+1)!*∑{#}[floor(n/2), C(2*#, #)/4^#]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111601

/-- `(n+1)!*∑{#}[floor(n/2), C(2*#, #)/4^#]` -/
def P5183517941115278546.Spec : Prop :=
  ∀ n, P5183517941115278546.a n = (A111601 (n + 1) : ℚ)

end A111601

/-! ## A111601.P17441338565920986778

`(1+n)*∏[or(1, n)]`
-/

namespace A111601.P17441338565920986778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P17441338565920986778

namespace A111601

/-- `(1+n)*∏[or(1, n)]` -/
def P17441338565920986778.Spec : Prop :=
  ∀ n, (P17441338565920986778.a n : ℤ) = A111601 (n + 1)

end A111601

/-! ## A111601.P13275641865857736667

`(n+1)*∏[and(n, -2)+1]`
-/

namespace A111601.P13275641865857736667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P13275641865857736667

namespace A111601

/-- `(n+1)*∏[and(n, -2)+1]` -/
def P13275641865857736667.Spec : Prop :=
  ∀ n, P13275641865857736667.a n = A111601 (n + 1)

end A111601

/-! ## A111601.P17307901769631826064

`∏[(n+1)%2+n]*(n+1)`
-/

namespace A111601.P17307901769631826064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (n + 1)

end

end A111601.P17307901769631826064

namespace A111601

/-- `∏[(n+1)%2+n]*(n+1)` -/
def P17307901769631826064.Spec : Prop :=
  ∀ n, (P17307901769631826064.a n : ℤ) = A111601 (n + 1)

end A111601

/-! ## A111601.P7200484707399864199

`(n+1)*∏[gcd(2, n)+n-1]`
-/

namespace A111601.P7200484707399864199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) + ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P7200484707399864199

namespace A111601

/-- `(n+1)*∏[gcd(2, n)+n-1]` -/
def P7200484707399864199.Spec : Prop :=
  ∀ n, P7200484707399864199.a n = A111601 (n + 1)

end A111601

/-! ## A111601.P4290482198077655792

`(n+1)*∏[n-and(1, n)+1]`
-/

namespace A111601.P4290482198077655792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land 1 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P4290482198077655792

namespace A111601

/-- `(n+1)*∏[n-and(1, n)+1]` -/
def P4290482198077655792.Spec : Prop :=
  ∀ n, P4290482198077655792.a n = A111601 (n + 1)

end A111601

/-! ## A111601.P9436653434142360978

`(n+1)*∏[a(n-2)+2]` with `a(0)=1, a(1)=1`
-/

namespace A111601.P9436653434142360978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P9436653434142360978

namespace A111601

/-- `(n+1)*∏[a(n-2)+2]` -/
def P9436653434142360978.Spec : Prop :=
  ∀ n, (P9436653434142360978.a n : ℤ) = A111601 (n + 1)

end A111601

/-! ## A111601.P905288576959847851

`(n+1)*∏[A109613(n)]`
-/

namespace A111601.P905288576959847851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P905288576959847851

namespace A111601

/-- `(n+1)*∏[A109613(n)]` -/
def P905288576959847851.Spec : Prop :=
  ∀ n, P905288576959847851.a n = A111601 (n + 1)

end A111601

/-! ## A111601.P7275656067862002866

`(n+1)*A000246(n+1)`
-/

namespace A111601.P7275656067862002866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000246 (n + 1)

end

end A111601.P7275656067862002866

namespace A111601

/-- `(n+1)*A000246(n+1)` -/
def P7275656067862002866.Spec : Prop :=
  ∀ n, P7275656067862002866.a n = A111601 (n + 1)

end A111601

/-! ## A111601.P2690495723714850570

`(n+1)*A060523(∑[n+1])`
-/

namespace A111601.P2690495723714850570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A060523 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111601.P2690495723714850570

namespace A111601

/-- `(n+1)*A060523(∑[n+1])` -/
def P2690495723714850570.Spec : Prop :=
  ∀ n, P2690495723714850570.a n = A111601 (n + 1)

end A111601

/-!
# A111602: Third column (m=2) of unsigned triangle A111595.

The programs for A111602, there is no canonical definition to state claims against.
-/

/-! ## A111602.P5021972950855459473

`abs(A111595(A133263(2+n)))`
-/

namespace A111602.P5021972950855459473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A111595 (A133263 (2 + n)).toNat|

end

end A111602.P5021972950855459473

/-! ## A111602.P13253367416971619860

`abs(A111595(A167614(n+1)-1))`
-/

namespace A111602.P13253367416971619860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A111595 (A167614 (n + 1) - 1).toNat|

end

end A111602.P13253367416971619860

/-! ## A111602.P2313692764588837283

`record[gcd(A048993(n), A111595(n+2))]`
-/

namespace A111602.P2313692764588837283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048993 n) (A111595 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111602.P2313692764588837283

/-! ## A111602.P11018579313552965263

`record[gcd(A111595(n+3), A132393(n+1))]`
-/

namespace A111602.P11018579313552965263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A111595 (n + 3)) (A132393 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111602.P11018579313552965263

/-! ## A111602.P14204300480875684662

`lcm(A000027(n+1), A111595(A133263(n+2)))`
-/

namespace A111602.P14204300480875684662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (n + 1)) (A111595 (A133263 (n + 2)).toNat)

end

end A111602.P14204300480875684662

/-!
# A111603: Consider the array T(n, m) where the n-th row is the sequence of integer coefficients of A(x), where 1<=a(n)<=n, such that A(x)^(1/n) consists entirely of integer coefficients and where m is the (m+1)-th coefficient. This is the antidiagonal read from upper right to lower left.

The programs for A111603, there is no canonical definition to state claims against.
-/

/-! ## A111603.P8854955476183391453

`A109626(∑[char[∑[n]]]²-n)`
-/

namespace A111603.P8854955476183391453
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A111603.P8854955476183391453

/-! ## A111603.P8488478468512246895

`A111604(A056023(1+n))`
-/

namespace A111603.P8488478468512246895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111604 (A056023 (1 + n)).toNat

end

end A111603.P8488478468512246895

/-! ## A111603.P219001534938890211

`gcd(A223450(n+1), A236961(n))`
-/

namespace A111603.P219001534938890211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A223450 (n + 1)) (A236961 n)

end

end A111603.P219001534938890211

/-! ## A111603.P13626312942505492249

`A346307(A232968(n))`
-/

namespace A111603.P13626312942505492249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346307 (A232968 n).toNat

end

end A111603.P13626312942505492249

/-! ## A111603.P5837823391665402371

`A329173(A401262(n+2))`
-/

namespace A111603.P5837823391665402371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329173 (A401262 (n + 2)).toNat

end

end A111603.P5837823391665402371

/-!
# A111604: Consider the array T(n, m) where the n-th row is the sequence of integer coefficients of A(x), where 1<=a(n)<=n, such that A(x)^(1/n) consists entirely of integer coefficients and where m is the (m+1)-th coefficient. This is the antidiagonal read zig-zag.

The programs for A111604, there is no canonical definition to state claims against.
-/

/-! ## A111604.P5545589826866558834

`A109626(A056011(n+1))`
-/

namespace A111604.P5545589826866558834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (A056011 (n + 1)).toNat

end

end A111604.P5545589826866558834

/-! ## A111604.P9454265202374276058

`A111603(A056023(1+n))`
-/

namespace A111604.P9454265202374276058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111603 (A056023 (1 + n)).toNat

end

end A111604.P9454265202374276058

/-! ## A111604.P1035347000127154932

`A180075(A208527(n+2))`
-/

namespace A111604.P1035347000127154932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180075 (A208527 (n + 2)).toNat

end

end A111604.P1035347000127154932

/-! ## A111604.P11708443540106062429

`gcd(A133819(n+1), A344090(A250120(n)))`
-/

namespace A111604.P11708443540106062429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A133819 (n + 1)) (A344090 (A250120 n).toNat)

end

end A111604.P11708443540106062429

/-! ## A111604.P9412740127218944532

`A030393(A056295(n+2))`
-/

namespace A111604.P9412740127218944532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030393 (A056295 (n + 2)).toNat

end

end A111604.P9412740127218944532

/-!
# A111606: Determinant of the upper left n X n elements excluding its first row and column of the Array T(n,m) in A109626.

The programs for A111606, there is no canonical definition to state claims against.
-/

/-! ## A111606.P7526655106619552548

`A046073(A005418(2*n+5))*A373223(n+4)`
-/

namespace A111606.P7526655106619552548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046073 (A005418 (2 * n + 5)).toNat * A373223 (n + 4)

end

end A111606.P7526655106619552548

/-!
# A111607: Fourth column of A109626.

The programs for A111607, the canonical program `A111607.P12131155386372481958` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111607 has offset 1).

The definition of A111607 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111607.P12131155386372481958

`(C(∑[n], 2)+n)%(n+1)+1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111607

/-- `(C(∑[n], 2)+n)%(n+1)+1` -/
def P12131155386372481958.Spec : Prop :=
  ∀ n, (P12131155386372481958.a n : ℤ) = A111607 (n + 1)

theorem P12131155386372481958.correct : P12131155386372481958.Spec := by
  intro n
  simp only [A111607, Nat.add_sub_cancel]

end A111607

/-! ## A111607.P13349084480300691373

`1-C(n+1, 4)%(n+1)+n`
-/

namespace A111607.P13349084480300691373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((Nat.choose (n + 1) 4 % (n + 1) : ℕ) : ℤ) + (n : ℤ)

end

end A111607.P13349084480300691373

namespace A111607

/-- `1-C(n+1, 4)%(n+1)+n` -/
def P13349084480300691373.Spec : Prop :=
  ∀ n, P13349084480300691373.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P6207540562673577597

`n+1-∑[∑[∑[n]+n]]%(n+1)`
-/

namespace A111607.P6207540562673577597
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) : ℕ) : ℤ)

end

end A111607.P6207540562673577597

namespace A111607

/-- `n+1-∑[∑[∑[n]+n]]%(n+1)` -/
def P6207540562673577597.Spec : Prop :=
  ∀ n, P6207540562673577597.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P17050257236127736639

`1-A175677(n+1)+n`
-/

namespace A111607.P17050257236127736639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A175677 (n + 1) + (n : ℤ)

end

end A111607.P17050257236127736639

namespace A111607

/-- `1-A175677(n+1)+n` -/
def P17050257236127736639.Spec : Prop :=
  ∀ n, P17050257236127736639.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P6321877206747209947

`A176145(n+3)%(n+1)+1`
-/

namespace A111607.P6321877206747209947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A176145 (n + 3)) (n + 1 : ℤ) + 1

end

end A111607.P6321877206747209947

namespace A111607

/-- `A176145(n+3)%(n+1)+1` -/
def P6321877206747209947.Spec : Prop :=
  ∀ n, P6321877206747209947.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P15479049873515691419

`n-A023443(A175677(n+1))`
-/

namespace A111607.P15479049873515691419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A023443 (A175677 (n + 1)).toNat

end

end A111607.P15479049873515691419

namespace A111607

/-- `n-A023443(A175677(n+1))` -/
def P15479049873515691419.Spec : Prop :=
  ∀ n, P15479049873515691419.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P3278145826276323327

`A086602(3*n+2)%(n+1)+1`
-/

namespace A111607.P3278145826276323327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086602 (3 * n + 2)) (n + 1 : ℤ) + 1

end

end A111607.P3278145826276323327

namespace A111607

/-- `A086602(3*n+2)%(n+1)+1` -/
def P3278145826276323327.Spec : Prop :=
  ∀ n, P3278145826276323327.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P11537173367849637453

`1-A231642(A145018(n+1))+n`
-/

namespace A111607.P11537173367849637453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A231642 (A145018 (n + 1)).toNat + (n : ℤ)

end

end A111607.P11537173367849637453

namespace A111607

/-- `1-A231642(A145018(n+1))+n` -/
def P11537173367849637453.Spec : Prop :=
  ∀ n, P11537173367849637453.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P8477168890517452003

`1-A231642(A060577(n))+n`
-/

namespace A111607.P8477168890517452003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A231642 (A060577 n).toNat + (n : ℤ)

end

end A111607.P8477168890517452003

namespace A111607

/-- `1-A231642(A060577(n))+n` -/
def P8477168890517452003.Spec : Prop :=
  ∀ n, P8477168890517452003.a n = A111607 (n + 1)

end A111607

/-! ## A111607.P4652963139979469826

`A000096(A000096(n))%(n+1)+1`
-/

namespace A111607.P4652963139979469826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000096 (A000096 n).toNat) (n + 1 : ℤ) + 1

end

end A111607.P4652963139979469826

namespace A111607

/-- `A000096(A000096(n))%(n+1)+1` -/
def P4652963139979469826.Spec : Prop :=
  ∀ n, P4652963139979469826.a n = A111607 (n + 1)

end A111607

/-!
# A111608: Sixth column of A109626.

The programs for A111608, there is no canonical definition to state claims against.
-/

/-! ## A111608.P14109985777811103552

`A109626(A167487(5+n))`
-/

namespace A111608.P14109985777811103552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (A167487 (5 + n)).toNat

end

end A111608.P14109985777811103552

/-!
# A111609: Eighth column of A109626.

The programs for A111609, there is no canonical definition to state claims against.
-/

/-! ## A111609.P7137886199319177029

`A109626(A000217(n+9)-n)`
-/

namespace A111609.P7137886199319177029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (A000217 (n + 9) - (n : ℤ)).toNat

end

end A111609.P7137886199319177029

/-!
# A111610: Ninth column of A109626.

The programs for A111610, there is no canonical definition to state claims against.
-/

/-! ## A111610.P535796975456196493

`A109626(A000217(n+9)+10)`
-/

namespace A111610.P535796975456196493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (A000217 (n + 9) + 10).toNat

end

end A111610.P535796975456196493

/-! ## A111610.P3274052272286987137

`and(n+1, A097023(A237984(2*n+5)))`
-/

namespace A111610.P3274052272286987137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A097023 (A237984 (2 * n + 5)).toNat)

end

end A111610.P3274052272286987137

/-!
# A111614: First upper diagonal of array in A109626.

The programs for A111614, there is no canonical definition to state claims against.
-/

/-! ## A111614.P11924600971368538825

`A109626(1+2*(n+1)²)`
-/

namespace A111614.P11924600971368538825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (1 + 2 * (n + 1) ^ 2)

end

end A111614.P11924600971368538825

/-! ## A111614.P15008461558847409139

`A159918(A233759(n+1)^A129308(3*n+1))`
-/

namespace A111614.P15008461558847409139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159918 (SequenceMachineLib.roundAway ((A233759 (n + 1) : ℚ) ^ (A129308 (3 * n + 1) : ℤ))).toNat

end

end A111614.P15008461558847409139

/-! ## A111614.P18275349810957504055

`A348611(A025610(n+1)+n+1)`
-/

namespace A111614.P18275349810957504055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348611 (A025610 (n + 1) + (n + 1 : ℤ)).toNat

end

end A111614.P18275349810957504055

/-!
# A111615: Third upper diagonal of the array in A109626.

The programs for A111615, there is no canonical definition to state claims against.
-/

/-! ## A111615.P6002998992298589696

`(1+n)/A111616(n+1)`
-/

namespace A111615.P6002998992298589696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A111616 (n + 1) : ℚ)

end

end A111615.P6002998992298589696

/-! ## A111615.P2914099233227834337

`(n+1)/(char[A111617(n+1)-1]+1)`
-/

namespace A111615.P2914099233227834337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111617 (n + 1) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℚ)

end

end A111615.P2914099233227834337

/-! ## A111615.P9091845096042438703

`A010766(A111616(1+n)+∑[n])`
-/

namespace A111615.P9091845096042438703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (A111616 (1 + n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A111615.P9091845096042438703

/-! ## A111615.P13677415265463947318

`A051537(A111616(n+1)+∑[n])`
-/

namespace A111615.P13677415265463947318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051537 (A111616 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A111615.P13677415265463947318

/-! ## A111615.P9000317661855398134

`A234575(A111616(n+1)+∑[n])`
-/

namespace A111615.P9000317661855398134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A111616 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A111615.P9000317661855398134

/-! ## A111615.P16653249497606969679

`A025480(A111616(n+1)+Δ[n²])`
-/

namespace A111615.P16653249497606969679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A111616 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A111615.P16653249497606969679

/-! ## A111615.P16322862145221414420

`(n+1)*A111616(n+1)^A033999(n)`
-/

namespace A111615.P16322862145221414420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (A111616 (n + 1) : ℚ) ^ (A033999 n : ℤ)

end

end A111615.P16322862145221414420

/-! ## A111615.P16480210276051941370

`A106466(A111616(n+1)+A004273(n))`
-/

namespace A111615.P16480210276051941370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (A111616 (n + 1) + A004273 n).toNat

end

end A111615.P16480210276051941370

/-!
# A111616: n divided by the third upper diagonal of the array in A111615.

The programs for A111616, there is no canonical definition to state claims against.
-/

/-! ## A111616.P15842734976254289604

`char[A111617(1+n)-1]+1`
-/

namespace A111616.P15842734976254289604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111617 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A111616.P15842734976254289604

/-! ## A111616.P8922928354570777282

`(1+n)/A111615(n+1)`
-/

namespace A111616.P8922928354570777282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A111615 (n + 1) : ℚ)

end

end A111616.P8922928354570777282

/-! ## A111616.P1391309240694087481

`A054977(C(A111615(n+1), n))`
-/

namespace A111616.P1391309240694087481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (Nat.choose (A111615 (n + 1)).toNat n)

end

end A111616.P1391309240694087481

/-! ## A111616.P1053312160693099389

`A043529(xor(n, A111615(n+1)))`
-/

namespace A111616.P1053312160693099389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043529 (Int.xor (n : ℤ) (A111615 (n + 1))).toNat

end

end A111616.P1053312160693099389

/-! ## A111616.P3417562429867067967

`A036453(abs(A111615(n+1)-n))`
-/

namespace A111616.P3417562429867067967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 |A111615 (n + 1) - (n : ℤ)|.toNat

end

end A111616.P3417562429867067967

/-! ## A111616.P4874891530338184166

`floor(root(A057048(n), A111615(n+1)))`
-/

namespace A111616.P4874891530338184166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057048 n : ℝ) ^ (1 / (A111615 (n + 1) : ℝ))⌋

end

end A111616.P4874891530338184166

/-! ## A111616.P8412624473528142276

`round(root(A000041(n), A111615(n+1)))`
-/

namespace A111616.P8412624473528142276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000041 n : ℝ) ^ (1 / (A111615 (n + 1) : ℝ)))

end

end A111616.P8412624473528142276

/-! ## A111616.P15606246020364628871

`gcd(2, A000010((A111615(n+1)-n)²))`
-/

namespace A111616.P15606246020364628871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A000010 ((A111615 (n + 1) - (n : ℤ)) ^ 2).toNat)

end

end A111616.P15606246020364628871

/-!
# A111617: Where A111616(n)=2.

The programs for A111617, there is no canonical definition to state claims against.
-/

/-! ## A111617.P16592283031280297209

`lt[1, A111616(n+1)]+1`
-/

namespace A111617.P16592283031280297209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111617.P16592283031280297209

/-! ## A111617.P13209676246849266222

`eq[2, A111616(C(2, n)+n)]`
-/

namespace A111617.P13209676246849266222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (Nat.choose 2 n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111617.P13209676246849266222

/-! ## A111617.P17694305385229438721

`lt[1, A111616(n^floor(atan(n)))]`
-/

namespace A111617.P17694305385229438721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111617.P17694305385229438721

/-! ## A111617.P16163478095423935741

`lt[1, A111616(A028310(n))]`
-/

namespace A111617.P16163478095423935741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111617.P16163478095423935741

/-! ## A111617.P11779752801448898416

`A014681(lt[1, A111616(n+1)])`
-/

namespace A111617.P11779752801448898416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A111617.P11779752801448898416

/-!
# A111618: First lower diagonal of A109626.

The programs for A111618, there is no canonical definition to state claims against.
-/

/-! ## A111618.P18125077825970662958

`(2+n)/A111621(2+n)`
-/

namespace A111618.P18125077825970662958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + n : ℚ) / (A111621 (2 + n) : ℚ)

end

end A111618.P18125077825970662958

/-! ## A111618.P956136172088543359

`(n+2)/(char[A004442(A111622(n+1))]+1)`
-/

namespace A111618.P956136172088543359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A111622 (n + 1)).toNat

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℚ)

end

end A111618.P956136172088543359

/-! ## A111618.P10754155428988243290

`A106466(A111621(2+n)+A005408(n))`
-/

namespace A111618.P10754155428988243290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (A111621 (2 + n) + A005408 n).toNat

end

end A111618.P10754155428988243290

/-! ## A111618.P7818937351783373246

`A003602(A317108(n+2)-A111621(n+2))`
-/

namespace A111618.P7818937351783373246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A317108 (n + 2) - A111621 (n + 2)).toNat

end

end A111618.P7818937351783373246

/-! ## A111618.P15034104552416550986

`A117910(n+2+A111621(n+2)+A005408(n))`
-/

namespace A111618.P15034104552416550986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117910 ((n + 2 : ℤ) + (A111621 (n + 2) + A005408 n)).toNat

end

end A111618.P15034104552416550986

/-! ## A111618.P17375124931579594171

`A026741((n+2)*A111620(A026741(n+2)))`
-/

namespace A111618.P17375124931579594171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 ((n + 2 : ℤ) * A111620 (A026741 (n + 2)).toNat).toNat

end

end A111618.P17375124931579594171

/-! ## A111618.P9436373101191441429

`A141524(∑[A112283(n+1)+2])`
-/

namespace A111618.P9436373101191441429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112283 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141524 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111618.P9436373101191441429

/-!
# A111619: Even-indexed bisection of the first lower diagonal (A111618).

The programs for A111619, there is no canonical definition to state claims against.
-/

/-! ## A111619.P4308974342280626559

`A111618(2*(n+1))`
-/

namespace A111619.P4308974342280626559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111618 (2 * (n + 1))

end

end A111619.P4308974342280626559

/-! ## A111619.P473268092179789744

`(n+1)*A111620(n+1)`
-/

namespace A111619.P473268092179789744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A111620 (n + 1)

end

end A111619.P473268092179789744

/-! ## A111619.P2871645369912147015

`A075362(A111620(n+1)+∑[n])`
-/

namespace A111619.P2871645369912147015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (A111620 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A111619.P2871645369912147015

/-! ## A111619.P4378837243430452614

`A029578(A111620(n+1)+Δ[n²])`
-/

namespace A111619.P4378837243430452614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A111620 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A111619.P4378837243430452614

/-! ## A111619.P6886153269260000439

`(n+1)*(2-char[A004526(A111622(n+1))])`
-/

namespace A111619.P6886153269260000439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A111622 (n + 1)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ))

end

end A111619.P6886153269260000439

/-! ## A111619.P12334873219461858906

`A003602(A111620(n+1)+A016813(n))`
-/

namespace A111619.P12334873219461858906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A111620 (n + 1) + A016813 n).toNat

end

end A111619.P12334873219461858906

/-! ## A111619.P9559493281607070153

`A008619(lcm(A005408(n), A111620(n+1)))`
-/

namespace A111619.P9559493281607070153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.lcm (A005408 n) (A111620 (n + 1)))

end

end A111619.P9559493281607070153

/-! ## A111619.P13430350576561990763

`(n+1)*(3-A111621(2*(n+1)))`
-/

namespace A111619.P13430350576561990763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (3 - A111621 (2 * (n + 1)))

end

end A111619.P13430350576561990763

/-!
# A111620: a(n) = A111619(n)/n.

The programs for A111620, there is no canonical definition to state claims against.
-/

/-! ## A111620.P10659732177801253089

`A111619(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A111620.P10659732177801253089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111619 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A111620.P10659732177801253089

/-! ## A111620.P14894566755598021731

`A111618(2*(n+1))/(n+1)`
-/

namespace A111620.P14894566755598021731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111618 (2 * (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A111620.P14894566755598021731

/-! ## A111620.P3367748036634062340

`2-char[A004526(A111622(n+1))]`
-/

namespace A111620.P3367748036634062340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A111622 (n + 1)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A111620.P3367748036634062340

/-! ## A111620.P11039586020360379101

`A130130(A111619(n+1)-n)`
-/

namespace A111620.P11039586020360379101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130130 (A111619 (n + 1) - (n : ℤ)).toNat

end

end A111620.P11039586020360379101

/-! ## A111620.P2849882466644824098

`A000010(A111619(n+1)²%(n+2))`
-/

namespace A111620.P2849882466644824098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Int.tmod (A111619 (n + 1) ^ 2) (n + 2 : ℤ)).toNat

end

end A111620.P2849882466644824098

/-! ## A111620.P12545082004658088084

`A002730(C(n+1, A111619(n+1))+1)`
-/

namespace A111620.P12545082004658088084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002730 (Nat.choose (n + 1) (A111619 (n + 1)).toNat + 1)

end

end A111620.P12545082004658088084

/-! ## A111620.P828992493556321031

`A000032((A111619(n+1)-n)%(n+2))`
-/

namespace A111620.P828992493556321031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Int.tmod (A111619 (n + 1) - (n : ℤ)) (n + 2 : ℤ)).toNat

end

end A111620.P828992493556321031

/-! ## A111620.P4956875643289418769

`A000108((n+4)%(A111619(n+1)-n))`
-/

namespace A111620.P4956875643289418769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (Int.tmod (n + 4 : ℤ) (A111619 (n + 1) - (n : ℤ))).toNat

end

end A111620.P4956875643289418769

/-! ## A111620.P12816650878284774609

`ceil(root(A111619(n+1)-n, A000069(n+1)))`
-/

namespace A111620.P12816650878284774609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A111619 (n + 1) - (n : ℤ) : ℝ) ^ (1 / (A000069 (n + 1) : ℝ))⌉

end

end A111620.P12816650878284774609

/-!
# A111621: n divided by the first lower diagonal of the array in A111618.

The programs for A111621, there is no canonical definition to state claims against.
-/

/-! ## A111621.P16563878345029301175

`char[A111622(1+n)-1]+1`
-/

namespace A111621.P16563878345029301175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111622 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A111621.P16563878345029301175

/-! ## A111621.P14351501367233433880

`gcd(n, 3-A111620(A008619(n)))`
-/

namespace A111621.P14351501367233433880
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (3 - A111620 (A008619 n).toNat)

end

end A111621.P14351501367233433880

/-! ## A111621.P8414941227543209700

`char[A004442(A111622(1+n))]+1`
-/

namespace A111621.P8414941227543209700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A111622 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A111621.P8414941227543209700

/-! ## A111621.P10444676116975911564

`A000034(∑[A111620(A008619(n))])`
-/

namespace A111621.P10444676116975911564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111621.P10444676116975911564

/-! ## A111621.P2754353718100277517

`(3-A111620(A008619(n))-A000035(n))!`
-/

namespace A111621.P2754353718100277517
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (3 - A111620 (A008619 n).toNat - A000035 n).toNat

end

end A111621.P2754353718100277517

/-! ## A111621.P13455590966031380971

`(3-A111620(A008619(n)))^Δ[A110654(n)]`
-/

namespace A111621.P13455590966031380971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - A111620 (A008619 n).toNat : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A111621.P13455590966031380971

/-! ## A111621.P5812987595761876019

`A001355(a(n-1))-A111620(A008619(n))` with `a(0)=2`
-/

namespace A111621.P5812987595761876019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001355 (a (n - 1)).toNat - A111620 (A008619 n).toNat

end

end A111621.P5812987595761876019

/-! ## A111621.P2393420737865513519

`A171018(a(n-1))-A111620(A008619(n))` with `a(0)=2`
-/

namespace A111621.P2393420737865513519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A171018 (a (n - 1)).toNat - A111620 (A008619 n).toNat

end

end A111621.P2393420737865513519

/-! ## A111621.P6673982029264095308

`A061579(a(n-1))/A111620(A008619(n))` with `a(0)=2`
-/

namespace A111621.P6673982029264095308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (A061579 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℚ) / (A111620 (A008619 n).toNat : ℚ)

end

end A111621.P6673982029264095308

/-! ## A111621.P8896931967980902393

`gcd(n+2, A111620(A008619(n))+A005408(n))`
-/

namespace A111621.P8896931967980902393
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A111620 (A008619 n).toNat + A005408 n)

end

end A111621.P8896931967980902393

/-! ## A111621.P2819407008037449481

`A014963(a(n-1)+2)-A111620(A008619(n))` with `a(0)=2`
-/

namespace A111621.P2819407008037449481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A014963 (a (n - 1) + 2).toNat - A111620 (A008619 n).toNat

end

end A111621.P2819407008037449481

/-!
# A111622: Where A111621(n)=2.

The programs for A111622, there is no canonical definition to state claims against.
-/

/-! ## A111622.P5153598208833071492

`2*eq[1, A111620(n+1)]+1`
-/

namespace A111622.P5153598208833071492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A111622.P5153598208833071492

/-! ## A111622.P9554922547781128557

`eq[gcd(2, n)², A111620(floor(n/2)+1)]`
-/

namespace A111622.P9554922547781128557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (⌊(n : ℚ) / 2⌋ + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111622.P9554922547781128557

/-! ## A111622.P10197414531666938541

`A005408(eq[1, A111620(n+1)])`
-/

namespace A111622.P10197414531666938541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A111622.P10197414531666938541

/-! ## A111622.P15287532800507327668

`eq[n%2, A111620(A008619(n))]`
-/

namespace A111622.P15287532800507327668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (A008619 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111622.P15287532800507327668

/-!
# A111624: Second lower diagonal of A109626.

The programs for A111624, there is no canonical definition to state claims against.
-/

/-! ## A111624.P8421632993269193431

`A109626(∑[4*(n+1)])`
-/

namespace A111624.P8421632993269193431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109626 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111624.P8421632993269193431

/-! ## A111624.P10170891754848194678

`A236378(n)+A145064(A187829(n+1))`
-/

namespace A111624.P10170891754848194678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236378 n + A145064 (A187829 (n + 1)).toNat

end

end A111624.P10170891754848194678

/-! ## A111624.P12022259902737793065

`A145064(A187829(n+1))*A337473(A008574(n))`
-/

namespace A111624.P12022259902737793065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145064 (A187829 (n + 1)).toNat * A337473 (A008574 n).toNat

end

end A111624.P12022259902737793065

/-! ## A111624.P8683062403122908996

`A145064(A187829(n+1))*A337473(A145064(n)²)`
-/

namespace A111624.P8683062403122908996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145064 (A187829 (n + 1)).toNat * A337473 (A145064 n ^ 2).toNat

end

end A111624.P8683062403122908996

/-! ## A111624.P4812175519934517821

`A145064(n+1)*A348041(A263383(n+1))`
-/

namespace A111624.P4812175519934517821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145064 (n + 1) * A348041 (A263383 (n + 1)).toNat

end

end A111624.P4812175519934517821

/-!
# A111625: n divided by the second lower diagonal of A109626 & 3/2 -> 2.

The programs for A111625, there is no canonical definition to state claims against.
-/

/-! ## A111625.P10340267528476572885

`ceil((n+3)/A111624(n+3))`
-/

namespace A111625.P10340267528476572885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 3 : ℚ) / (A111624 (n + 3) : ℚ)⌉

end

end A111625.P10340267528476572885

/-! ## A111625.P12950920127509202511

`floor((n+2)/A111624(2*n-n+3))+1`
-/

namespace A111625.P12950920127509202511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / (A111624 ((2 * n : ℤ) - (n : ℤ) + 3).toNat : ℚ)⌋ + 1

end

end A111625.P12950920127509202511

/-! ## A111625.P7972387200528527471

`A242560(2*(n+3)/A111624(n+3))`
-/

namespace A111625.P7972387200528527471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242560 (SequenceMachineLib.roundAway ((2 * (n + 3) : ℚ) / (A111624 (n + 3) : ℚ))).toNat

end

end A111625.P7972387200528527471

/-! ## A111625.P15396687535703508438

`A063949(floor((n+2)/A111624(n+3))+2)`
-/

namespace A111625.P15396687535703508438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063949 (⌊(n + 2 : ℚ) / (A111624 (n + 3) : ℚ)⌋ + 2).toNat

end

end A111625.P15396687535703508438

/-! ## A111625.P5037492017108962519

`round((A166719(n+1)+2)/A111624(n+3))`
-/

namespace A111625.P5037492017108962519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A166719 (n + 1) + 2 : ℚ) / (A111624 (n + 3) : ℚ))

end

end A111625.P5037492017108962519

/-!
# A111626: T(2n, n)/n of A109626.

The programs for A111626, there is no canonical definition to state claims against.
-/

/-! ## A111626.P4828613723481887785

`A130658(A000034(n)*A006562(n+1))`
-/

namespace A111626.P4828613723481887785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130658 (A000034 n * A006562 (n + 1)).toNat

end

end A111626.P4828613723481887785

/-! ## A111626.P1736429996520017010

`A040000(and(A020639(n+2)²-2, A094866(n+3)))`
-/

namespace A111626.P1736429996520017010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (Int.land (A020639 (n + 2) ^ 2 - 2) (A094866 (n + 3))).toNat

end

end A111626.P1736429996520017010

/-! ## A111626.P9711161488094755058

`A010059(A287632(n))+1`
-/

namespace A111626.P9711161488094755058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A287632 n).toNat + 1

end

end A111626.P9711161488094755058

/-! ## A111626.P1874497001779362608

`A053230(A289094(n+1))`
-/

namespace A111626.P1874497001779362608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053230 (A289094 (n + 1)).toNat

end

end A111626.P1874497001779362608

/-! ## A111626.P8450945576163711133

`A377902(A315557(n))`
-/

namespace A111626.P8450945576163711133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377902 (A315557 n).toNat

end

end A111626.P8450945576163711133

/-!
# A111627: T(2n, n+2)/n of A109626.

The programs for A111627, there is no canonical definition to state claims against.
-/

/-! ## A111627.P5489813726866733017

`A178474(gcd(A178523(2*(n+1)), A178532(2*(n+1))))`
-/

namespace A111627.P5489813726866733017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178474 (Int.gcd (A178523 (2 * (n + 1))) (A178532 (2 * (n + 1))))

end

end A111627.P5489813726866733017

/-! ## A111627.P13121670180528544637

`lcm(A000034(n), A006345(A187201(3*n+1)))`
-/

namespace A111627.P13121670180528544637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A006345 (A187201 (3 * n + 1)).toNat)

end

end A111627.P13121670180528544637

/-! ## A111627.P16393289671614480435

`A000034(A114800(n)%A349294(n+1))`
-/

namespace A111627.P16393289671614480435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (Int.tmod (A114800 n) (A349294 (n + 1))).toNat

end

end A111627.P16393289671614480435

/-! ## A111627.P15333841024081679434

`A056832(A200454(n+1))`
-/

namespace A111627.P15333841024081679434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056832 (A200454 (n + 1)).toNat

end

end A111627.P15333841024081679434

/-!
# A111629: a(n) = A109626(3n, n)/n.

The programs for A111629, there is no canonical definition to state claims against.
-/

/-! ## A111629.P6978652658622925841

`A109626(C(3*(n+1)+n+1-1, 2)+n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A111629.P6978652658622925841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109626 (Nat.choose ((3 * (n + 1) + (n + 1) : ℤ) - 1).toNat 2 + (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A111629.P6978652658622925841

/-! ## A111629.P15951955048670813612

`A083953(n*A333656(3*n+4))`
-/

namespace A111629.P15951955048670813612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083953 ((n : ℤ) * A333656 (3 * n + 4)).toNat

end

end A111629.P15951955048670813612

/-! ## A111629.P6015116712934821697

`A321091(A028347(n+3)*A329329(n+2))`
-/

namespace A111629.P6015116712934821697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321091 (A028347 (n + 3) * A329329 (n + 2)).toNat

end

end A111629.P6015116712934821697

/-!
# A111630: T(3n, 3n-2)/n of A109626.

The programs for A111630, there is no canonical definition to state claims against.
-/

/-! ## A111630.P7709200246239729802

`4-A111625(3*n+1)`
-/

namespace A111630.P7709200246239729802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A111625 (3 * n + 1)

end

end A111630.P7709200246239729802

/-! ## A111630.P8595960579870905099

`A111624(3*(n+1))/(n+1)`
-/

namespace A111630.P8595960579870905099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111624 (3 * (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A111630.P8595960579870905099

/-! ## A111630.P3821233839557120909

`A106036(A045692(n+1))`
-/

namespace A111630.P3821233839557120909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106036 (A045692 (n + 1)).toNat

end

end A111630.P3821233839557120909

/-!
# A111632: Increasingly larger values in A110412.

The programs for A111632, there is no canonical definition to state claims against.
-/

/-! ## A111632.P9165973936526239208

`record[A111631(n)]`
-/

namespace A111632.P9165973936526239208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111631 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111632.P9165973936526239208

/-!
# A111635: Smallest prime of the form x^(2^n) + y^(2^n) where x,y are distinct integers.

The programs for A111635, there is no canonical definition to state claims against.
-/

/-! ## A111635.P16003453903187645436

`p?[4^n+1]`
-/

namespace A111635.P16003453903187645436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A111635.P16003453903187645436

/-!
# A111636: Triangle read by rows: T(n,k) (0<=k<=n) is the number of labeled graphs having k blue nodes and n-k green ones and only nodes of different colors can be joined by an edge.

The programs for A111636, the canonical program `A111636.P6307058902133419956` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111636 has offset 0).

The definition of A111636 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111636.P6307058902133419956

`2^(col(n)*(row(n)-col(n)))*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111636

/-- `2^(col(n)*(row(n)-col(n)))*C(row(n), col(n))` -/
def P6307058902133419956.Spec : Prop :=
  ∀ n, P6307058902133419956.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P6493335097913030152

`2^col(n)*T(n-1,k)+2^(row(n)-col(n))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A111636.P6493335097913030152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ SequenceMachineLib.triCol n : ℚ) * SequenceMachineLib.triUp a n + (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * SequenceMachineLib.triUpLeft a n

end

end A111636.P6493335097913030152

namespace A111636

/-- `2^col(n)*T(n-1,k)+2^(row(n)-col(n))*T(n-1,k-1)` -/
def P6493335097913030152.Spec : Prop :=
  ∀ n, P6493335097913030152.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P13483231555060617309

`C(row(n), col(n))*A117401(n)`
-/

namespace A111636.P13483231555060617309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A117401 n

end

end A111636.P13483231555060617309

namespace A111636

/-- `C(row(n), col(n))*A117401(n)` -/
def P13483231555060617309.Spec : Prop :=
  ∀ n, P13483231555060617309.a n = A111636 n

end A111636

/-! ## A111636.P7142685606790854374

`2^A004247(n)*C(row(n), col(n))`
-/

namespace A111636.P7142685606790854374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A004247 n : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ)

end

end A111636.P7142685606790854374

namespace A111636

/-- `2^A004247(n)*C(row(n), col(n))` -/
def P7142685606790854374.Spec : Prop :=
  ∀ n, P7142685606790854374.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P4556134449146360191

`2^(col(n)*(row(n)-col(n)))*A007318(n)`
-/

namespace A111636.P4556134449146360191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) : ℤ) * (A007318 n : ℚ)

end

end A111636.P4556134449146360191

namespace A111636

/-- `2^(col(n)*(row(n)-col(n)))*A007318(n)` -/
def P4556134449146360191.Spec : Prop :=
  ∀ n, P4556134449146360191.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P15708262210770499790

`A007318(n)*A117401(n)`
-/

namespace A111636.P15708262210770499790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A117401 n

end

end A111636.P15708262210770499790

namespace A111636

/-- `A007318(n)*A117401(n)` -/
def P15708262210770499790.Spec : Prop :=
  ∀ n, P15708262210770499790.a n = A111636 n

end A111636

/-! ## A111636.P6972079323787653924

`sqrt(A008459(n))*A117401(n)`
-/

namespace A111636.P6972079323787653924
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A117401 n : ℝ)

end

end A111636.P6972079323787653924

namespace A111636

/-- `sqrt(A008459(n))*A117401(n)` -/
def P6972079323787653924.Spec : Prop :=
  ∀ n, P6972079323787653924.a n = (A111636 n : ℝ)

end A111636

/-! ## A111636.P15289257556957159339

`(A014473(n)+1)*A117401(n)`
-/

namespace A111636.P15289257556957159339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A117401 n

end

end A111636.P15289257556957159339

namespace A111636

/-- `(A014473(n)+1)*A117401(n)` -/
def P15289257556957159339.Spec : Prop :=
  ∀ n, P15289257556957159339.a n = A111636 n

end A111636

/-! ## A111636.P1356723217979819294

`2^A004247(n)*A007318(n)`
-/

namespace A111636.P1356723217979819294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A004247 n : ℤ) * (A007318 n : ℚ)

end

end A111636.P1356723217979819294

namespace A111636

/-- `2^A004247(n)*A007318(n)` -/
def P1356723217979819294.Spec : Prop :=
  ∀ n, P1356723217979819294.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P17975223698913855358

`A028326(n)/2*2^A004247(n)`
-/

namespace A111636.P17975223698913855358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 * (2 : ℚ) ^ (A004247 n : ℤ)

end

end A111636.P17975223698913855358

namespace A111636

/-- `A028326(n)/2*2^A004247(n)` -/
def P17975223698913855358.Spec : Prop :=
  ∀ n, P17975223698913855358.a n = (A111636 n : ℚ)

end A111636

/-! ## A111636.P14039860322206461866

`A000079(A004247(n))*A007318(n)`
-/

namespace A111636.P14039860322206461866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004247 n).toNat * A007318 n

end

end A111636.P14039860322206461866

namespace A111636

/-- `A000079(A004247(n))*A007318(n)` -/
def P14039860322206461866.Spec : Prop :=
  ∀ n, P14039860322206461866.a n = A111636 n

end A111636

/-! ## A111636.P7242017267631471670

`A007318(n)*A011782(A077028(n))`
-/

namespace A111636.P7242017267631471670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A011782 (A077028 n).toNat

end

end A111636.P7242017267631471670

namespace A111636

/-- `A007318(n)*A011782(A077028(n))` -/
def P7242017267631471670.Spec : Prop :=
  ∀ n, P7242017267631471670.a n = A111636 n

end A111636

/-! ## A111636.P2169452954765221852

`A007318(n)*A000079(A077028(n)-1)`
-/

namespace A111636.P2169452954765221852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000079 (A077028 n - 1).toNat

end

end A111636.P2169452954765221852

namespace A111636

/-- `A007318(n)*A000079(A077028(n)-1)` -/
def P2169452954765221852.Spec : Prop :=
  ∀ n, P2169452954765221852.a n = A111636 n

end A111636

/-! ## A111636.P3599762144261905590

`sqrt(A118185(n))*A007318(n)`
-/

namespace A111636.P3599762144261905590
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A118185 n : ℝ) * (A007318 n : ℝ)

end

end A111636.P3599762144261905590

namespace A111636

/-- `sqrt(A118185(n))*A007318(n)` -/
def P3599762144261905590.Spec : Prop :=
  ∀ n, P3599762144261905590.a n = (A111636 n : ℝ)

end A111636

/-! ## A111636.P11420885529121847351

`A007318(n)/A118190(n)*A158117(n)`
-/

namespace A111636.P11420885529121847351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (A118190 n : ℚ) * (A158117 n : ℚ)

end

end A111636.P11420885529121847351

namespace A111636

/-- `A007318(n)/A118190(n)*A158117(n)` -/
def P11420885529121847351.Spec : Prop :=
  ∀ n, P11420885529121847351.a n = (A111636 n : ℚ)

end A111636

/-!
# A111637: Number of labeled graphs having n blue nodes and n green ones, where edges join only nodes of different colors.

The programs for A111637, the canonical program `A111637.P4077454426385861453` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111637 has offset 0).

The definition of A111637 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111637.P10167012355905266162

`C(2*n, n)*2^n²`
-/

namespace A111637.P10167012355905266162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) n * 2 ^ n ^ 2

end

end A111637.P10167012355905266162

namespace A111637

/-- `C(2*n, n)*2^n²` -/
def P10167012355905266162.Spec : Prop :=
  ∀ n, (P10167012355905266162.a n : ℤ) = A111637 n

/-- Found by the tactic `unfold_references`. -/
theorem P10167012355905266162.correct : P10167012355905266162.Spec := by
  intro n
  simp only [A111637, Nat.add_sub_cancel, A111637.P10167012355905266162.a, A111637.P4077454426385861453.a, A000984, A000984.P7946844122574426130.a, A002416, A002416.P14306128811858098284.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111637

/-! ## A111637.P9325965566770204735

`A111636(C(2*n+1, 2)+n)`
-/

namespace A111637.P9325965566770204735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111636 (Nat.choose (2 * n + 1) 2 + n)

end

end A111637.P9325965566770204735

namespace A111637

/-- `A111636(C(2*n+1, 2)+n)` -/
def P9325965566770204735.Spec : Prop :=
  ∀ n, P9325965566770204735.a n = A111637 n

end A111637

/-! ## A111637.P4077454426385861453

`A000984(n)*A002416(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111637

/-- `A000984(n)*A002416(n)` -/
def P4077454426385861453.Spec : Prop :=
  ∀ n, P4077454426385861453.a n = A111637 n

theorem P4077454426385861453.correct : P4077454426385861453.Spec := by
  intro n
  simp only [A111637]

end A111637

/-! ## A111637.P17789030781240872357

`2^(n*n)*C(2*n, n)`
-/

namespace A111637.P17789030781240872357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n * n) * Nat.choose (2 * n) n

end

end A111637.P17789030781240872357

namespace A111637

/-- `2^(n*n)*C(2*n, n)` -/
def P17789030781240872357.Spec : Prop :=
  ∀ n, (P17789030781240872357.a n : ℤ) = A111637 n

/-- Found by the tactic `unfold_references`. -/
theorem P17789030781240872357.correct : P17789030781240872357.Spec := by
  intro n
  simp only [A111637, Nat.add_sub_cancel, A111637.P17789030781240872357.a, A111637.P4077454426385861453.a, A000984, A000984.P7946844122574426130.a, A002416, A002416.P14306128811858098284.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111637

/-! ## A111637.P4982437741650259064

`(2*n)!/n!²*2^n²`
-/

namespace A111637.P4982437741650259064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) : ℚ) / (Nat.factorial n ^ 2 : ℚ) * (2 ^ n ^ 2 : ℚ)

end

end A111637.P4982437741650259064

namespace A111637

/-- `(2*n)!/n!²*2^n²` -/
def P4982437741650259064.Spec : Prop :=
  ∀ n, P4982437741650259064.a n = (A111637 n : ℚ)

end A111637

/-!
# A111638: Numbers having a unique partition into three positive triangular numbers.

The programs for A111638, there is no canonical definition to state claims against.
-/

/-! ## A111638.P13578138974346615219

`eq[1, A063993(n)]`
-/

namespace A111638.P13578138974346615219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063993 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111638.P13578138974346615219

/-! ## A111638.P15331116313955406147

`eq[1, A319797(A152950(n+1))]`
-/

namespace A111638.P15331116313955406147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319797 (A152950 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111638.P15331116313955406147

/-! ## A111638.P655874992524202647

`eq[1, A319797(A000124(n)+2)]`
-/

namespace A111638.P655874992524202647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319797 (A000124 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111638.P655874992524202647

/-! ## A111638.P15379663787938104881

`eq[1, A319797(A000217(n)+3)]`
-/

namespace A111638.P15379663787938104881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319797 (A000217 n + 3).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111638.P15379663787938104881

/-! ## A111638.P11849250544116107916

`eq[A052343(n)+1, A002636(n)]`
-/

namespace A111638.P11849250544116107916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A111638.P11849250544116107916

/-!
# A111639: Expansion of (3+8*x-3*x^2-2*x^3)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111639, the canonical program `A111639.P9573368644271344940` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111639 has offset 0).

The definition of A111639 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-3-8x+3x^2+2x^3)/(1+6x+8x^2-2x^3-x^4))` (program `A111639.P9573368644271344940`, by `A111639.P9573368644271344940.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111639.P9573368644271344940

`ogf((-3-8x+3x^2+2x^3)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111639

/-- `ogf((-3-8x+3x^2+2x^3)/(1+6x+8x^2-2x^3-x^4))` -/
def P9573368644271344940.Spec : Prop :=
  ∀ n, P9573368644271344940.a n = A111639 n

theorem P9573368644271344940.correct : P9573368644271344940.Spec := by
  intro n
  simp only [A111639]

end A111639

/-! ## A111639.P6388535003761280586

`A111641(n+1)+A111644(n)+A111640(n)`
-/

namespace A111639.P6388535003761280586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111641 (n + 1) + (A111644 n + A111640 n)

end

end A111639.P6388535003761280586

namespace A111639

/-- `A111641(n+1)+A111644(n)+A111640(n)` -/
def P6388535003761280586.Spec : Prop :=
  ∀ n, P6388535003761280586.a n = A111639 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6388535003761280586.correct : P6388535003761280586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111639, Nat.add_sub_cancel, A111639.P6388535003761280586.a, A111639.P9573368644271344940.a, A111640, A111640.P17602051080538444408.a, A111641, A111641.P2883910519221836878.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-3, -8, 3, 2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111639

/-!
# A111640: Expansion of (-1+3*x+x^2-x^3)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111640, the canonical program `A111640.P17602051080538444408` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111640 has offset 0).

The definition of A111640 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x-x^2+x^3)/(1+6x+8x^2-2x^3-x^4))` (program `A111640.P17602051080538444408`, by `A111640.P17602051080538444408.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111640.P17602051080538444408

`ogf((1-3x-x^2+x^3)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111640

/-- `ogf((1-3x-x^2+x^3)/(1+6x+8x^2-2x^3-x^4))` -/
def P17602051080538444408.Spec : Prop :=
  ∀ n, P17602051080538444408.a n = A111640 n

theorem P17602051080538444408.correct : P17602051080538444408.Spec := by
  intro n
  simp only [A111640]

end A111640

/-! ## A111640.P9676280956513724933

`A111641(n)+A111643(n)+A111642(n)`
-/

namespace A111640.P9676280956513724933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111641 n + (A111643 n + A111642 n)

end

end A111640.P9676280956513724933

namespace A111640

/-- `A111641(n)+A111643(n)+A111642(n)` -/
def P9676280956513724933.Spec : Prop :=
  ∀ n, P9676280956513724933.a n = A111640 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9676280956513724933.correct : P9676280956513724933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111640, Nat.add_sub_cancel, A111640.P9676280956513724933.a, A111640.P17602051080538444408.a, A111641, A111641.P2883910519221836878.a, A111642, A111642.P14854691641383672706.a, A111643, A111643.P16559013869718721392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111640

/-! ## A111640.P5188976410691466003

`A111639(n)-(A111644(n)+A111641(n+1))`
-/

namespace A111640.P5188976410691466003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111639 n - (A111644 n + A111641 (n + 1))

end

end A111640.P5188976410691466003

namespace A111640

/-- `A111639(n)-(A111644(n)+A111641(n+1))` -/
def P5188976410691466003.Spec : Prop :=
  ∀ n, P5188976410691466003.a n = A111640 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5188976410691466003.correct : P5188976410691466003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111640, Nat.add_sub_cancel, A111640.P5188976410691466003.a, A111640.P17602051080538444408.a, A111639, A111639.P9573368644271344940.a, A111641, A111641.P2883910519221836878.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-3, -8, 3, 2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111640

/-!
# A111641: Expansion of -(1+x+3*x^2+x^3)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111641, the canonical program `A111641.P2883910519221836878` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111641 has offset 0).

The definition of A111641 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+3x^2+x^3)/(1+6x+8x^2-2x^3-x^4))` (program `A111641.P2883910519221836878`, by `A111641.P2883910519221836878.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111641.P2883910519221836878

`ogf((1+x+3x^2+x^3)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111641

/-- `ogf((1+x+3x^2+x^3)/(1+6x+8x^2-2x^3-x^4))` -/
def P2883910519221836878.Spec : Prop :=
  ∀ n, P2883910519221836878.a n = A111641 n

theorem P2883910519221836878.correct : P2883910519221836878.Spec := by
  intro n
  simp only [A111641]

end A111641

/-! ## A111641.P17911955107759856851

`A111640(n)-(A111643(n)+A111642(n))`
-/

namespace A111641.P17911955107759856851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111640 n - (A111643 n + A111642 n)

end

end A111641.P17911955107759856851

namespace A111641

/-- `A111640(n)-(A111643(n)+A111642(n))` -/
def P17911955107759856851.Spec : Prop :=
  ∀ n, P17911955107759856851.a n = A111641 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17911955107759856851.correct : P17911955107759856851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111641, Nat.add_sub_cancel, A111641.P17911955107759856851.a, A111641.P2883910519221836878.a, A111640, A111640.P17602051080538444408.a, A111642, A111642.P14854691641383672706.a, A111643, A111643.P16559013869718721392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111641

/-! ## A111641.P713976419512057052

`A111645(n+1)+A077985(n)-A111643(n+1)`
-/

namespace A111641.P713976419512057052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111645 (n + 1) + (A077985 n - A111643 (n + 1))

end

end A111641.P713976419512057052

namespace A111641

/-- `A111645(n+1)+A077985(n)-A111643(n+1)` -/
def P713976419512057052.Spec : Prop :=
  ∀ n, P713976419512057052.a n = A111641 n

/-- Found by the tactic `common_recurrence`. -/
theorem P713976419512057052.correct : P713976419512057052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111641, Nat.add_sub_cancel, A111641.P713976419512057052.a, A111641.P2883910519221836878.a, A077985, A077985.P12460087906222444728.a, A111643, A111643.P16559013869718721392.a, A111645, A111645.P8882102218512292408.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-1, 2, 3] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 2, -1] [1, 4, 1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111641

/-!
# A111642: Expansion of 2*(x-1)*(x+1)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111642, the canonical program `A111642.P14854691641383672706` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111642 has offset 0).

The definition of A111642 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-2x^2)/(1+6x+8x^2-2x^3-x^4))` (program `A111642.P14854691641383672706`, by `A111642.P14854691641383672706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111642.P14854691641383672706

`ogf((2-2x^2)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111642

/-- `ogf((2-2x^2)/(1+6x+8x^2-2x^3-x^4))` -/
def P14854691641383672706.Spec : Prop :=
  ∀ n, P14854691641383672706.a n = A111642 n

theorem P14854691641383672706.correct : P14854691641383672706.Spec := by
  intro n
  simp only [A111642]

end A111642

/-! ## A111642.P14055578616394844448

`Δ[A077985(n)-A125905(n)]`
-/

namespace A111642.P14055578616394844448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077985 n - A125905 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111642.P14055578616394844448

namespace A111642

/-- `Δ[A077985(n)-A125905(n)]` -/
def P14055578616394844448.Spec : Prop :=
  ∀ n, P14055578616394844448.a n = A111642 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14055578616394844448.correct : P14055578616394844448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111642] [A111642.P14055578616394844448.f1, A111642.P14055578616394844448.a, A111642.P14854691641383672706.a] [A077985, A077985.P12460087906222444728.a, A125905, A125905.P9792326582043427263.a]

end A111642

/-! ## A111642.P7937732998950884306

`A111640(n)-(A111643(n)+A111641(n))`
-/

namespace A111642.P7937732998950884306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111640 n - (A111643 n + A111641 n)

end

end A111642.P7937732998950884306

namespace A111642

/-- `A111640(n)-(A111643(n)+A111641(n))` -/
def P7937732998950884306.Spec : Prop :=
  ∀ n, P7937732998950884306.a n = A111642 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7937732998950884306.correct : P7937732998950884306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111642, Nat.add_sub_cancel, A111642.P7937732998950884306.a, A111642.P14854691641383672706.a, A111640, A111640.P17602051080538444408.a, A111641, A111641.P2883910519221836878.a, A111643, A111643.P16559013869718721392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111642

/-! ## A111642.P6787284239702107503

`A111641(n+1)-(A111645(n)+A111644(n+1))`
-/

namespace A111642.P6787284239702107503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111641 (n + 1) - (A111645 n + A111644 (n + 1))

end

end A111642.P6787284239702107503

namespace A111642

/-- `A111641(n+1)-(A111645(n)+A111644(n+1))` -/
def P6787284239702107503.Spec : Prop :=
  ∀ n, P6787284239702107503.a n = A111642 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6787284239702107503.correct : P6787284239702107503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111642, Nat.add_sub_cancel, A111642.P6787284239702107503.a, A111642.P14854691641383672706.a, A111641, A111641.P2883910519221836878.a, A111644, A111644.P7064872782928347919.a, A111645, A111645.P8882102218512292408.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 2, 3] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111642

/-!
# A111643: Expansion of 2*(x+1)^2/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111643, the canonical program `A111643.P16559013869718721392` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111643 has offset 0).

The definition of A111643 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-2-4x-2x^2)/(1+6x+8x^2-2x^3-x^4))` (program `A111643.P16559013869718721392`, by `A111643.P16559013869718721392.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111643.P16559013869718721392

`ogf((-2-4x-2x^2)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111643

/-- `ogf((-2-4x-2x^2)/(1+6x+8x^2-2x^3-x^4))` -/
def P16559013869718721392.Spec : Prop :=
  ∀ n, P16559013869718721392.a n = A111643 n

theorem P16559013869718721392.correct : P16559013869718721392.Spec := by
  intro n
  simp only [A111643]

end A111643

/-! ## A111643.P6386263332803863913

`-(A111644(n)+A077985(n))`
-/

namespace A111643.P6386263332803863913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A111644 n + A077985 n)

end

end A111643.P6386263332803863913

namespace A111643

/-- `-(A111644(n)+A077985(n))` -/
def P6386263332803863913.Spec : Prop :=
  ∀ n, P6386263332803863913.a n = A111643 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6386263332803863913.correct : P6386263332803863913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111643, Nat.add_sub_cancel, A111643.P6386263332803863913.a, A111643.P16559013869718721392.a, A077985, A077985.P12460087906222444728.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 2, -1] [1, 4, 1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111643

/-! ## A111643.P2244943092013135216

`A111642(n)-∑[2*A111642(n)]`
-/

namespace A111643.P2244943092013135216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111642 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111643.P2244943092013135216

namespace A111643

/-- `A111642(n)-∑[2*A111642(n)]` -/
def P2244943092013135216.Spec : Prop :=
  ∀ n, P2244943092013135216.a n = A111643 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2244943092013135216.correct : P2244943092013135216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111643] [A111643.P2244943092013135216.f1, A111643.P2244943092013135216.a, A111643.P16559013869718721392.a] [A111642, A111642.P14854691641383672706.a]

end A111643

/-! ## A111643.P11189195462014723303

`A111640(n)-(A111642(n)+A111641(n))`
-/

namespace A111643.P11189195462014723303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111640 n - (A111642 n + A111641 n)

end

end A111643.P11189195462014723303

namespace A111643

/-- `A111640(n)-(A111642(n)+A111641(n))` -/
def P11189195462014723303.Spec : Prop :=
  ∀ n, P11189195462014723303.a n = A111643 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11189195462014723303.correct : P11189195462014723303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111643, Nat.add_sub_cancel, A111643.P11189195462014723303.a, A111643.P16559013869718721392.a, A111640, A111640.P17602051080538444408.a, A111641, A111641.P2883910519221836878.a, A111642, A111642.P14854691641383672706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111643

/-! ## A111643.P9234766453396831981

`char[A023691(n+1)]-(A111644(n)+A077985(n))`
-/

namespace A111643.P9234766453396831981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023691 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - (A111644 n + A077985 n)

end

end A111643.P9234766453396831981

namespace A111643

/-- `char[A023691(n+1)]-(A111644(n)+A077985(n))` -/
def P9234766453396831981.Spec : Prop :=
  ∀ n, P9234766453396831981.a n = A111643 n

end A111643

/-! ## A111643.P14631633426806323158

`2*(A111644(n+1)-A111641(n+1))`
-/

namespace A111643.P14631633426806323158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A111644 (n + 1) - A111641 (n + 1))

end

end A111643.P14631633426806323158

namespace A111643

/-- `2*(A111644(n+1)-A111641(n+1))` -/
def P14631633426806323158.Spec : Prop :=
  ∀ n, P14631633426806323158.a n = A111643 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14631633426806323158.correct : P14631633426806323158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111643, Nat.add_sub_cancel, A111643.P14631633426806323158.a, A111643.P16559013869718721392.a, A111641, A111641.P2883910519221836878.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111643

/-! ## A111643.P9743778703633936706

`A111640(n+1)-(A111645(n)+A111644(n+1))`
-/

namespace A111643.P9743778703633936706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111640 (n + 1) - (A111645 n + A111644 (n + 1))

end

end A111643.P9743778703633936706

namespace A111643

/-- `A111640(n+1)-(A111645(n)+A111644(n+1))` -/
def P9743778703633936706.Spec : Prop :=
  ∀ n, P9743778703633936706.a n = A111643 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9743778703633936706.correct : P9743778703633936706.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111643, Nat.add_sub_cancel, A111643.P9743778703633936706.a, A111643.P16559013869718721392.a, A111640, A111640.P17602051080538444408.a, A111644, A111644.P7064872782928347919.a, A111645, A111645.P8882102218512292408.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 2, 3] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111643

/-!
# A111644: Expansion of -(1+x^2)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111644, the canonical program `A111644.P7064872782928347919` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111644 has offset 0).

The definition of A111644 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2)/(1+6x+8x^2-2x^3-x^4))` (program `A111644.P7064872782928347919`, by `A111644.P7064872782928347919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111644.P7064872782928347919

`ogf((1+x^2)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111644

/-- `ogf((1+x^2)/(1+6x+8x^2-2x^3-x^4))` -/
def P7064872782928347919.Spec : Prop :=
  ∀ n, P7064872782928347919.a n = A111644 n

theorem P7064872782928347919.correct : P7064872782928347919.Spec := by
  intro n
  simp only [A111644]

end A111644

/-! ## A111644.P6153960727860651132

`-(A111643(n)+A077985(n))`
-/

namespace A111644.P6153960727860651132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A111643 n + A077985 n)

end

end A111644.P6153960727860651132

namespace A111644

/-- `-(A111643(n)+A077985(n))` -/
def P6153960727860651132.Spec : Prop :=
  ∀ n, P6153960727860651132.a n = A111644 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6153960727860651132.correct : P6153960727860651132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111644, Nat.add_sub_cancel, A111644.P6153960727860651132.a, A111644.P7064872782928347919.a, A077985, A077985.P12460087906222444728.a, A111643, A111643.P16559013869718721392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 2, -1] [1, 4, 1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111644

/-! ## A111644.P16153397971334135475

`∑[A111642(n)]-A125905(n)`
-/

namespace A111644.P16153397971334135475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A125905 n

end

end A111644.P16153397971334135475

namespace A111644

/-- `∑[A111642(n)]-A125905(n)` -/
def P16153397971334135475.Spec : Prop :=
  ∀ n, P16153397971334135475.a n = A111644 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16153397971334135475.correct : P16153397971334135475.Spec := by
  sequence_tactic Tactics.window7_closers_references [A111644] [A111644.P16153397971334135475.f1, A111644.P16153397971334135475.a, A111644.P7064872782928347919.a] [A111642, A111642.P14854691641383672706.a, A125905, A125905.P9792326582043427263.a]

end A111644

/-! ## A111644.P2240047508391017145

`∑[A123335(n+1)]-A111643(n)`
-/

namespace A111644.P2240047508391017145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A111643 n

end

end A111644.P2240047508391017145

namespace A111644

/-- `∑[A123335(n+1)]-A111643(n)` -/
def P2240047508391017145.Spec : Prop :=
  ∀ n, P2240047508391017145.a n = A111644 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2240047508391017145.correct : P2240047508391017145.Spec := by
  sequence_tactic Tactics.window7_closers_references [A111644] [A111644.P2240047508391017145.f1, A111644.P2240047508391017145.a, A111644.P7064872782928347919.a] [A111643, A111643.P16559013869718721392.a, A123335, A123335.P5525109471307577526.a]

end A111644

/-! ## A111644.P1719086277599359803

`A111639(n)-(A111641(n+1)+A111640(n))`
-/

namespace A111644.P1719086277599359803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111639 n - (A111641 (n + 1) + A111640 n)

end

end A111644.P1719086277599359803

namespace A111644

/-- `A111639(n)-(A111641(n+1)+A111640(n))` -/
def P1719086277599359803.Spec : Prop :=
  ∀ n, P1719086277599359803.a n = A111644 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1719086277599359803.correct : P1719086277599359803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111644, Nat.add_sub_cancel, A111644.P1719086277599359803.a, A111644.P7064872782928347919.a, A111639, A111639.P9573368644271344940.a, A111640, A111640.P17602051080538444408.a, A111641, A111641.P2883910519221836878.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-3, -8, 3, 2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111644

/-!
# A111645: Expansion of (x+1)*(1-3*x)/((x^2+4*x+1)*(x^2-2*x-1)).

The programs for A111645, the canonical program `A111645.P8882102218512292408` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111645 has offset 0).

The definition of A111645 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-1+2x+3x^2)/(1+6x+8x^2-2x^3-x^4))` (program `A111645.P8882102218512292408`, by `A111645.P8882102218512292408.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111645.P8882102218512292408

`ogf((-1+2x+3x^2)/(1+6x+8x^2-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111645

/-- `ogf((-1+2x+3x^2)/(1+6x+8x^2-2x^3-x^4))` -/
def P8882102218512292408.Spec : Prop :=
  ∀ n, P8882102218512292408.a n = A111645 n

theorem P8882102218512292408.correct : P8882102218512292408.Spec := by
  intro n
  simp only [A111645]

end A111645

/-! ## A111645.P7864337472835149159

`A111640(n+1)-(A111644(n+1)+A111643(n))`
-/

namespace A111645.P7864337472835149159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111640 (n + 1) - (A111644 (n + 1) + A111643 n)

end

end A111645.P7864337472835149159

namespace A111645

/-- `A111640(n+1)-(A111644(n+1)+A111643(n))` -/
def P7864337472835149159.Spec : Prop :=
  ∀ n, P7864337472835149159.a n = A111645 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7864337472835149159.correct : P7864337472835149159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111645, Nat.add_sub_cancel, A111645.P7864337472835149159.a, A111645.P8882102218512292408.a, A111640, A111640.P17602051080538444408.a, A111643, A111643.P16559013869718721392.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 2, 3] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, -1, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-2, -4, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111645

/-! ## A111645.P4638519395481836702

`A111641(n+1)-(A111644(n+1)+A111642(n))`
-/

namespace A111645.P4638519395481836702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111641 (n + 1) - (A111644 (n + 1) + A111642 n)

end

end A111645.P4638519395481836702

namespace A111645

/-- `A111641(n+1)-(A111644(n+1)+A111642(n))` -/
def P4638519395481836702.Spec : Prop :=
  ∀ n, P4638519395481836702.a n = A111645 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4638519395481836702.correct : P4638519395481836702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111645, Nat.add_sub_cancel, A111645.P4638519395481836702.a, A111645.P8882102218512292408.a, A111641, A111641.P2883910519221836878.a, A111642, A111642.P14854691641383672706.a, A111644, A111644.P7064872782928347919.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [-1, 2, 3] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 3, 1] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 0, -2] [1, 6, 8, -2, -1] [1] [1, 6, 8, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111645

/-!
# A111646: Subtracted divisor in admirable numbers.

The programs for A111646, there is no canonical definition to state claims against.
-/

/-! ## A111646.P15603065277296345424

`A111667(n+1)/2`
-/

namespace A111646.P15603065277296345424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111667 (n + 1) : ℚ) / 2

end

end A111646.P15603065277296345424

/-! ## A111646.P12728762448822263295

`A033880(A111592(n+1))/2`
-/

namespace A111646.P12728762448822263295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033880 (A111592 (n + 1)).toNat : ℚ) / 2

end

end A111646.P12728762448822263295

/-! ## A111646.P8687250075951767553

`A014682(A111667(1+n))`
-/

namespace A111646.P8687250075951767553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A111667 (1 + n)).toNat

end

end A111646.P8687250075951767553

/-! ## A111646.P8754756354724292307

`A001281(A111667(n+1))`
-/

namespace A111646.P8754756354724292307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A111667 (n + 1)).toNat

end

end A111646.P8754756354724292307

/-! ## A111646.P12481875919415099743

`A004526(A111667(n+1)+1)`
-/

namespace A111646.P12481875919415099743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A111667 (n + 1) + 1).toNat

end

end A111646.P12481875919415099743

/-! ## A111646.P12983426096310038952

`A000463(A111667(n+1)-1)`
-/

namespace A111646.P12983426096310038952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A111667 (n + 1) - 1).toNat

end

end A111646.P12983426096310038952

/-! ## A111646.P11704869142869490849

`A003602(A111667(n+1)-1)`
-/

namespace A111646.P11704869142869490849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A111667 (n + 1) - 1).toNat

end

end A111646.P11704869142869490849

/-! ## A111646.P5863348671133703710

`A008619(A111667(n+1)-1)`
-/

namespace A111646.P5863348671133703710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A111667 (n + 1) - 1).toNat

end

end A111646.P5863348671133703710

/-! ## A111646.P7842448126821817588

`A004525(A111667(n+1)+2)-1`
-/

namespace A111646.P7842448126821817588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A111667 (n + 1) + 2).toNat - 1

end

end A111646.P7842448126821817588

/-! ## A111646.P3063727689317890327

`A032742(A111667(n+1)+2)-1`
-/

namespace A111646.P3063727689317890327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A111667 (n + 1) + 2).toNat - 1

end

end A111646.P3063727689317890327

/-! ## A111646.P10783624009420415624

`A032742(A111667(n+1)%A202421(n+1))`
-/

namespace A111646.P10783624009420415624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (Int.tmod (A111667 (n + 1)) (A202421 (n + 1))).toNat

end

end A111646.P10783624009420415624

/-!
# A111647: a(n) = A001541(n)*A001653(n+1)*A002315(n).

The programs for A111647, the canonical program `A111647.P7618949794261441761` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111647 has offset 0).

The definition of A111647 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111647.P7618949794261441761

`A001541(n)*A001653(n+1)*A002315(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111647

/-- `A001541(n)*A001653(n+1)*A002315(n)` -/
def P7618949794261441761.Spec : Prop :=
  ∀ n, P7618949794261441761.a n = A111647 n

theorem P7618949794261441761.correct : P7618949794261441761.Spec := by
  intro n
  simp only [A111647]

end A111647

/-! ## A111647.P7969360862444022618

`record[(floor((sqrt(2)+1)^(2*n+1))+2)/4*A077985(n)]`
-/

namespace A111647.P7969360862444022618
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(Real.sqrt (2 : ℝ) + 1) ^ (2 * n + 1)⌋ + 2 : ℚ) / 4 * (A077985 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111647.P7969360862444022618

namespace A111647

/-- `record[(floor((sqrt(2)+1)^(2*n+1))+2)/4*A077985(n)]` -/
def P7969360862444022618.Spec : Prop :=
  ∀ n, P7969360862444022618.a n = (A111647 n : ℚ)

end A111647

/-! ## A111647.P5737231267361576971

`Δ[A001110(n)]*A001541(n)`
-/

namespace A111647.P5737231267361576971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001541 n

end

end A111647.P5737231267361576971

namespace A111647

/-- `Δ[A001110(n)]*A001541(n)` -/
def P5737231267361576971.Spec : Prop :=
  ∀ n, P5737231267361576971.a n = A111647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5737231267361576971.correct : P5737231267361576971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111647] [A111647.P5737231267361576971.f1, A111647.P5737231267361576971.a, A111647.P7618949794261441761.a] [A001110, A001110.P13771865071485673294.a, A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111647

/-! ## A111647.P7046152697514914503

`A001541(n)*A046176(1+n)`
-/

namespace A111647.P7046152697514914503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n * A046176 (1 + n)

end

end A111647.P7046152697514914503

namespace A111647

/-- `A001541(n)*A046176(1+n)` -/
def P7046152697514914503.Spec : Prop :=
  ∀ n, P7046152697514914503.a n = A111647 n

end A111647

/-! ## A111647.P5823779794776134109

`A002315(n)*A011900(2*n)`
-/

namespace A111647.P5823779794776134109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n * A011900 (2 * n)

end

end A111647.P5823779794776134109

namespace A111647

/-- `A002315(n)*A011900(2*n)` -/
def P5823779794776134109.Spec : Prop :=
  ∀ n, P5823779794776134109.a n = A111647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5823779794776134109.correct : P5823779794776134109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111647] [A111647.P5823779794776134109.a, A111647.P7618949794261441761.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A011900, A011900.P4302392934725593623.a]

end A111647

/-!
# A111648: a(n) = A001541(n)^2 + A001653(n+1)^2 + A002315(n)^2.

The programs for A111648, the canonical program `A111648.P16981915538818414011` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111648 has offset 0).

The definition of A111648 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111648.P14473370731542075607

`ogf((3-22x+11x^2)/(1-35x+35x^2-x^3))`
-/

namespace A111648.P14473370731542075607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -22, 11] [1, -35, 35, -1] n

end

end A111648.P14473370731542075607

namespace A111648

/-- `ogf((3-22x+11x^2)/(1-35x+35x^2-x^3))` -/
def P14473370731542075607.Spec : Prop :=
  ∀ n, P14473370731542075607.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14473370731542075607.correct : P14473370731542075607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P14473370731542075607.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111648

/-! ## A111648.P260090981944269229

`A038761(n)²+2`
-/

namespace A111648.P260090981944269229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038761 n ^ 2 + 2

end

end A111648.P260090981944269229

namespace A111648

/-- `A038761(n)²+2` -/
def P260090981944269229.Spec : Prop :=
  ∀ n, P260090981944269229.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P260090981944269229.correct : P260090981944269229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P260090981944269229.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A038761, A038761.P8696052964661000947.a]

end A111648

/-! ## A111648.P16981915538818414011

`A001541(n)²+A001653(n+1)²+A002315(n)²`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111648

/-- `A001541(n)²+A001653(n+1)²+A002315(n)²` -/
def P16981915538818414011.Spec : Prop :=
  ∀ n, P16981915538818414011.a n = A111648 n

theorem P16981915538818414011.correct : P16981915538818414011.Spec := by
  intro n
  simp only [A111648]

end A111648

/-! ## A111648.P1375541400902344689

`Δ[A038725(n)]²+2`
-/

namespace A111648.P1375541400902344689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A111648.P1375541400902344689

namespace A111648

/-- `Δ[A038725(n)]²+2` -/
def P1375541400902344689.Spec : Prop :=
  ∀ n, P1375541400902344689.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1375541400902344689.correct : P1375541400902344689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P1375541400902344689.f1, A111648.P1375541400902344689.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A038725, A038725.P11328021704514278055.a]

end A111648

/-! ## A111648.P6042632974709623871

`Δ[A108261(n)]²+2`
-/

namespace A111648.P6042632974709623871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 2

end

end A111648.P6042632974709623871

namespace A111648

/-- `Δ[A108261(n)]²+2` -/
def P6042632974709623871.Spec : Prop :=
  ∀ n, P6042632974709623871.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6042632974709623871.correct : P6042632974709623871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P6042632974709623871.f1, A111648.P6042632974709623871.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A108261, A108261.P12236067375405267424.a]

end A111648

/-! ## A111648.P3257019362685083719

`A048654(2*n)²+2`
-/

namespace A111648.P3257019362685083719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048654 (2 * n) ^ 2 + 2

end

end A111648.P3257019362685083719

namespace A111648

/-- `A048654(2*n)²+2` -/
def P3257019362685083719.Spec : Prop :=
  ∀ n, P3257019362685083719.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3257019362685083719.correct : P3257019362685083719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P3257019362685083719.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A048654, A048654.P7288807868170625605.a]

end A111648

/-! ## A111648.P2985912810653847643

`A077442(2*n)²+2`
-/

namespace A111648.P2985912810653847643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 (2 * n) ^ 2 + 2

end

end A111648.P2985912810653847643

namespace A111648

/-- `A077442(2*n)²+2` -/
def P2985912810653847643.Spec : Prop :=
  ∀ n, P2985912810653847643.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2985912810653847643.correct : P2985912810653847643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P2985912810653847643.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A077442, A077442.P5365725196135431376.a]

end A111648

/-! ## A111648.P13741720345890846557

`A075870(2*n+1)+A008844(n)`
-/

namespace A111648.P13741720345890846557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075870 (2 * n + 1) + A008844 n

end

end A111648.P13741720345890846557

namespace A111648

/-- `A075870(2*n+1)+A008844(n)` -/
def P13741720345890846557.Spec : Prop :=
  ∀ n, P13741720345890846557.a n = A111648 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13741720345890846557.correct : P13741720345890846557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111648] [A111648.P13741720345890846557.a, A111648.P16981915538818414011.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A008844, A008844.P17120387419384741438.a, A075870, A075870.P348426227771511766.a]

end A111648

/-! ## A111648.P6989432816614973045

`A075870(2*n+1)+A000129(2*n+1)²`
-/

namespace A111648.P6989432816614973045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075870 (2 * n + 1) + A000129 (2 * n + 1) ^ 2

end

end A111648.P6989432816614973045

namespace A111648

/-- `A075870(2*n+1)+A000129(2*n+1)²` -/
def P6989432816614973045.Spec : Prop :=
  ∀ n, P6989432816614973045.a n = A111648 n

end A111648

/-!
# A111649: a(n) = A001541(n)*A001653(n+1) + A001541(n)*A002315(n) + A001653(n+1)*A002315(n).

The programs for A111649, the canonical program `A111649.P15838911641560207174` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111649 has offset 0).

The definition of A111649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111649.P15202666633711180175

`ogf((3-34x-x^2)/(1-35x+35x^2-x^3))`
-/

namespace A111649.P15202666633711180175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -34, -1] [1, -35, 35, -1] n

end

end A111649.P15202666633711180175

namespace A111649

/-- `ogf((3-34x-x^2)/(1-35x+35x^2-x^3))` -/
def P15202666633711180175.Spec : Prop :=
  ∀ n, P15202666633711180175.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15202666633711180175.correct : P15202666633711180175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P15202666633711180175.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111649

/-! ## A111649.P4548152678062560372

`2*A046176(n+1)+1`
-/

namespace A111649.P4548152678062560372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046176 (n + 1) + 1

end

end A111649.P4548152678062560372

namespace A111649

/-- `2*A046176(n+1)+1` -/
def P4548152678062560372.Spec : Prop :=
  ∀ n, P4548152678062560372.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4548152678062560372.correct : P4548152678062560372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P4548152678062560372.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A046176, A046176.P17036293458756997446.a]

end A111649

/-! ## A111649.P3711957346221900105

`A001652(2*n)+A002315(n)²+2`
-/

namespace A111649.P3711957346221900105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001652 (2 * n) + A002315 n ^ 2 + 2

end

end A111649.P3711957346221900105

namespace A111649

/-- `A001652(2*n)+A002315(n)²+2` -/
def P3711957346221900105.Spec : Prop :=
  ∀ n, P3711957346221900105.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3711957346221900105.correct : P3711957346221900105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P3711957346221900105.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001652, A001652.P6132989287930925608.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111649

/-! ## A111649.P15838911641560207174

`A001541(n)*A001653(n+1)+A001541(n)*A002315(n)+A001653(n+1)*A002315(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111649

/-- `A001541(n)*A001653(n+1)+A001541(n)*A002315(n)+A001653(n+1)*A002315(n)` -/
def P15838911641560207174.Spec : Prop :=
  ∀ n, P15838911641560207174.a n = A111649 n

theorem P15838911641560207174.correct : P15838911641560207174.Spec := by
  intro n
  simp only [A111649]

end A111649

/-! ## A111649.P1827474636120530289

`A001653(2*n+2)-2*A002315(n)²`
-/

namespace A111649.P1827474636120530289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (2 * n + 2) - 2 * A002315 n ^ 2

end

end A111649.P1827474636120530289

namespace A111649

/-- `A001653(2*n+2)-2*A002315(n)²` -/
def P1827474636120530289.Spec : Prop :=
  ∀ n, P1827474636120530289.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1827474636120530289.correct : P1827474636120530289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P1827474636120530289.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111649

/-! ## A111649.P4213281639400566201

`A182189(Δ[n²])`
-/

namespace A111649.P4213281639400566201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182189 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A111649.P4213281639400566201

namespace A111649

/-- `A182189(Δ[n²])` -/
def P4213281639400566201.Spec : Prop :=
  ∀ n, P4213281639400566201.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213281639400566201.correct : P4213281639400566201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P4213281639400566201.f1, A111649.P4213281639400566201.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A182189, A182189.P11996278113594985545.a]

end A111649

/-! ## A111649.P4527101596171489367

`A105058(2*n)+2`
-/

namespace A111649.P4527101596171489367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105058 (2 * n) + 2

end

end A111649.P4527101596171489367

namespace A111649

/-- `A105058(2*n)+2` -/
def P4527101596171489367.Spec : Prop :=
  ∀ n, P4527101596171489367.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4527101596171489367.correct : P4527101596171489367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P4527101596171489367.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a, A105058, A105058.P11104215766026663532.a]

end A111649

/-! ## A111649.P4944409033149246735

`A111954(4*n+2)`
-/

namespace A111649.P4944409033149246735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111954 (4 * n + 2)

end

end A111649.P4944409033149246735

namespace A111649

/-- `A111954(4*n+2)` -/
def P4944409033149246735.Spec : Prop :=
  ∀ n, P4944409033149246735.a n = A111649 n

end A111649

/-! ## A111649.P10804942961235497530

`A174191(4*n+2)`
-/

namespace A111649.P10804942961235497530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174191 (4 * n + 2)

end

end A111649.P10804942961235497530

namespace A111649

/-- `A174191(4*n+2)` -/
def P10804942961235497530.Spec : Prop :=
  ∀ n, P10804942961235497530.a n = A111649 n

end A111649

/-! ## A111649.P9733754280591278440

`1+A001542(2*n+1)`
-/

namespace A111649.P9733754280591278440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001542 (2 * n + 1)

end

end A111649.P9733754280591278440

namespace A111649

/-- `1+A001542(2*n+1)` -/
def P9733754280591278440.Spec : Prop :=
  ∀ n, P9733754280591278440.a n = A111649 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9733754280591278440.correct : P9733754280591278440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111649] [A111649.P9733754280591278440.a, A111649.P15838911641560207174.a] [A001541, A001541.P3730671586373433410.a, A001542, A001542.P12377176778292333708.a, A001653, A001653.P8010489916102110827.a, A002315, A002315.P5084403563182278193.a]

end A111649

/-!
# A111650: 2n appears n times (n>0).

The programs for A111650, the canonical program `A111650.P12812755283030262400` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111650 has offset 1).

The definition of A111650 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111650.P12812755283030262400

`2*A002024(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111650

/-- `2*A002024(n+1)` -/
def P12812755283030262400.Spec : Prop :=
  ∀ n, P12812755283030262400.a n = A111650 (n + 1)

theorem P12812755283030262400.correct : P12812755283030262400.Spec := by
  intro n
  simp only [A111650, Nat.add_sub_cancel]

end A111650

/-! ## A111650.P11479507288394920547

`∑[abs(T(n-1,k))]` with `a(0)=2`
-/

namespace A111650.P11479507288394920547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P11479507288394920547

namespace A111650

/-- `∑[abs(T(n-1,k))]` -/
def P11479507288394920547.Spec : Prop :=
  ∀ n, (P11479507288394920547.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P13365709945701749241

`∑[dr(T(n-1,k))]` with `a(0)=2`
-/

namespace A111650.P13365709945701749241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.triUp f1 n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P13365709945701749241

namespace A111650

/-- `∑[dr(T(n-1,k))]` -/
def P13365709945701749241.Spec : Prop :=
  ∀ n, (P13365709945701749241.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P16586817241429612213

`∑[floor(T(n-1,k))]` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A111650.P16586817241429612213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P16586817241429612213

namespace A111650

/-- `∑[floor(T(n-1,k))]` -/
def P16586817241429612213.Spec : Prop :=
  ∀ n, (P16586817241429612213.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P4043542299896654132

`∑[ceil(T(n-1,k))]` with `a(0)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A111650.P4043542299896654132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P4043542299896654132

namespace A111650

/-- `∑[ceil(T(n-1,k))]` -/
def P4043542299896654132.Spec : Prop :=
  ∀ n, (P4043542299896654132.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P11388487612979827424

`∑[round(T(n-1,k))]` with `a(0)=2`

`round` is left out, it is the identity on integers.
-/

namespace A111650.P11388487612979827424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P11388487612979827424

namespace A111650

/-- `∑[round(T(n-1,k))]` -/
def P11388487612979827424.Spec : Prop :=
  ∀ n, (P11388487612979827424.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P14350325869333983294

`2*fp[∑[n]]`
-/

namespace A111650.P14350325869333983294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A111650.P14350325869333983294

namespace A111650

/-- `2*fp[∑[n]]` -/
def P14350325869333983294.Spec : Prop :=
  ∀ n, (P14350325869333983294.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P1209660103737650250

`∑[2*char[∑[n]]]`
-/

namespace A111650.P1209660103737650250
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111650.P1209660103737650250

namespace A111650

/-- `∑[2*char[∑[n]]]` -/
def P1209660103737650250.Spec : Prop :=
  ∀ n, (P1209660103737650250.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P9541493952262176443

`2*(1+row(n))`
-/

namespace A111650.P9541493952262176443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + SequenceMachineLib.triRow n)

end

end A111650.P9541493952262176443

namespace A111650

/-- `2*(1+row(n))` -/
def P9541493952262176443.Spec : Prop :=
  ∀ n, (P9541493952262176443.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P12837869322863925609

`row(n)+2+row(n)`
-/

namespace A111650.P12837869322863925609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + 2 + SequenceMachineLib.triRow n

end

end A111650.P12837869322863925609

namespace A111650

/-- `row(n)+2+row(n)` -/
def P12837869322863925609.Spec : Prop :=
  ∀ n, (P12837869322863925609.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P12179847638966201017

`2*fp[C(n, 2)]-2`
-/

namespace A111650.P12179847638966201017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - 2

end

end A111650.P12179847638966201017

namespace A111650

/-- `2*fp[C(n, 2)]-2` -/
def P12179847638966201017.Spec : Prop :=
  ∀ n, P12179847638966201017.a n = A111650 (n + 1)

end A111650

/-! ## A111650.P7971799841686028279

`2*round(record[sqrt(xor(1, n))])`
-/

namespace A111650.P7971799841686028279
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 1 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A111650.P7971799841686028279

namespace A111650

/-- `2*round(record[sqrt(xor(1, n))])` -/
def P7971799841686028279.Spec : Prop :=
  ∀ n, P7971799841686028279.a n = A111650 (n + 1)

end A111650

/-! ## A111650.P9592100586154945180

`2*round(record[sqrt(or(2, n))])`
-/

namespace A111650.P9592100586154945180
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.lor 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A111650.P9592100586154945180

namespace A111650

/-- `2*round(record[sqrt(or(2, n))])` -/
def P9592100586154945180.Spec : Prop :=
  ∀ n, P9592100586154945180.a n = A111650 (n + 1)

end A111650

/-! ## A111650.P941554835400296636

`2^(log2(fp[∑[n]])+1)`
-/

namespace A111650.P941554835400296636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℝ) + 1)

end

end A111650.P941554835400296636

namespace A111650

/-- `2^(log2(fp[∑[n]])+1)` -/
def P941554835400296636.Spec : Prop :=
  ∀ n, P941554835400296636.a n = (A111650 (n + 1) : ℝ)

end A111650

/-! ## A111650.P9878790371625470083

`val((2^fp[∑[n]])², 2)`
-/

namespace A111650.P9878790371625470083
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((2 ^ SequenceMachineLib.nth (fun j => n < f1 j) 0) ^ 2) 2

end

end A111650.P9878790371625470083

namespace A111650

/-- `val((2^fp[∑[n]])², 2)` -/
def P9878790371625470083.Spec : Prop :=
  ∀ n, (P9878790371625470083.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P5451498568719037111

`fp[∑[n-gcd(n, ∑[n])]]`
-/

namespace A111650.P5451498568719037111
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f3 j) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A111650.P5451498568719037111

namespace A111650

/-- `fp[∑[n-gcd(n, ∑[n])]]` -/
def P5451498568719037111.Spec : Prop :=
  ∀ n, (P5451498568719037111.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P9139552178088475476

`fp[∑[n]]+∑[char[∑[n]]]`
-/

namespace A111650.P9139552178088475476
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A111650.P9139552178088475476

namespace A111650

/-- `fp[∑[n]]+∑[char[∑[n]]]` -/
def P9139552178088475476.Spec : Prop :=
  ∀ n, (P9139552178088475476.a n : ℤ) = A111650 (n + 1)

end A111650

/-! ## A111650.P1238292949778515774

`comp[∑[n]]-fp[comp[∑[n]]]`
-/

namespace A111650.P1238292949778515774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (SequenceMachineLib.nth (fun j => n < f3 j) 0 : ℤ)

end

end A111650.P1238292949778515774

namespace A111650

/-- `comp[∑[n]]-fp[comp[∑[n]]]` -/
def P1238292949778515774.Spec : Prop :=
  ∀ n, P1238292949778515774.a n = A111650 (n + 1)

end A111650

/-! ## A111650.P15102687126642540494

`4-2*(1-row(n))`
-/

namespace A111650.P15102687126642540494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - 2 * (1 - (SequenceMachineLib.triRow n : ℤ))

end

end A111650.P15102687126642540494

namespace A111650

/-- `4-2*(1-row(n))` -/
def P15102687126642540494.Spec : Prop :=
  ∀ n, P15102687126642540494.a n = A111650 (n + 1)

end A111650

/-! ## A111650.P707133903617938984

`2*round(sqrt(or(1, 2*n)))`
-/

namespace A111650.P707133903617938984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway (Real.sqrt (Nat.lor 1 (2 * n) : ℝ))

end

end A111650.P707133903617938984

namespace A111650

/-- `2*round(sqrt(or(1, 2*n)))` -/
def P707133903617938984.Spec : Prop :=
  ∀ n, P707133903617938984.a n = A111650 (n + 1)

end A111650

/-!
# A111651: n appears 3n times.

The programs for A111651, the canonical program `A111651.P16715932718609064357` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111651 has offset 1).

The definition of A111651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111651.P9796346485848212661

`round(sqrt(2/3*(n+1)))`
-/

namespace A111651.P9796346485848212661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((2 : ℚ) / 3 * (n + 1 : ℚ) : ℝ))

end

end A111651.P9796346485848212661

namespace A111651

/-- `round(sqrt(2/3*(n+1)))` -/
def P9796346485848212661.Spec : Prop :=
  ∀ n, P9796346485848212661.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P16715932718609064357

`A002024(ceil((n+1)/3))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111651

/-- `A002024(ceil((n+1)/3))` -/
def P16715932718609064357.Spec : Prop :=
  ∀ n, P16715932718609064357.a n = A111651 (n + 1)

theorem P16715932718609064357.correct : P16715932718609064357.Spec := by
  intro n
  simp only [A111651, Nat.add_sub_cancel]

end A111651

/-! ## A111651.P5469875425844867630

`fp[3*∑[n]]`
-/

namespace A111651.P5469875425844867630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A111651.P5469875425844867630

namespace A111651

/-- `fp[3*∑[n]]` -/
def P5469875425844867630.Spec : Prop :=
  ∀ n, (P5469875425844867630.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P6423408590669804886

`∑[char[3*C(n, 2)]]`
-/

namespace A111651.P6423408590669804886
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P6423408590669804886

namespace A111651

/-- `∑[char[3*C(n, 2)]]` -/
def P6423408590669804886.Spec : Prop :=
  ∀ n, (P6423408590669804886.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P15568043034524401027

`1+row(floor(n/3))`
-/

namespace A111651.P15568043034524401027
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triRow ⌊(n : ℚ) / 3⌋.toNat

end

end A111651.P15568043034524401027

namespace A111651

/-- `1+row(floor(n/3))` -/
def P15568043034524401027.Spec : Prop :=
  ∀ n, (P15568043034524401027.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P17014507208145542396

`fp[3*C(n, 2)]-1`
-/

namespace A111651.P17014507208145542396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - 1

end

end A111651.P17014507208145542396

namespace A111651

/-- `fp[3*C(n, 2)]-1` -/
def P17014507208145542396.Spec : Prop :=
  ∀ n, P17014507208145542396.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P2057116072213954161

`round(sqrt(∑[gcd(3, n)-1]))`
-/

namespace A111651.P2057116072213954161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 3 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ))

end

end A111651.P2057116072213954161

namespace A111651

/-- `round(sqrt(∑[gcd(3, n)-1]))` -/
def P2057116072213954161.Spec : Prop :=
  ∀ n, P2057116072213954161.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P4971989040321811431

`∑[char[∑[lcm(n, 3*n)]]]`
-/

namespace A111651.P4971989040321811431
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (3 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P4971989040321811431

namespace A111651

/-- `∑[char[∑[lcm(n, 3*n)]]]` -/
def P4971989040321811431.Spec : Prop :=
  ∀ n, (P4971989040321811431.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P4478898778367741944

`∑[char[∑[3*or(n, n)]]]`
-/

namespace A111651.P4478898778367741944
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.lor n n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P4478898778367741944

namespace A111651

/-- `∑[char[∑[3*or(n, n)]]]` -/
def P4478898778367741944.Spec : Prop :=
  ∀ n, (P4478898778367741944.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P13897668720768150496

`∑[char[∑[a(n-1)+3]]]` with `a(0)=0`
-/

namespace A111651.P13897668720768150496
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f3 =>
  f3 (n - 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P13897668720768150496

namespace A111651

/-- `∑[char[∑[a(n-1)+3]]]` -/
def P13897668720768150496.Spec : Prop :=
  ∀ n, (P13897668720768150496.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P18075527391546486391

`row(∑[char[3*(n+1)]])+1`
-/

namespace A111651.P18075527391546486391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A111651.P18075527391546486391

namespace A111651

/-- `row(∑[char[3*(n+1)]])+1` -/
def P18075527391546486391.Spec : Prop :=
  ∀ n, (P18075527391546486391.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P14338662133470322894

`comp[3*C(n, 2)+n-1]-n`
-/

namespace A111651.P14338662133470322894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.choose n 2 : ℤ) + ((n : ℤ) - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A111651.P14338662133470322894

namespace A111651

/-- `comp[3*C(n, 2)+n-1]-n` -/
def P14338662133470322894.Spec : Prop :=
  ∀ n, P14338662133470322894.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P5866279999772509514

`fp[∑[n+2]+(n+1)²]+1`
-/

namespace A111651.P5866279999772509514
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1

end

end A111651.P5866279999772509514

namespace A111651

/-- `fp[∑[n+2]+(n+1)²]+1` -/
def P5866279999772509514.Spec : Prop :=
  ∀ n, (P5866279999772509514.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P12295493896841922900

`∑[char[A045943(n)]]`
-/

namespace A111651.P12295493896841922900
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P12295493896841922900

namespace A111651

/-- `∑[char[A045943(n)]]` -/
def P12295493896841922900.Spec : Prop :=
  ∀ n, (P12295493896841922900.a n : ℤ) = A111651 (n + 1)

end A111651

/-! ## A111651.P7969755670269700830

`∑[A023531(3*n)]`
-/

namespace A111651.P7969755670269700830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P7969755670269700830

namespace A111651

/-- `∑[A023531(3*n)]` -/
def P7969755670269700830.Spec : Prop :=
  ∀ n, P7969755670269700830.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P5845339239466759242

`∑[A115356(3*n)]`
-/

namespace A111651.P5845339239466759242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115356 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111651.P5845339239466759242

namespace A111651

/-- `∑[A115356(3*n)]` -/
def P5845339239466759242.Spec : Prop :=
  ∀ n, P5845339239466759242.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P8177668560331271572

`A183295(n+1)-n`
-/

namespace A111651.P8177668560331271572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183295 (n + 1) - (n : ℤ)

end

end A111651.P8177668560331271572

namespace A111651

/-- `A183295(n+1)-n` -/
def P8177668560331271572.Spec : Prop :=
  ∀ n, P8177668560331271572.a n = A111651 (n + 1)

end A111651

/-! ## A111651.P10164688009361621102

`A183217(n+1)-(n+1)`
-/

namespace A111651.P10164688009361621102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183217 (n + 1) - (n + 1 : ℤ)

end

end A111651.P10164688009361621102

namespace A111651

/-- `A183217(n+1)-(n+1)` -/
def P10164688009361621102.Spec : Prop :=
  ∀ n, P10164688009361621102.a n = A111651 (n + 1)

end A111651

/-!
# A111652: 3n appears n times.

The programs for A111652, the canonical program `A111652.P14375499418196975320` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111652 has offset 1).

The definition of A111652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111652.P14375499418196975320

`3*A002024(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111652

/-- `3*A002024(n+1)` -/
def P14375499418196975320.Spec : Prop :=
  ∀ n, P14375499418196975320.a n = A111652 (n + 1)

theorem P14375499418196975320.correct : P14375499418196975320.Spec := by
  intro n
  simp only [A111652, Nat.add_sub_cancel]

end A111652

/-! ## A111652.P15817333293094203715

`A111650(n+1)*3/2`
-/

namespace A111652.P15817333293094203715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111650 (n + 1) * 3 : ℚ) / 2

end

end A111652.P15817333293094203715

namespace A111652

/-- `A111650(n+1)*3/2` -/
def P15817333293094203715.Spec : Prop :=
  ∀ n, P15817333293094203715.a n = (A111652 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15817333293094203715.correct : P15817333293094203715.Spec := by
  intro n
  simp only [A111652, Nat.add_sub_cancel, A111652.P15817333293094203715.a, A111652.P14375499418196975320.a, A002024, A002024.P11700297927830783882.a, A111650, A111650.P12812755283030262400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A111652

/-! ## A111652.P5391824123208002368

`∑[abs(T(n-1,k))]` with `a(0)=3`
-/

namespace A111652.P5391824123208002368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P5391824123208002368

namespace A111652

/-- `∑[abs(T(n-1,k))]` -/
def P5391824123208002368.Spec : Prop :=
  ∀ n, (P5391824123208002368.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P16501329196831507499

`∑[dr(T(n-1,k))]` with `a(0)=3`
-/

namespace A111652.P16501329196831507499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.triUp f1 n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P16501329196831507499

namespace A111652

/-- `∑[dr(T(n-1,k))]` -/
def P16501329196831507499.Spec : Prop :=
  ∀ n, (P16501329196831507499.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P10275142647488694888

`∑[floor(T(n-1,k))]` with `a(0)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A111652.P10275142647488694888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P10275142647488694888

namespace A111652

/-- `∑[floor(T(n-1,k))]` -/
def P10275142647488694888.Spec : Prop :=
  ∀ n, (P10275142647488694888.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P6564088489786928640

`∑[ceil(T(n-1,k))]` with `a(0)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A111652.P6564088489786928640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P6564088489786928640

namespace A111652

/-- `∑[ceil(T(n-1,k))]` -/
def P6564088489786928640.Spec : Prop :=
  ∀ n, (P6564088489786928640.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P295557450872055831

`∑[round(T(n-1,k))]` with `a(0)=3`

`round` is left out, it is the identity on integers.
-/

namespace A111652.P295557450872055831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P295557450872055831

namespace A111652

/-- `∑[round(T(n-1,k))]` -/
def P295557450872055831.Spec : Prop :=
  ∀ n, (P295557450872055831.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P16935629735887599680

`3*fp[∑[n]]`
-/

namespace A111652.P16935629735887599680
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A111652.P16935629735887599680

namespace A111652

/-- `3*fp[∑[n]]` -/
def P16935629735887599680.Spec : Prop :=
  ∀ n, (P16935629735887599680.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P167054502475686184

`∑[3*char[∑[n]]]`
-/

namespace A111652.P167054502475686184
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111652.P167054502475686184

namespace A111652

/-- `∑[3*char[∑[n]]]` -/
def P167054502475686184.Spec : Prop :=
  ∀ n, (P167054502475686184.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P16337805258694400941

`3*(row(n)+1)`
-/

namespace A111652.P16337805258694400941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (SequenceMachineLib.triRow n + 1)

end

end A111652.P16337805258694400941

namespace A111652

/-- `3*(row(n)+1)` -/
def P16337805258694400941.Spec : Prop :=
  ∀ n, (P16337805258694400941.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P755981749452074894

`3*fp[C(n, 2)]-3`
-/

namespace A111652.P755981749452074894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - 3

end

end A111652.P755981749452074894

namespace A111652

/-- `3*fp[C(n, 2)]-3` -/
def P755981749452074894.Spec : Prop :=
  ∀ n, P755981749452074894.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P9619803584020697902

`3*round(record[sqrt(xor(1, n))])`
-/

namespace A111652.P9619803584020697902
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 1 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A111652.P9619803584020697902

namespace A111652

/-- `3*round(record[sqrt(xor(1, n))])` -/
def P9619803584020697902.Spec : Prop :=
  ∀ n, P9619803584020697902.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P3877902630413749718

`3*round(record[sqrt(or(2, n))])`
-/

namespace A111652.P3877902630413749718
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.lor 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A111652.P3877902630413749718

namespace A111652

/-- `3*round(record[sqrt(or(2, n))])` -/
def P3877902630413749718.Spec : Prop :=
  ∀ n, P3877902630413749718.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P13972160121108894423

`6-3*(1-row(n))`
-/

namespace A111652.P13972160121108894423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - 3 * (1 - (SequenceMachineLib.triRow n : ℤ))

end

end A111652.P13972160121108894423

namespace A111652

/-- `6-3*(1-row(n))` -/
def P13972160121108894423.Spec : Prop :=
  ∀ n, P13972160121108894423.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P6351266880112013528

`3*round(sqrt(or(1, 2*n)))`
-/

namespace A111652.P6351266880112013528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (Real.sqrt (Nat.lor 1 (2 * n) : ℝ))

end

end A111652.P6351266880112013528

namespace A111652

/-- `3*round(sqrt(or(1, 2*n)))` -/
def P6351266880112013528.Spec : Prop :=
  ∀ n, P6351266880112013528.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P3633961065185414581

`3*round(sqrt(xor(1, 2*n)))`
-/

namespace A111652.P3633961065185414581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (Real.sqrt (Nat.xor 1 (2 * n) : ℝ))

end

end A111652.P3633961065185414581

namespace A111652

/-- `3*round(sqrt(xor(1, 2*n)))` -/
def P3633961065185414581.Spec : Prop :=
  ∀ n, P3633961065185414581.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P12136110386620742041

`3*(comp[C(n, 2)]-(n+1))`
-/

namespace A111652.P12136110386620742041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n + 1 : ℤ))

end

end A111652.P12136110386620742041

namespace A111652

/-- `3*(comp[C(n, 2)]-(n+1))` -/
def P12136110386620742041.Spec : Prop :=
  ∀ n, P12136110386620742041.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P3576029065037180058

`a(n-a(n-1)/3)+3` with `a(0)=3`
-/

namespace A111652.P3576029065037180058
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (SequenceMachineLib.roundAway ((n : ℚ) - (a (n - 1) : ℚ) / 3)).toNat + 3

end

end A111652.P3576029065037180058

namespace A111652

/-- `a(n-a(n-1)/3)+3` -/
def P3576029065037180058.Spec : Prop :=
  ∀ n, (P3576029065037180058.a n : ℤ) = A111652 (n + 1)

end A111652

/-! ## A111652.P6333612880579990381

`3*round(sqrt(2*n+1))%(n+2)`
-/

namespace A111652.P6333612880579990381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))) (n + 2 : ℤ)

end

end A111652.P6333612880579990381

namespace A111652

/-- `3*round(sqrt(2*n+1))%(n+2)` -/
def P6333612880579990381.Spec : Prop :=
  ∀ n, P6333612880579990381.a n = A111652 (n + 1)

end A111652

/-! ## A111652.P4852851788975267565

`A008486(fp[∑[n]])`
-/

namespace A111652.P4852851788975267565
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A111652.P4852851788975267565

namespace A111652

/-- `A008486(fp[∑[n]])` -/
def P4852851788975267565.Spec : Prop :=
  ∀ n, P4852851788975267565.a n = A111652 (n + 1)

end A111652

/-!
# A111653: n-th composite number appears n times.

The programs for A111653, the canonical program `A111653.P5550357090715503536` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111653 has offset 1).

The definition of A111653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111653.P5550357090715503536

`A002808(fp[∑[n]])`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111653

/-- `A002808(fp[∑[n]])` -/
def P5550357090715503536.Spec : Prop :=
  ∀ n, P5550357090715503536.a n = A111653 (n + 1)

theorem P5550357090715503536.correct : P5550357090715503536.Spec := by
  intro n
  simp only [A111653, Nat.add_sub_cancel]

end A111653

/-! ## A111653.P5377095173209385568

`A018252(2+row(n))`
-/

namespace A111653.P5377095173209385568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (2 + SequenceMachineLib.triRow n)

end

end A111653.P5377095173209385568

namespace A111653

/-- `A018252(2+row(n))` -/
def P5377095173209385568.Spec : Prop :=
  ∀ n, P5377095173209385568.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P2617205344883429133

`A065090(3+row(n))`
-/

namespace A111653.P2617205344883429133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (3 + SequenceMachineLib.triRow n)

end

end A111653.P2617205344883429133

namespace A111653

/-- `A065090(3+row(n))` -/
def P2617205344883429133.Spec : Prop :=
  ∀ n, P2617205344883429133.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P2811120219695222391

`A141468(3+row(n))`
-/

namespace A111653.P2811120219695222391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (3 + SequenceMachineLib.triRow n)

end

end A111653.P2811120219695222391

namespace A111653

/-- `A141468(3+row(n))` -/
def P2811120219695222391.Spec : Prop :=
  ∀ n, P2811120219695222391.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P11055902048412751387

`A129131(A131507(n))`
-/

namespace A111653.P11055902048412751387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129131 (A131507 n).toNat

end

end A111653.P11055902048412751387

namespace A111653

/-- `A129131(A131507(n))` -/
def P11055902048412751387.Spec : Prop :=
  ∀ n, P11055902048412751387.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P8496181324931171909

`A026239(A005145(n+1))`
-/

namespace A111653.P8496181324931171909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A005145 (n + 1)).toNat

end

end A111653.P8496181324931171909

namespace A111653

/-- `A026239(A005145(n+1))` -/
def P8496181324931171909.Spec : Prop :=
  ∀ n, P8496181324931171909.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P13514948811863367361

`A067747(A111650(n+1))`
-/

namespace A111653.P13514948811863367361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A111650 (n + 1)).toNat

end

end A111653.P13514948811863367361

namespace A111653

/-- `A067747(A111650(n+1))` -/
def P13514948811863367361.Spec : Prop :=
  ∀ n, P13514948811863367361.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P8834931616903386378

`A026234(A389809(n+1))`
-/

namespace A111653.P8834931616903386378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026234 (A389809 (n + 1)).toNat

end

end A111653.P8834931616903386378

namespace A111653

/-- `A026234(A389809(n+1))` -/
def P8834931616903386378.Spec : Prop :=
  ∀ n, P8834931616903386378.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P499693618112785905

`A073846(A111650(n+1)+1)`
-/

namespace A111653.P499693618112785905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A111650 (n + 1) + 1).toNat

end

end A111653.P499693618112785905

namespace A111653

/-- `A073846(A111650(n+1)+1)` -/
def P499693618112785905.Spec : Prop :=
  ∀ n, P499693618112785905.a n = A111653 (n + 1)

end A111653

/-! ## A111653.P12169720006880148092

`A136527(A127739(n+1))`
-/

namespace A111653.P12169720006880148092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136527 (A127739 (n + 1)).toNat

end

end A111653.P12169720006880148092

namespace A111653

/-- `A136527(A127739(n+1))` -/
def P12169720006880148092.Spec : Prop :=
  ∀ n, P12169720006880148092.a n = A111653 (n + 1)

end A111653

/-!
# A111654: n appears n-th composite number times.

The programs for A111654, the canonical program `A111654.P16123590351689709113` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111654 has offset 1).

The definition of A111654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111654.P16123590351689709113

`∑[char[∑[n%∏{d}[n, #]]]]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111654

/-- `∑[char[∑[n%∏{d}[n, #]]]]` -/
def P16123590351689709113.Spec : Prop :=
  ∀ n, (P16123590351689709113.a n : ℤ) = A111654 (n + 1)

theorem P16123590351689709113.correct : P16123590351689709113.Spec := by
  intro n
  simp only [A111654, Nat.add_sub_cancel]

end A111654

/-! ## A111654.P14807150404765826028

`comp[∑[(n+2)%∑{d}[n+1, #]]]-n`
-/

namespace A111654.P14807150404765826028
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) % (∑ d ∈ Nat.divisors (f3 n), d)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A111654.P14807150404765826028

namespace A111654

/-- `comp[∑[(n+2)%∑{d}[n+1, #]]]-n` -/
def P14807150404765826028.Spec : Prop :=
  ∀ n, P14807150404765826028.a n = A111654 (n + 1)

end A111654

/-! ## A111654.P7928011376051632675

`∑[char[∑[(n+1)%((n+1)^∑{e}[n+1, #])]]]`
-/

namespace A111654.P7928011376051632675
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % (n + 1) ^ (∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P7928011376051632675

namespace A111654

/-- `∑[char[∑[(n+1)%((n+1)^∑{e}[n+1, #])]]]` -/
def P7928011376051632675.Spec : Prop :=
  ∀ n, (P7928011376051632675.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P17626460429428706398

`fp[A053767(n)]`
-/

namespace A111654.P17626460429428706398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A111654.P17626460429428706398

namespace A111654

/-- `fp[A053767(n)]` -/
def P17626460429428706398.Spec : Prop :=
  ∀ n, (P17626460429428706398.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P6234788710187255721

`∑[char[A101256(n+1)]]`
-/

namespace A111654.P6234788710187255721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101256 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P6234788710187255721

namespace A111654

/-- `∑[char[A101256(n+1)]]` -/
def P6234788710187255721.Spec : Prop :=
  ∀ n, (P6234788710187255721.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P16524006431907187506

`∑[char[A051349(n)-1]]`
-/

namespace A111654.P16524006431907187506
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P16524006431907187506

namespace A111654

/-- `∑[char[A051349(n)-1]]` -/
def P16524006431907187506.Spec : Prop :=
  ∀ n, (P16524006431907187506.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P14945829855008145080

`∑[char[A101203(n)-1]]`
-/

namespace A111654.P14945829855008145080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 n - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P14945829855008145080

namespace A111654

/-- `∑[char[A101203(n)-1]]` -/
def P14945829855008145080.Spec : Prop :=
  ∀ n, (P14945829855008145080.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P1758461550390750082

`∑[char[A175967(n+1)-2]]`
-/

namespace A111654.P1758461550390750082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175967 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P1758461550390750082

namespace A111654

/-- `∑[char[A175967(n+1)-2]]` -/
def P1758461550390750082.Spec : Prop :=
  ∀ n, (P1758461550390750082.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P7950283108920275284

`∑[char[∑[comp[A006530(n+1)]]]]`
-/

namespace A111654.P7950283108920275284
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ (x : ℤ)) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111654.P7950283108920275284

namespace A111654

/-- `∑[char[∑[comp[A006530(n+1)]]]]` -/
def P7950283108920275284.Spec : Prop :=
  ∀ n, (P7950283108920275284.a n : ℤ) = A111654 (n + 1)

end A111654

/-! ## A111654.P4594447207700169232

`A026238(A111655(n+1))`
-/

namespace A111654.P4594447207700169232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (A111655 (n + 1)).toNat

end

end A111654.P4594447207700169232

namespace A111654

/-- `A026238(A111655(n+1))` -/
def P4594447207700169232.Spec : Prop :=
  ∀ n, P4594447207700169232.a n = A111654 (n + 1)

end A111654

/-! ## A111654.P10122550796854087409

`A168255(n+2)-1`
-/

namespace A111654.P10122550796854087409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168255 (n + 2) - 1

end

end A111654.P10122550796854087409

namespace A111654

/-- `A168255(n+2)-1` -/
def P10122550796854087409.Spec : Prop :=
  ∀ n, P10122550796854087409.a n = A111654 (n + 1)

end A111654

/-!
# A111655: n-th composite number appears n-th composite number times.

The programs for A111655, the canonical program `A111655.P15410137681632435708` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111655 has offset 1).

The definition of A111655 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111655.P4530995034540574371

`comp[∑[(n+1)%∏{d}[n, #]]]+1-n`
-/

namespace A111655.P4530995034540574371
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % (∏ d ∈ Nat.divisors (f3 n), d)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1 : ℤ) - (n : ℤ)

end

end A111655.P4530995034540574371

namespace A111655

/-- `comp[∑[(n+1)%∏{d}[n, #]]]+1-n` -/
def P4530995034540574371.Spec : Prop :=
  ∀ n, P4530995034540574371.a n = A111655 (n + 1)

end A111655

/-! ## A111655.P6924989885856932075

`fp[A101203(n)-1]`
-/

namespace A111655.P6924989885856932075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A111655.P6924989885856932075

namespace A111655

/-- `fp[A101203(n)-1]` -/
def P6924989885856932075.Spec : Prop :=
  ∀ n, (P6924989885856932075.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P264066790954382586

`fp[A101256(n+1)]+1`
-/

namespace A111655.P264066790954382586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101256 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A111655.P264066790954382586

namespace A111655

/-- `fp[A101256(n+1)]+1` -/
def P264066790954382586.Spec : Prop :=
  ∀ n, (P264066790954382586.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P1758949084216813472

`filter[row(n)+1, A066247(#)]`
-/

namespace A111655.P1758949084216813472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j) = 1) n)

end

end A111655.P1758949084216813472

namespace A111655

/-- `filter[row(n)+1, A066247(#)]` -/
def P1758949084216813472.Spec : Prop :=
  ∀ n, (P1758949084216813472.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P6869524980514578309

`filter[1+row(n+1), A005171(#)]`
-/

namespace A111655.P6869524980514578309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triRow (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A111655.P6869524980514578309

namespace A111655

/-- `filter[1+row(n+1), A005171(#)]` -/
def P6869524980514578309.Spec : Prop :=
  ∀ n, (P6869524980514578309.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P13150209576409888080

`filter[row(1+n)+1, A049076(#)]`
-/

namespace A111655.P13150209576409888080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (1 + n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049076 (f1 j) = 1) n)

end

end A111655.P13150209576409888080

namespace A111655

/-- `filter[row(1+n)+1, A049076(#)]` -/
def P13150209576409888080.Spec : Prop :=
  ∀ n, (P13150209576409888080.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P3681191673944017594

`row(lt[1, A001222(row(n)+1)])+1`
-/

namespace A111655.P3681191673944017594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.triRow n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) + 1

end

end A111655.P3681191673944017594

namespace A111655

/-- `row(lt[1, A001222(row(n)+1)])+1` -/
def P3681191673944017594.Spec : Prop :=
  ∀ n, (P3681191673944017594.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P792319456463088119

`row(lt[1, A078898(row(n)+1)])+1`
-/

namespace A111655.P792319456463088119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (SequenceMachineLib.triRow n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) + 1

end

end A111655.P792319456463088119

namespace A111655

/-- `row(lt[1, A078898(row(n)+1)])+1` -/
def P792319456463088119.Spec : Prop :=
  ∀ n, (P792319456463088119.a n : ℤ) = A111655 (n + 1)

end A111655

/-! ## A111655.P6885195743127674109

`A018252(∑[char[∑[n%∏{d}[n, #]]]]+1)`
-/

namespace A111655.P6885195743127674109
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (∏ d ∈ Nat.divisors (f4 n), d)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A111655.P6885195743127674109

namespace A111655

/-- `A018252(∑[char[∑[n%∏{d}[n, #]]]]+1)` -/
def P6885195743127674109.Spec : Prop :=
  ∀ n, P6885195743127674109.a n = A111655 (n + 1)

end A111655

/-! ## A111655.P15410137681632435708

`A002808(A111654(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111655

/-- `A002808(A111654(n+1))` -/
def P15410137681632435708.Spec : Prop :=
  ∀ n, P15410137681632435708.a n = A111655 (n + 1)

theorem P15410137681632435708.correct : P15410137681632435708.Spec := by
  intro n
  simp only [A111655, Nat.add_sub_cancel]

end A111655

/-! ## A111655.P1323944640463767349

`A026239(A111656(n+1))`
-/

namespace A111655.P1323944640463767349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A111656 (n + 1)).toNat

end

end A111655.P1323944640463767349

namespace A111655

/-- `A026239(A111656(n+1))` -/
def P1323944640463767349.Spec : Prop :=
  ∀ n, P1323944640463767349.a n = A111655 (n + 1)

end A111655

/-! ## A111655.P2094109959035116839

`A141468(A111654(n+1)+2)`
-/

namespace A111655.P2094109959035116839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A111654 (n + 1) + 2).toNat

end

end A111655.P2094109959035116839

namespace A111655

/-- `A141468(A111654(n+1)+2)` -/
def P2094109959035116839.Spec : Prop :=
  ∀ n, P2094109959035116839.a n = A111655 (n + 1)

end A111655

/-! ## A111655.P4159310704316360709

`filter[A002024(n+1), A066247(#)]`
-/

namespace A111655.P4159310704316360709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A111655.P4159310704316360709

namespace A111655

/-- `filter[A002024(n+1), A066247(#)]` -/
def P4159310704316360709.Spec : Prop :=
  ∀ n, P4159310704316360709.a n = A111655 (n + 1)

end A111655

/-! ## A111655.P2676603936624662502

`filter[A123578(n+1), A066247(#)]`
-/

namespace A111655.P2676603936624662502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A111655.P2676603936624662502

namespace A111655

/-- `filter[A123578(n+1), A066247(#)]` -/
def P2676603936624662502.Spec : Prop :=
  ∀ n, P2676603936624662502.a n = A111655 (n + 1)

end A111655

/-!
# A111656: n-th prime appears n-th composite number times.

The programs for A111656, the canonical program `A111656.P15326911571579690325` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111656 has offset 1).

The definition of A111656 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111656.P16412196778729050489

`A000040(∑[char[∑[n%∏{d}[n, #]]]])`
-/

namespace A111656.P16412196778729050489
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (∏ d ∈ Nat.divisors (f4 n), d)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111656.P16412196778729050489

namespace A111656

/-- `A000040(∑[char[∑[n%∏{d}[n, #]]]])` -/
def P16412196778729050489.Spec : Prop :=
  ∀ n, P16412196778729050489.a n = A111656 (n + 1)

end A111656

/-! ## A111656.P15326911571579690325

`A026239(A111655(1+n))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A111656

/-- `A026239(A111655(1+n))` -/
def P15326911571579690325.Spec : Prop :=
  ∀ n, P15326911571579690325.a n = A111656 (n + 1)

theorem P15326911571579690325.correct : P15326911571579690325.Spec := by
  intro n
  simp only [A111656, Nat.add_sub_cancel]

end A111656

/-! ## A111656.P9243882388220574621

`A008578(A168255(n+2))`
-/

namespace A111656.P9243882388220574621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A168255 (n + 2)).toNat

end

end A111656.P9243882388220574621

namespace A111656

/-- `A008578(A168255(n+2))` -/
def P9243882388220574621.Spec : Prop :=
  ∀ n, P9243882388220574621.a n = A111656 (n + 1)

end A111656

/-! ## A111656.P8815992126116244888

`p?[A026239(A000196(A063657(n+1)))]`
-/

namespace A111656.P8815992126116244888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (A000196 (A063657 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A111656.P8815992126116244888

namespace A111656

/-- `p?[A026239(A000196(A063657(n+1)))]` -/
def P8815992126116244888.Spec : Prop :=
  ∀ n, P8815992126116244888.a n = A111656 (n + 1)

end A111656

/-!
# A111657: n-th composite number appears n-th prime times.

The programs for A111657, the canonical program `A111657.P14274310389912407619` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111657 has offset 1).

The definition of A111657 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111657.P10265763550342938828

`A026239(p?[round(sqrt(2*n))])`
-/

namespace A111657.P10265763550342938828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111657.P10265763550342938828

namespace A111657

/-- `A026239(p?[round(sqrt(2*n))])` -/
def P10265763550342938828.Spec : Prop :=
  ∀ n, P10265763550342938828.a n = A111657 (n + 1)

end A111657

/-! ## A111657.P12453311278906760273

`A236675(p?[round(sqrt(2*n))])`
-/

namespace A111657.P12453311278906760273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236675 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111657.P12453311278906760273

namespace A111657

/-- `A236675(p?[round(sqrt(2*n))])` -/
def P12453311278906760273.Spec : Prop :=
  ∀ n, P12453311278906760273.a n = A111657 (n + 1)

end A111657

/-! ## A111657.P1458868458098495323

`A066260(p?[round(sqrt(2*n+1))])`
-/

namespace A111657.P1458868458098495323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066260 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111657.P1458868458098495323

namespace A111657

/-- `A066260(p?[round(sqrt(2*n+1))])` -/
def P1458868458098495323.Spec : Prop :=
  ∀ n, P1458868458098495323.a n = A111657 (n + 1)

end A111657

/-! ## A111657.P14274310389912407619

`A002808(A083375(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111657

/-- `A002808(A083375(n+1))` -/
def P14274310389912407619.Spec : Prop :=
  ∀ n, P14274310389912407619.a n = A111657 (n + 1)

theorem P14274310389912407619.correct : P14274310389912407619.Spec := by
  intro n
  simp only [A111657, Nat.add_sub_cancel]

end A111657

/-! ## A111657.P13617963356040272786

`A018252(∑[char[A007504(n)]]+1)`
-/

namespace A111657.P13617963356040272786
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A111657.P13617963356040272786

namespace A111657

/-- `A018252(∑[char[A007504(n)]]+1)` -/
def P13617963356040272786.Spec : Prop :=
  ∀ n, P13617963356040272786.a n = A111657 (n + 1)

end A111657

/-! ## A111657.P10297587097574866856

`A206798(A158611(A162988(n+2)))`
-/

namespace A111657.P10297587097574866856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206798 (A158611 (A162988 (n + 2)).toNat).toNat

end

end A111657.P10297587097574866856

namespace A111657

/-- `A206798(A158611(A162988(n+2)))` -/
def P10297587097574866856.Spec : Prop :=
  ∀ n, P10297587097574866856.a n = A111657 (n + 1)

end A111657

/-!
# A111660: a(n) = greatest integer p for which n^p + (n+1)^p > (n+2)^p.

The programs for A111660, there is no canonical definition to state claims against.
-/

/-! ## A111660.P293052788380704714

`floor((n+1)*(atan(n)-1)*sin(1))+1`
-/

namespace A111660.P293052788380704714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * ((Real.arctan (n : ℝ) - 1) * Real.sin (1 : ℝ))⌋ + 1

end

end A111660.P293052788380704714

/-! ## A111660.P13151219116092735524

`floor(n/(log(3)+(n+1)/(log(n+1)+n+1)))`
-/

namespace A111660.P13151219116092735524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / (Real.log (3 : ℝ) + (n + 1 : ℝ) / (Real.log (n + 1 : ℝ) + (n + 1 : ℝ)))⌋

end

end A111660.P13151219116092735524

/-! ## A111660.P7892997408339048370

`ceil(log2(sqrt(A128761(n))))`
-/

namespace A111660.P7892997408339048370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.sqrt (A128761 n : ℝ))⌉

end

end A111660.P7892997408339048370

/-! ## A111660.P8762746253763192203

`round(log(A279890(n+1)))`
-/

namespace A111660.P8762746253763192203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A279890 (n + 1) : ℝ))

end

end A111660.P8762746253763192203

/-! ## A111660.P649142284893054505

`ceil(log(A097133(n)/2))`
-/

namespace A111660.P649142284893054505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((A097133 n : ℚ) / 2 : ℝ)⌉

end

end A111660.P649142284893054505

/-! ## A111660.P6742033245200000026

`round(acot(11)*A172334(n))`
-/

namespace A111660.P6742033245200000026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (11 : ℝ) * (A172334 n : ℝ))

end

end A111660.P6742033245200000026

/-! ## A111660.P5022644593753530806

`round(log(sqrt(A116847(n+1))))`
-/

namespace A111660.P5022644593753530806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (Real.sqrt (A116847 (n + 1) : ℝ)))

end

end A111660.P5022644593753530806

/-! ## A111660.P2245010714820431673

`round(log(sqrt(A079289(2*n))))`
-/

namespace A111660.P2245010714820431673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (Real.sqrt (A079289 (2 * n) : ℝ)))

end

end A111660.P2245010714820431673

/-! ## A111660.P11183547654364646592

`ceil(log(∑[A000032(n)/4]))`
-/

namespace A111660.P11183547654364646592
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 n : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((∑ j ∈ Finset.range (n + 1), f1 j : ℚ) : ℝ)⌉

end

end A111660.P11183547654364646592

/-! ## A111660.P11633295850537380477

`ceil(log(A000045(n+1)/3))+1`
-/

namespace A111660.P11633295850537380477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((A000045 (n + 1) : ℚ) / 3 : ℝ)⌉ + 1

end

end A111660.P11633295850537380477

/-!
# A111661: Expansion of eta(q)^4 * eta(q^2) * eta(q^6)^5 / eta(q^3)^4 in powers of q.

The programs for A111661, the canonical program `A111661.P12974684241340383549` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111661 has offset 1).

The definition of A111661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111661.P12974684241340383549

`∑{d}[n+1, A103440(#)*A154955((n+1)/#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A111661

/-- `∑{d}[n+1, A103440(#)*A154955((n+1)/#)]` -/
def P12974684241340383549.Spec : Prop :=
  ∀ n, P12974684241340383549.a n = A111661 (n + 1)

theorem P12974684241340383549.correct : P12974684241340383549.Spec := by
  intro n
  simp only [A111661, Nat.add_sub_cancel]

end A111661

/-! ## A111661.P17946756564324784674

`A122373(A038502(1+n))*A343785(n+1)`
-/

namespace A111661.P17946756564324784674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122373 (A038502 (1 + n)).toNat * A343785 (n + 1)

end

end A111661.P17946756564324784674

namespace A111661

/-- `A122373(A038502(1+n))*A343785(n+1)` -/
def P17946756564324784674.Spec : Prop :=
  ∀ n, P17946756564324784674.a n = A111661 (n + 1)

end A111661

/-! ## A111661.P14041032165662266935

`A122373(A038502(n+1))/A343785(n+1)`
-/

namespace A111661.P14041032165662266935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122373 (A038502 (n + 1)).toNat : ℚ) / (A343785 (n + 1) : ℚ)

end

end A111661.P14041032165662266935

namespace A111661

/-- `A122373(A038502(n+1))/A343785(n+1)` -/
def P14041032165662266935.Spec : Prop :=
  ∀ n, P14041032165662266935.a n = (A111661 (n + 1) : ℚ)

end A111661

/-! ## A111661.P175169846286616408

`A113261(n+1)*A122373(n+1)/A288143(n+1)`
-/

namespace A111661.P175169846286616408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113261 (n + 1) * A122373 (n + 1) : ℚ) / (A288143 (n + 1) : ℚ)

end

end A111661.P175169846286616408

namespace A111661

/-- `A113261(n+1)*A122373(n+1)/A288143(n+1)` -/
def P175169846286616408.Spec : Prop :=
  ∀ n, P175169846286616408.a n = (A111661 (n + 1) : ℚ)

end A111661

/-! ## A111661.P3773278693518598611

`(A132001(2*(n+1))-A132001(n+1))/4`
-/

namespace A111661.P3773278693518598611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132001 (2 * (n + 1)) - A132001 (n + 1) : ℚ) / 4

end

end A111661.P3773278693518598611

namespace A111661

/-- `(A132001(2*(n+1))-A132001(n+1))/4` -/
def P3773278693518598611.Spec : Prop :=
  ∀ n, P3773278693518598611.a n = (A111661 (n + 1) : ℚ)

end A111661

/-!
# A111662: Expansion of x^2*(1-x)*(x^2+x+1)*(x^6+x^3+1)/((2*x-1)*(2*x^9-x^6+x^3-1)).

The programs for A111662, the canonical program `A111662.P13781946786735290343` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111662 has offset 0).

The definition of A111662 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^2-x^11)/(1-2x-x^3+2x^4+x^6-2x^7-2x^9+4x^10))` (program `A111662.P13781946786735290343`, by `A111662.P13781946786735290343.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111662.P13781946786735290343

`ogf((x^2-x^11)/(1-2x-x^3+2x^4+x^6-2x^7-2x^9+4x^10))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111662

/-- `ogf((x^2-x^11)/(1-2x-x^3+2x^4+x^6-2x^7-2x^9+4x^10))` -/
def P13781946786735290343.Spec : Prop :=
  ∀ n, P13781946786735290343.a n = A111662 n

theorem P13781946786735290343.correct : P13781946786735290343.Spec := by
  intro n
  simp only [A111662]

end A111662

/-! ## A111662.P3402453236371681965

`or(2*a(n-1), A259287((6*n+11)²))` with `a(0)=0`
-/

namespace A111662.P3402453236371681965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor (2 * a (n - 1)) (A259287 ((6 * n + 11) ^ 2))

end

end A111662.P3402453236371681965

namespace A111662

/-- `or(2*a(n-1), A259287((6*n+11)²))` -/
def P3402453236371681965.Spec : Prop :=
  ∀ n, P3402453236371681965.a n = A111662 n

end A111662

/-! ## A111662.P3746073333536938076

`floor(A263941(2^n)/16)`
-/

namespace A111662.P3746073333536938076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A263941 (2 ^ n) : ℚ) / 16⌋

end

end A111662.P3746073333536938076

namespace A111662

/-- `floor(A263941(2^n)/16)` -/
def P3746073333536938076.Spec : Prop :=
  ∀ n, P3746073333536938076.a n = A111662 n

end A111662

/-! ## A111662.P12770698136178764837

`A002265(round(9*2^(n-3)))`
-/

namespace A111662.P12770698136178764837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (SequenceMachineLib.roundAway (9 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ))).toNat

end

end A111662.P12770698136178764837

namespace A111662

/-- `A002265(round(9*2^(n-3)))` -/
def P12770698136178764837.Spec : Prop :=
  ∀ n, P12770698136178764837.a n = A111662 n

end A111662

/-! ## A111662.P8872850420807235248

`A057360(∑[ceil(3*2^(n-3))])`
-/

namespace A111662.P8872850420807235248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057360 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111662.P8872850420807235248

namespace A111662

/-- `A057360(∑[ceil(3*2^(n-3))])` -/
def P8872850420807235248.Spec : Prop :=
  ∀ n, P8872850420807235248.a n = A111662 n

end A111662

/-!
# A111663: Expansion of (-1+x^3+x^6+x^9)/((1-x)*(2*x-1)*(x^2+1)*(x^2+x+1)*(x^4-x^2+1)).

The programs for A111663, the canonical program `A111663.P17577301047049417783` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111663 has offset 0).

The definition of A111663 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^3-x^6-x^9)/(1-2x-x^3+2x^4+x^6-2x^7-x^9+2x^10))` (program `A111663.P17577301047049417783`, by `A111663.P17577301047049417783.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111663.P17577301047049417783

`ogf((1-x^3-x^6-x^9)/(1-2x-x^3+2x^4+x^6-2x^7-x^9+2x^10))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111663

/-- `ogf((1-x^3-x^6-x^9)/(1-2x-x^3+2x^4+x^6-2x^7-x^9+2x^10))` -/
def P17577301047049417783.Spec : Prop :=
  ∀ n, P17577301047049417783.a n = A111663 n

theorem P17577301047049417783.correct : P17577301047049417783.Spec := by
  intro n
  simp only [A111663]

end A111663

/-! ## A111663.P9234592161006137470

`2*a(n-1)-A307432(A252228(n+1))` with `a(0)=1`
-/

namespace A111663.P9234592161006137470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - A307432 (A252228 (n + 1)).toNat

end

end A111663.P9234592161006137470

namespace A111663

/-- `2*a(n-1)-A307432(A252228(n+1))` -/
def P9234592161006137470.Spec : Prop :=
  ∀ n, P9234592161006137470.a n = A111663 n

end A111663

/-! ## A111663.P13624425652759304616

`2*A216345(A156253(a(n-1)))` with `a(0)=1`
-/

namespace A111663.P13624425652759304616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A216345 (A156253 (a (n - 1)).toNat).toNat

end

end A111663.P13624425652759304616

namespace A111663

/-- `2*A216345(A156253(a(n-1)))` -/
def P13624425652759304616.Spec : Prop :=
  ∀ n, P13624425652759304616.a n = A111663 n

end A111663

/-! ## A111663.P5169104871593904016

`A005843(a(n-1)-A277145(n))` with `a(0)=1`
-/

namespace A111663.P5169104871593904016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005843 (a (n - 1) - A277145 n).toNat

end

end A111663.P5169104871593904016

namespace A111663

/-- `A005843(a(n-1)-A277145(n))` -/
def P5169104871593904016.Spec : Prop :=
  ∀ n, P5169104871593904016.a n = A111663 n

end A111663

/-! ## A111663.P17840592834972016253

`2*(a(n-1)-A047999(A181262(n+1)))` with `a(0)=1`
-/

namespace A111663.P17840592834972016253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - A047999 (A181262 (n + 1)).toNat)

end

end A111663.P17840592834972016253

namespace A111663

/-- `2*(a(n-1)-A047999(A181262(n+1)))` -/
def P17840592834972016253.Spec : Prop :=
  ∀ n, P17840592834972016253.a n = A111663 n

end A111663

/-!
# A111665: Expansion of (-1+x+2*x^2+5*x^4+3*x^3) / ((x-1)*(x+1)*(x^2-3*x+1)*(1+x^2)).

The programs for A111665, the canonical program `A111665.P172075235541087481` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111665 has offset 0).

The definition of A111665 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-2x^2-3x^3-5x^4)/(1-3x+x^2-x^4+3x^5-x^6))` (program `A111665.P172075235541087481`, by `A111665.P172075235541087481.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111665.P172075235541087481

`ogf((1-x-2x^2-3x^3-5x^4)/(1-3x+x^2-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111665

/-- `ogf((1-x-2x^2-3x^3-5x^4)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P172075235541087481.Spec : Prop :=
  ∀ n, P172075235541087481.a n = A111665 n

theorem P172075235541087481.correct : P172075235541087481.Spec := by
  intro n
  simp only [A111665]

end A111665

/-! ## A111665.P10377472237506046142

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=10`
-/

namespace A111665.P10377472237506046142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 10] fun n a =>
  3 * a (n - 1) - a (n - 2) + a (n - 4) - 3 * a (n - 5) + a (n - 6)

end

end A111665.P10377472237506046142

namespace A111665

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P10377472237506046142.Spec : Prop :=
  ∀ n, P10377472237506046142.a n = A111665 n

/-- Found by the tactic `generating_function`. -/
theorem P10377472237506046142.correct : P10377472237506046142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111665, Nat.add_sub_cancel, A111665.P10377472237506046142.a, A111665.P172075235541087481.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A111665

/-! ## A111665.P4306219229231531267

`a(n-1)-or(3, a(n-2)+1-2*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A111665.P4306219229231531267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - Int.lor 3 (a (n - 2) + (1 - 2 * a (n - 1)))

end

end A111665.P4306219229231531267

namespace A111665

/-- `a(n-1)-or(3, a(n-2)+1-2*a(n-1))` -/
def P4306219229231531267.Spec : Prop :=
  ∀ n, P4306219229231531267.a n = A111665 n

end A111665

/-! ## A111665.P17565076830660226292

`a(n-1)-or(3, 1-(2*a(n-1)-a(n-2)))` with `a(0)=1, a(1)=2`
-/

namespace A111665.P17565076830660226292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - Int.lor 3 (1 - (2 * a (n - 1) - a (n - 2)))

end

end A111665.P17565076830660226292

namespace A111665

/-- `a(n-1)-or(3, 1-(2*a(n-1)-a(n-2)))` -/
def P17565076830660226292.Spec : Prop :=
  ∀ n, P17565076830660226292.a n = A111665 n

end A111665

/-! ## A111665.P8231674070722009608

`a(n-1)-or(3, 1-(a(n-1)+a(n-1)-a(n-2)))` with `a(0)=1, a(1)=2`
-/

namespace A111665.P8231674070722009608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - Int.lor 3 (1 - (a (n - 1) + (a (n - 1) - a (n - 2))))

end

end A111665.P8231674070722009608

namespace A111665

/-- `a(n-1)-or(3, 1-(a(n-1)+a(n-1)-a(n-2)))` -/
def P8231674070722009608.Spec : Prop :=
  ∀ n, P8231674070722009608.a n = A111665 n

end A111665

/-! ## A111665.P6076578917150093983

`∑[A109786(n)]`
-/

namespace A111665.P6076578917150093983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109786 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111665.P6076578917150093983

namespace A111665

/-- `∑[A109786(n)]` -/
def P6076578917150093983.Spec : Prop :=
  ∀ n, P6076578917150093983.a n = A111665 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6076578917150093983.correct : P6076578917150093983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111665, Nat.add_sub_cancel, A111665.P6076578917150093983.f1, A111665.P6076578917150093983.a, A111665.P172075235541087481.a, A109786, A109786.P705998335195508390.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, -2, -3, -5] [1, -3, 1, 0, -1, 3, -1] [1] [1, -3, 1, 0, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, -2, -3, -5] [1, -2, -1, -1, -2, 1] [1] [1, -2, -1, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111665

/-!
# A111666: Expansion of (-2+3*x+3*x^2+4*x^3+3*x^4-5*x^5)/((x-1)*(x+1)*(1+x^2)*(x^2-3*x+1)).

The programs for A111666, the canonical program `A111666.P7202154606411427687` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111666 has offset 0).

The definition of A111666 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-3x-3x^2-4x^3-3x^4+5x^5)/(1-3x+x^2-x^4+3x^5-x^6))` (program `A111666.P7202154606411427687`, by `A111666.P7202154606411427687.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111666.P7202154606411427687

`ogf((2-3x-3x^2-4x^3-3x^4+5x^5)/(1-3x+x^2-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111666

/-- `ogf((2-3x-3x^2-4x^3-3x^4+5x^5)/(1-3x+x^2-x^4+3x^5-x^6))` -/
def P7202154606411427687.Spec : Prop :=
  ∀ n, P7202154606411427687.a n = A111666 n

theorem P7202154606411427687.correct : P7202154606411427687.Spec := by
  intro n
  simp only [A111666]

end A111666

/-! ## A111666.P5647743579181278928

`3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=5, a(4)=10, a(5)=27`
-/

namespace A111666.P5647743579181278928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 4, 5, 10, 27] fun n a =>
  3 * a (n - 1) - a (n - 2) + a (n - 4) - 3 * a (n - 5) + a (n - 6)

end

end A111666.P5647743579181278928

namespace A111666

/-- `3*a(n-1)-a(n-2)+a(n-4)-3*a(n-5)+a(n-6)` -/
def P5647743579181278928.Spec : Prop :=
  ∀ n, P5647743579181278928.a n = A111666 n

/-- Found by the tactic `generating_function`. -/
theorem P5647743579181278928.correct : P5647743579181278928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111666, Nat.add_sub_cancel, A111666.P5647743579181278928.a, A111666.P7202154606411427687.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A111666

/-! ## A111666.P9205706064956223614

`A109786(n)+∑[A109786(n+1)]`
-/

namespace A111666.P9205706064956223614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109786 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111666.P9205706064956223614

namespace A111666

/-- `A109786(n)+∑[A109786(n+1)]` -/
def P9205706064956223614.Spec : Prop :=
  ∀ n, P9205706064956223614.a n = A111666 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9205706064956223614.correct : P9205706064956223614.Spec := by
  sequence_tactic Tactics.window7_closers_references [A111666] [A111666.P9205706064956223614.f1, A111666.P9205706064956223614.a, A111666.P7202154606411427687.a] [A109786, A109786.P705998335195508390.a]

end A111666

/-! ## A111666.P8859374504265836643

`A046530(A357964(n))+n+1`
-/

namespace A111666.P8859374504265836643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046530 (A357964 n).toNat + (n + 1 : ℤ)

end

end A111666.P8859374504265836643

namespace A111666

/-- `A046530(A357964(n))+n+1` -/
def P8859374504265836643.Spec : Prop :=
  ∀ n, P8859374504265836643.a n = A111666 n

end A111666

/-!
# A111667: Abundance of admirable numbers.

The programs for A111667, there is no canonical definition to state claims against.
-/

/-! ## A111667.P5907836083457429023

`2*A111646(1+n)`
-/

namespace A111667.P5907836083457429023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111646 (1 + n)

end

end A111667.P5907836083457429023

/-! ## A111667.P10059561033656476471

`A111646(n+1)+A111646(n+1)`
-/

namespace A111667.P10059561033656476471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111646 (n + 1) + A111646 (n + 1)

end

end A111667.P10059561033656476471

/-! ## A111667.P4987674314920018695

`A004277(A111646(1+n))`
-/

namespace A111667.P4987674314920018695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A111646 (1 + n)).toNat

end

end A111667.P4987674314920018695

/-! ## A111667.P1213777084113423691

`A004273(1+A111646(n+1))-1`
-/

namespace A111667.P1213777084113423691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (1 + A111646 (n + 1)).toNat - 1

end

end A111667.P1213777084113423691

/-! ## A111667.P3756340835460590969

`abs(A033879(A111592(n+1)))`
-/

namespace A111667.P3756340835460590969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A033879 (A111592 (n + 1)).toNat|

end

end A111667.P3756340835460590969

/-! ## A111667.P10721544931277998353

`A033880(A111592(1+n))`
-/

namespace A111667.P10721544931277998353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033880 (A111592 (1 + n)).toNat

end

end A111667.P10721544931277998353

/-!
# A111668: Primes p such that p-1 has a prime factor > sqrt(p-1).

The programs for A111668, there is no canonical definition to state claims against.
-/

/-! ## A111668.P14573357024810874890

`p?[A064052(n+1)+1]`
-/

namespace A111668.P14573357024810874890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064052 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A111668.P14573357024810874890

/-! ## A111668.P6884957904753583940

`record[A166333(A064052(1+n))]`
-/

namespace A111668.P6884957904753583940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (A064052 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111668.P6884957904753583940

/-! ## A111668.P16282401884680560265

`record[A006530(A064052(1+n)+1)]`
-/

namespace A111668.P16282401884680560265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A064052 (1 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111668.P16282401884680560265

/-! ## A111668.P9606115051283886451

`record[A014963(A064052(n+1)+1)]`
-/

namespace A111668.P9606115051283886451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A064052 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111668.P9606115051283886451

/-! ## A111668.P14212649675475348599

`record[A020639(A064052(n+1)+1)]`
-/

namespace A111668.P14212649675475348599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A064052 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111668.P14212649675475348599

/-! ## A111668.P4548111292856160548

`∪[A074268(n+1), A259560(n+1)]`
-/

namespace A111668.P4548111292856160548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A111668.P4548111292856160548

/-! ## A111668.P16276958458112641640

`∪[A258435(n+1), A259560(n+1)]`
-/

namespace A111668.P16276958458112641640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A111668.P16276958458112641640

/-! ## A111668.P16418537929643924071

`∩[A000040(n+1), A064052(n+1)+1]`
-/

namespace A111668.P16418537929643924071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064052 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111668.P16418537929643924071

/-! ## A111668.P10765496941064983289

`p?[(n+2)*(A008683(A354933(n+1))+2)]`
-/

namespace A111668.P10765496941064983289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (A008683 (A354933 (n + 1)).toNat + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A111668.P10765496941064983289

/-! ## A111668.P14703364313684954523

`p?[record[(n+1)%A006530(A000010(n+1))²]]`
-/

namespace A111668.P14703364313684954523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A006530 (A000010 (n + 1)).toNat ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A111668.P14703364313684954523

/-!
# A111669: Triangle read by rows, based on a simple Fibonacci recursion rule.

The programs for A111669, the canonical program `A111669.P10314058228425217213` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111669 has offset 0).

The definition of A111669 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111669.P10314058228425217213

`T(n-1,k-1)+A000045(col(n)+1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111669

/-- `T(n-1,k-1)+A000045(col(n)+1)*T(n-1,k)` -/
def P10314058228425217213.Spec : Prop :=
  ∀ n, P10314058228425217213.a n = A111669 n

theorem P10314058228425217213.correct : P10314058228425217213.Spec := by
  intro n
  simp only [A111669]

end A111669

/-! ## A111669.P16319488119796416247

`A000045(col(n+1))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A111669.P16319488119796416247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000045 (SequenceMachineLib.triCol (n + 1)) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A111669.P16319488119796416247

namespace A111669

/-- `A000045(col(n+1))*T(n-1,k)+T(n-1,k-1)` -/
def P16319488119796416247.Spec : Prop :=
  ∀ n, P16319488119796416247.a n = A111669 n

end A111669

/-! ## A111669.P13497952866614232656

`A137596(n)+A089311(A094544(n))`
-/

namespace A111669.P13497952866614232656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137596 n + A089311 (A094544 n).toNat

end

end A111669.P13497952866614232656

namespace A111669

/-- `A137596(n)+A089311(A094544(n))` -/
def P13497952866614232656.Spec : Prop :=
  ∀ n, P13497952866614232656.a n = A111669 n

end A111669

/-! ## A111669.P6844271959782681770

`A137596(n)+A025469(A163661(n))`
-/

namespace A111669.P6844271959782681770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137596 n + A025469 (A163661 n).toNat

end

end A111669.P6844271959782681770

namespace A111669

/-- `A137596(n)+A025469(A163661(n))` -/
def P6844271959782681770.Spec : Prop :=
  ∀ n, P6844271959782681770.a n = A111669 n

end A111669

/-! ## A111669.P10210926500442353494

`A151795(A060475(n))+A137596(n)`
-/

namespace A111669.P10210926500442353494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151795 (A060475 n).toNat + A137596 n

end

end A111669.P10210926500442353494

namespace A111669

/-- `A151795(A060475(n))+A137596(n)` -/
def P10210926500442353494.Spec : Prop :=
  ∀ n, P10210926500442353494.a n = A111669 n

end A111669

/-!
# A111670: Array T(n,k) read by antidiagonals: the k-th column contains the first column of the k-th power of A039755.

The programs for A111670, there is no canonical definition to state claims against.
-/

/-! ## A111670.P1026351266005116550

`A174480(n+1)+A163351(A102480(n))`
-/

namespace A111670.P1026351266005116550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174480 (n + 1) + A163351 (A102480 n).toNat

end

end A111670.P1026351266005116550

/-! ## A111670.P14808744967609047232

`A113006(A174480(n+1))`
-/

namespace A111670.P14808744967609047232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113006 (A174480 (n + 1)).toNat

end

end A111670.P14808744967609047232

/-! ## A111670.P5840457580151491529

`A096115(A008277(n+1))`
-/

namespace A111670.P5840457580151491529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096115 (A008277 (n + 1)).toNat

end

end A111670.P5840457580151491529

/-!
# A111671: Smallest prime p > 3 such that p-1 has a prime factor > (p-1)^(n/(n+1)).

The programs for A111671, there is no canonical definition to state claims against.
-/

/-! ## A111671.P2321149601296258318

`A350696(n+2)+2*A198633(n)`
-/

namespace A111671.P2321149601296258318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350696 (n + 2) + 2 * A198633 n

end

end A111671.P2321149601296258318

/-! ## A111671.P10002469014952028926

`A005385(∑[A211395(n)]+1)`
-/

namespace A111671.P10002469014952028926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211395 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A111671.P10002469014952028926

/-! ## A111671.P12700776972263159130

`A027844(A367966(n+1))`
-/

namespace A111671.P12700776972263159130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027844 (A367966 (n + 1)).toNat

end

end A111671.P12700776972263159130

/-! ## A111671.P6204508408153649123

`A033299(A020737(n))`
-/

namespace A111671.P6204508408153649123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033299 (A020737 n).toNat

end

end A111671.P6204508408153649123

/-!
# A111672: Array T(n,k) = A153277(n-1,k) = A144150(n,k-1) read by downwards antidiagonals.

The programs for A111672, there is no canonical definition to state claims against.
-/

/-! ## A111672.P10247712426889707515

`A144150(C(col(n)+1+row(n)-col(n)+1, 2)+col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A111672.P10247712426889707515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144150 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1).toNat 2 + (SequenceMachineLib.triCol n + 1))

end

end A111672.P10247712426889707515

/-! ## A111672.P15339702326520891657

`A153277(C(row(n)-col(n)+col(n)+1-1, 2)+col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A111672.P15339702326520891657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153277 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))

end

end A111672.P15339702326520891657

/-! ## A111672.P5019450115742543241

`A144150(comp[∑[n]])`
-/

namespace A111672.P5019450115742543241
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144150 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A111672.P5019450115742543241

/-! ## A111672.P12844285588389507709

`A055570(A083064(n))`
-/

namespace A111672.P12844285588389507709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A083064 n).toNat

end

end A111672.P12844285588389507709

/-! ## A111672.P9534040658875278113

`A401834(A128198(n))`
-/

namespace A111672.P9534040658875278113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401834 (A128198 n).toNat

end

end A111672.P9534040658875278113

/-!
# A111673: Triangle, generated from A111579.

The programs for A111673, there is no canonical definition to state claims against.
-/

/-! ## A111673.P169893310559136227

`A241579(A083920(n)%A008277(n+1))`
-/

namespace A111673.P169893310559136227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241579 (Int.tmod (A083920 n) (A008277 (n + 1))).toNat

end

end A111673.P169893310559136227

/-! ## A111673.P9555284709190053806

`A241579(A083920(n*Δ[A083920(n)]))`
-/

namespace A111673.P9555284709190053806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241579 (A083920 ((n : ℤ) * (f1 (n + 1) - f1 n)).toNat).toNat

end

end A111673.P9555284709190053806

/-! ## A111673.P11804293358914440950

`A241579(n-row(n))`
-/

namespace A111673.P11804293358914440950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241579 (n - SequenceMachineLib.triRow n)

end

end A111673.P11804293358914440950

/-! ## A111673.P16141676088006124276

`A241578(A056943(n+1))`
-/

namespace A111673.P16141676088006124276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241578 (A056943 (n + 1)).toNat

end

end A111673.P16141676088006124276

/-! ## A111673.P1429563431555669640

`A135393(A008550(n))`
-/

namespace A111673.P1429563431555669640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135393 (A008550 n).toNat

end

end A111673.P1429563431555669640

/-!
# A111674: a(1) = 1; for n>1, a(n) = least multiple of a(n-1) such that the termwise concatenation of a(n), a(n-1),...a(2), a(1) is prime.

The programs for A111674, there is no canonical definition to state claims against.
-/

/-! ## A111674.P1312481087478766634

`A000265(∏[A127480(n+1)+1])`
-/

namespace A111674.P1312481087478766634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127480 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111674.P1312481087478766634

/-! ## A111674.P17093368353254670540

`A038572(∏[A127480(n+1)+1])`
-/

namespace A111674.P17093368353254670540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127480 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111674.P17093368353254670540

/-!
# A111680: Leading diagonal of array in A111679.

The programs for A111680, there is no canonical definition to state claims against.
-/

/-! ## A111680.P9010058340605719911

`A111679(∑[1+n])`
-/

namespace A111680.P9010058340605719911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111679 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111680.P9010058340605719911

/-!
# A111681: First column of array in A111679.

The programs for A111681, there is no canonical definition to state claims against.
-/

/-! ## A111681.P3572625872253522854

`A111679(∑[n]+1)`
-/

namespace A111681.P3572625872253522854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111679 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A111681.P3572625872253522854

/-!
# A111683: n^k - n! where n^k > n! >= n^(k-1).

The programs for A111683, the canonical program `A111683.P18196602490511806731` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111683 has offset 2).

The definition of A111683 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111683.P18196602490511806731

`(n+2)^(1+floor(log((n+2)!)/log(n+2)))-(n+2)!`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111683

/-- `(n+2)^(1+floor(log((n+2)!)/log(n+2)))-(n+2)!` -/
def P18196602490511806731.Spec : Prop :=
  ∀ n, P18196602490511806731.a n = (A111683 (n + 2) : ℚ)

end A111683

/-! ## A111683.P6384878635525173336

`(n+2)^A060151(n+2)-A000142(n+2)`
-/

namespace A111683.P6384878635525173336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ (A060151 (n + 2) : ℤ) - (A000142 (n + 2) : ℚ)

end

end A111683.P6384878635525173336

namespace A111683

/-- `(n+2)^A060151(n+2)-A000142(n+2)` -/
def P6384878635525173336.Spec : Prop :=
  ∀ n, P6384878635525173336.a n = (A111683 (n + 2) : ℚ)

end A111683

/-! ## A111683.P13091720974997319701

`(n+2)*(A074182(n+2)-(n+1)!)`
-/

namespace A111683.P13091720974997319701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (A074182 (n + 2) - (Nat.factorial (n + 1) : ℤ))

end

end A111683.P13091720974997319701

namespace A111683

/-- `(n+2)*(A074182(n+2)-(n+1)!)` -/
def P13091720974997319701.Spec : Prop :=
  ∀ n, P13091720974997319701.a n = A111683 (n + 2)

end A111683

/-!
# A111684: Least k such that the product of n consecutive integers beginning with k exceeds n^n.

The programs for A111684, there is no canonical definition to state claims against.
-/

/-! ## A111684.P14320672852806988774

`ceil(13*(n+2)/24)`
-/

namespace A111684.P14320672852806988774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈13 * ((n + 2 : ℚ) / 24)⌉

end

end A111684.P14320672852806988774

/-! ## A111684.P15260420843695297582

`round((n+1)*atan(35)-n)`
-/

namespace A111684.P15260420843695297582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) * Real.arctan (35 : ℝ) - (n : ℝ))

end

end A111684.P15260420843695297582

/-! ## A111684.P3274296472585203844

`round((n+1)*acot(acot(35))-n)`
-/

namespace A111684.P3274296472585203844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) * SequenceMachineLib.acot (SequenceMachineLib.acot (35 : ℝ)) - (n : ℝ))

end

end A111684.P3274296472585203844

/-! ## A111684.P7242486544388727621

`floor(log2(A017824(n+8)))`
-/

namespace A111684.P7242486544388727621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A017824 (n + 8)).toNat

end

end A111684.P7242486544388727621

/-! ## A111684.P14133534883349205555

`floor(A312896(n)/8)+2`
-/

namespace A111684.P14133534883349205555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A312896 n : ℚ) / 8⌋ + 2

end

end A111684.P14133534883349205555

/-! ## A111684.P18319970384295655212

`fp[A329827(n+1)-1]+1`
-/

namespace A111684.P18319970384295655212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329827 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A111684.P18319970384295655212

/-! ## A111684.P10216167895785754450

`round(lt[1/A020639(n+1), (n+1)%13]/2)+1`
-/

namespace A111684.P10216167895785754450
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A020639 (n + 1) : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 13

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n : ℚ) / 2) + 1

end

end A111684.P10216167895785754450

/-! ## A111684.P3968992219825561169

`A008620(A000202(n+2))`
-/

namespace A111684.P3968992219825561169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A000202 (n + 2)).toNat

end

end A111684.P3968992219825561169

/-! ## A111684.P5442463802119051499

`A008619(A113763(n+2))`
-/

namespace A111684.P5442463802119051499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A113763 (n + 2)).toNat

end

end A111684.P5442463802119051499

/-!
# A111685: n + n(n+1) + n(n+1)(n+2) + ..., with n terms.

The programs for A111685, there is no canonical definition to state claims against.
-/

/-! ## A111685.P4811677602006724889

`∑[abs(Δ[A123680(n)])]`
-/

namespace A111685.P4811677602006724889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123680 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111685.P4811677602006724889

/-! ## A111685.P13168055897088433441

`A123680(1+n)-1`
-/

namespace A111685.P13168055897088433441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123680 (1 + n) - 1

end

end A111685.P13168055897088433441

/-! ## A111685.P1989580213567159332

`∑[Δ[A123680(n)]%A203473(n+1)]`
-/

namespace A111685.P1989580213567159332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123680 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A203473 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111685.P1989580213567159332

/-! ## A111685.P17204009565510272956

`A211370(A001844(n))/A000142(n)`
-/

namespace A111685.P17204009565510272956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211370 (A001844 n).toNat : ℚ) / (A000142 n : ℚ)

end

end A111685.P17204009565510272956

/-! ## A111685.P6620782974591383860

`(A374574(n+1)-A010050(n+1))/A000142(n)`
-/

namespace A111685.P6620782974591383860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A374574 (n + 1) - A010050 (n + 1) : ℚ) / (A000142 n : ℚ)

end

end A111685.P6620782974591383860

/-!
# A111686: (n+1) + (n+1)(n+2) + ..., with n terms.

The programs for A111686, there is no canonical definition to state claims against.
-/

/-! ## A111686.P18194292185158059718

`∑[abs(Δ[A109398(n)])]`
-/

namespace A111686.P18194292185158059718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109398 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111686.P18194292185158059718

/-! ## A111686.P16409102312597876214

`A109398(1+n)-1`
-/

namespace A111686.P16409102312597876214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109398 (1 + n) - 1

end

end A111686.P16409102312597876214

/-! ## A111686.P2496541278499233418

`record[Δ[A109398(A025581(n))]]`
-/

namespace A111686.P2496541278499233418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109398 (A025581 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111686.P2496541278499233418

/-! ## A111686.P2375599766546802352

`record[A109398(A008616(n))-1]`
-/

namespace A111686.P2375599766546802352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109398 (A008616 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111686.P2375599766546802352

/-! ## A111686.P5405609968225272644

`Δ[A022983(n)+∑[A109398(n)]]`
-/

namespace A111686.P5405609968225272644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109398 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022983 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111686.P5405609968225272644

/-!
# A111687: Comprimorial(n): the product of the first n primes and the first n composite numbers.

The programs for A111687, there is no canonical definition to state claims against.
-/

/-! ## A111687.P7076811279514179363

`A002110(n+1)*A036691(n+1)`
-/

namespace A111687.P7076811279514179363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) * A036691 (n + 1)

end

end A111687.P7076811279514179363

/-! ## A111687.P9484137740245122059

`∏[A067563(n+1)]`
-/

namespace A111687.P9484137740245122059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A111687.P9484137740245122059

/-! ## A111687.P17513530846495281491

`A093458(2*(n+1))`
-/

namespace A111687.P17513530846495281491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093458 (2 * (n + 1))

end

end A111687.P17513530846495281491

/-! ## A111687.P17756720346652485059

`∏[A331999(n+1)/(n+1)]`
-/

namespace A111687.P17756720346652485059
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331999 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A111687.P17756720346652485059

/-! ## A111687.P11920693456864654502

`∏[(lt[1, ∑{e}[n+3, #]]+3)*A000040(n+1)]`
-/

namespace A111687.P11920693456864654502
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < f3 j) n + 3 : ℤ) * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A111687.P11920693456864654502

/-!
# A111688: Primes and composite numbers alternately in increasing order.

The programs for A111688, the canonical program `A111688.P14076338886946641188` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111688 has offset 1).

The definition of A111688 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111688.P3517421005251612142

`p?[or(1, n)]-floor(cos(2)^n)`
-/

namespace A111688.P3517421005251612142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - ⌊Real.cos (2 : ℝ) ^ n⌋

end

end A111688.P3517421005251612142

namespace A111688

/-- `p?[or(1, n)]-floor(cos(2)^n)` -/
def P3517421005251612142.Spec : Prop :=
  ∀ n, P3517421005251612142.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P6256011760487927239

`p?[or(1, n)]-floor(tan(3)^n)`
-/

namespace A111688.P6256011760487927239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - ⌊Real.tan (3 : ℝ) ^ n⌋

end

end A111688.P6256011760487927239

namespace A111688

/-- `p?[or(1, n)]-floor(tan(3)^n)` -/
def P6256011760487927239.Spec : Prop :=
  ∀ n, P6256011760487927239.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P11125473617571189360

`p?[or(1, n)]-floor(cot(2)^n)`
-/

namespace A111688.P11125473617571189360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - ⌊Real.cot (2 : ℝ) ^ n⌋

end

end A111688.P11125473617571189360

namespace A111688

/-- `p?[or(1, n)]-floor(cot(2)^n)` -/
def P11125473617571189360.Spec : Prop :=
  ∀ n, P11125473617571189360.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P10030965128302741725

`∑[A211005(n+1)]+1`
-/

namespace A111688.P10030965128302741725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111688.P10030965128302741725

namespace A111688

/-- `∑[A211005(n+1)]+1` -/
def P10030965128302741725.Spec : Prop :=
  ∀ n, P10030965128302741725.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P11253566960661927472

`∑[runs[A005171(n+1)]]+1`
-/

namespace A111688.P11253566960661927472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111688.P11253566960661927472

namespace A111688

/-- `∑[runs[A005171(n+1)]]+1` -/
def P11253566960661927472.Spec : Prop :=
  ∀ n, (P11253566960661927472.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P17470134058365544213

`∑[runs[A010051(n+1)]]+1`
-/

namespace A111688.P17470134058365544213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111688.P17470134058365544213

namespace A111688

/-- `∑[runs[A010051(n+1)]]+1` -/
def P17470134058365544213.Spec : Prop :=
  ∀ n, (P17470134058365544213.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P14076338886946641188

`A093515(A065475(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A111688

/-- `A093515(A065475(n+1))` -/
def P14076338886946641188.Spec : Prop :=
  ∀ n, P14076338886946641188.a n = A111688 (n + 1)

theorem P14076338886946641188.correct : P14076338886946641188.Spec := by
  intro n
  simp only [A111688, Nat.add_sub_cancel]

end A111688

/-! ## A111688.P10193892439899907930

`A093515(n+2)-A010051(2*(n+1))`
-/

namespace A111688.P10193892439899907930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 2) - A010051 (2 * (n + 1))

end

end A111688.P10193892439899907930

namespace A111688

/-- `A093515(n+2)-A010051(2*(n+1))` -/
def P10193892439899907930.Spec : Prop :=
  ∀ n, P10193892439899907930.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P3531506101481394782

`∩[A083792(n+1), A093515(n+1)]`
-/

namespace A111688.P3531506101481394782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083792 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111688.P3531506101481394782

namespace A111688

/-- `∩[A083792(n+1), A093515(n+1)]` -/
def P3531506101481394782.Spec : Prop :=
  ∀ n, (P3531506101481394782.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P1903783986143098999

`∩[A047263(n+1), A093515(n+1)]`
-/

namespace A111688.P1903783986143098999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047263 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111688.P1903783986143098999

namespace A111688

/-- `∩[A047263(n+1), A093515(n+1)]` -/
def P1903783986143098999.Spec : Prop :=
  ∀ n, (P1903783986143098999.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P13177201719917462179

`∩[A083794(n+1), A093515(n+1)]`
-/

namespace A111688.P13177201719917462179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111688.P13177201719917462179

namespace A111688

/-- `∩[A083794(n+1), A093515(n+1)]` -/
def P13177201719917462179.Spec : Prop :=
  ∀ n, (P13177201719917462179.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P8615227258489754183

`∩[A093515(n+1), A183301(n+1)]`
-/

namespace A111688.P8615227258489754183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111688.P8615227258489754183

namespace A111688

/-- `∩[A093515(n+1), A183301(n+1)]` -/
def P8615227258489754183.Spec : Prop :=
  ∀ n, (P8615227258489754183.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P6164250811159170734

`∩[A093515(n+1), A376919(n)]`
-/

namespace A111688.P6164250811159170734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376919 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111688.P6164250811159170734

namespace A111688

/-- `∩[A093515(n+1), A376919(n)]` -/
def P6164250811159170734.Spec : Prop :=
  ∀ n, (P6164250811159170734.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P5168738094706448773

`∑[runs[C(2, A003415(n))]]`
-/

namespace A111688.P5168738094706448773
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A003415 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111688.P5168738094706448773

namespace A111688

/-- `∑[runs[C(2, A003415(n))]]` -/
def P5168738094706448773.Spec : Prop :=
  ∀ n, (P5168738094706448773.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P3434615833842886811

`fp[A069754(n+1)]+1`
-/

namespace A111688.P3434615833842886811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069754 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A111688.P3434615833842886811

namespace A111688

/-- `fp[A069754(n+1)]+1` -/
def P3434615833842886811.Spec : Prop :=
  ∀ n, (P3434615833842886811.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P17470288727817939050

`∑[runs[(1-A105700(n))²]]`
-/

namespace A111688.P17470288727817939050
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A105700 n) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111688.P17470288727817939050

namespace A111688

/-- `∑[runs[(1-A105700(n))²]]` -/
def P17470288727817939050.Spec : Prop :=
  ∀ n, (P17470288727817939050.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P9351679534455612144

`∑[runs[A061007(n+1)]]+1`
-/

namespace A111688.P9351679534455612144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061007 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111688.P9351679534455612144

namespace A111688

/-- `∑[runs[A061007(n+1)]]+1` -/
def P9351679534455612144.Spec : Prop :=
  ∀ n, (P9351679534455612144.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P5150086154315910897

`A326178(A173919(n+2))`
-/

namespace A111688.P5150086154315910897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (A173919 (n + 2)).toNat

end

end A111688.P5150086154315910897

namespace A111688

/-- `A326178(A173919(n+2))` -/
def P5150086154315910897.Spec : Prop :=
  ∀ n, P5150086154315910897.a n = A111688 (n + 1)

end A111688

/-! ## A111688.P16054031883705393652

`eq[A175078(n+1), A267871(n)]`
-/

namespace A111688.P16054031883705393652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A111688.P16054031883705393652

namespace A111688

/-- `eq[A175078(n+1), A267871(n)]` -/
def P16054031883705393652.Spec : Prop :=
  ∀ n, (P16054031883705393652.a n : ℤ) = A111688 (n + 1)

end A111688

/-! ## A111688.P8847842104495790373

`eq[A121273(n+1), A175078(n+1)]`
-/

namespace A111688.P8847842104495790373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A111688.P8847842104495790373

namespace A111688

/-- `eq[A121273(n+1), A175078(n+1)]` -/
def P8847842104495790373.Spec : Prop :=
  ∀ n, (P8847842104495790373.a n : ℤ) = A111688 (n + 1)

end A111688

/-!
# A111693: a(n) = nextprime((2*n-1)^2) for n >= 2, a(1) = 3.

The programs for A111693, the canonical program `A111693.P13823889226538534485` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111693 has offset 1).

The definition of A111693 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111693.P13823889226538534485

`or(1, A007491(Δ[n²]))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A111693

/-- `or(1, A007491(Δ[n²]))` -/
def P13823889226538534485.Spec : Prop :=
  ∀ n, P13823889226538534485.a n = A111693 (n + 1)

theorem P13823889226538534485.correct : P13823889226538534485.Spec := by
  intro n
  simp only [A111693, Nat.add_sub_cancel]

end A111693

/-! ## A111693.P13414480779653990522

`or(A007491(1+2*n), 1)`
-/

namespace A111693.P13414480779653990522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007491 (1 + 2 * n)) 1

end

end A111693.P13414480779653990522

namespace A111693

/-- `or(A007491(1+2*n), 1)` -/
def P13414480779653990522.Spec : Prop :=
  ∀ n, P13414480779653990522.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P12489604788067919753

`A007491(1+2*n)+A000007(n)`
-/

namespace A111693.P12489604788067919753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (1 + 2 * n) + A000007 n

end

end A111693.P12489604788067919753

namespace A111693

/-- `A007491(1+2*n)+A000007(n)` -/
def P12489604788067919753.Spec : Prop :=
  ∀ n, P12489604788067919753.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P13511465355588143597

`A007491(2*n+1)+C(2, A264443(n))`
-/

namespace A111693.P13511465355588143597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (2 * n + 1) + (Nat.choose 2 (A264443 n).toNat : ℤ)

end

end A111693.P13511465355588143597

namespace A111693

/-- `A007491(2*n+1)+C(2, A264443(n))` -/
def P13511465355588143597.Spec : Prop :=
  ∀ n, P13511465355588143597.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P12197107812185693878

`A010051(2*(n+1))+A007491(2*n+1)`
-/

namespace A111693.P12197107812185693878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1)) + A007491 (2 * n + 1)

end

end A111693.P12197107812185693878

namespace A111693

/-- `A010051(2*(n+1))+A007491(2*n+1)` -/
def P12197107812185693878.Spec : Prop :=
  ∀ n, P12197107812185693878.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P14953484227993083506

`A007491(2*n+1)+val(A007491(n+1), 2)`
-/

namespace A111693.P14953484227993083506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (2 * n + 1) + (SequenceMachineLib.valuation (A007491 (n + 1)).toNat 2 : ℤ)

end

end A111693.P14953484227993083506

namespace A111693

/-- `A007491(2*n+1)+val(A007491(n+1), 2)` -/
def P14953484227993083506.Spec : Prop :=
  ∀ n, P14953484227993083506.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P9179358592582976858

`A007491(2*n+1)+C(A046081(n+1), n)`
-/

namespace A111693.P9179358592582976858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (2 * n + 1) + (Nat.choose (A046081 (n + 1)).toNat n : ℤ)

end

end A111693.P9179358592582976858

namespace A111693

/-- `A007491(2*n+1)+C(A046081(n+1), n)` -/
def P9179358592582976858.Spec : Prop :=
  ∀ n, P9179358592582976858.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P13836095565755913297

`A176723(A037445(n+1))+A007491(2*n+1)`
-/

namespace A111693.P13836095565755913297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176723 (A037445 (n + 1)).toNat + A007491 (2 * n + 1)

end

end A111693.P13836095565755913297

namespace A111693

/-- `A176723(A037445(n+1))+A007491(2*n+1)` -/
def P13836095565755913297.Spec : Prop :=
  ∀ n, P13836095565755913297.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P9323778427002391597

`A007814(A000040(n+1))+A007491(2*n+1)`
-/

namespace A111693.P9323778427002391597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000040 (n + 1)).toNat + A007491 (2 * n + 1)

end

end A111693.P9323778427002391597

namespace A111693

/-- `A007814(A000040(n+1))+A007491(2*n+1)` -/
def P9323778427002391597.Spec : Prop :=
  ∀ n, P9323778427002391597.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P13512060318394972376

`A007491(2*n+1)-A010815(A048883(n))`
-/

namespace A111693.P13512060318394972376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007491 (2 * n + 1) - A010815 (A048883 n).toNat

end

end A111693.P13512060318394972376

namespace A111693

/-- `A007491(2*n+1)-A010815(A048883(n))` -/
def P13512060318394972376.Spec : Prop :=
  ∀ n, P13512060318394972376.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P17355559978790488589

`A214263(A000040(3*n+4))+A007491(2*n+1)`
-/

namespace A111693.P17355559978790488589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214263 (A000040 (3 * n + 4)).toNat + A007491 (2 * n + 1)

end

end A111693.P17355559978790488589

namespace A111693

/-- `A214263(A000040(3*n+4))+A007491(2*n+1)` -/
def P17355559978790488589.Spec : Prop :=
  ∀ n, P17355559978790488589.a n = A111693 (n + 1)

end A111693

/-! ## A111693.P4988760175514562612

`A151800(∑[8*n]+2)`
-/

namespace A111693.P4988760175514562612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A111693.P4988760175514562612

namespace A111693

/-- `A151800(∑[8*n]+2)` -/
def P4988760175514562612.Spec : Prop :=
  ∀ n, P4988760175514562612.a n = A111693 (n + 1)

end A111693

/-!
# A111694: a(1) = 1+2-3 = 0, a(2) = 4+5+6-7 = 8, a(3) = 8+9+10+11-12 = 26, a(4) = 13+14+15+16+17-18 = 57, ...

The programs for A111694, the canonical program `A111694.P10360190150979546833` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111694 has offset 1).

The definition of A111694 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111694.P3877474623505734200

`ogf((8x-6x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A111694.P3877474623505734200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, -6, 1] [1, -4, 6, -4, 1] n

end

end A111694.P3877474623505734200

namespace A111694

/-- `ogf((8x-6x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3877474623505734200.Spec : Prop :=
  ∀ n, P3877474623505734200.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3877474623505734200.correct : P3877474623505734200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P3877474623505734200.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a]

end A111694

/-! ## A111694.P15813808224195308643

`n*((n+1)²+5*(n+1)+2)/2`
-/

namespace A111694.P15813808224195308643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * ((n + 1) ^ 2 + 5 * (n + 1) + 2) : ℚ) / 2

end

end A111694.P15813808224195308643

namespace A111694

/-- `n*((n+1)²+5*(n+1)+2)/2` -/
def P15813808224195308643.Spec : Prop :=
  ∀ n, P15813808224195308643.a n = (A111694 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15813808224195308643.correct : P15813808224195308643.Spec := by
  intro n
  simp only [A111694, Nat.add_sub_cancel, A111694.P15813808224195308643.a, A111694.P10360190150979546833.a, A034856, A034856.P1676305901281367657.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111694

/-! ## A111694.P10360190150979546833

`n*A034856(n+2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111694

/-- `n*A034856(n+2)` -/
def P10360190150979546833.Spec : Prop :=
  ∀ n, P10360190150979546833.a n = A111694 (n + 1)

theorem P10360190150979546833.correct : P10360190150979546833.Spec := by
  intro n
  simp only [A111694, Nat.add_sub_cancel]

end A111694

/-! ## A111694.P13449937853015534637

`(C(4+n, 2)-2)*n`
-/

namespace A111694.P13449937853015534637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (4 + n) 2 : ℤ) - 2) * (n : ℤ)

end

end A111694.P13449937853015534637

namespace A111694

/-- `(C(4+n, 2)-2)*n` -/
def P13449937853015534637.Spec : Prop :=
  ∀ n, P13449937853015534637.a n = A111694 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13449937853015534637.correct : P13449937853015534637.Spec := by
  intro n
  simp only [A111694, Nat.add_sub_cancel, A111694.P13449937853015534637.a, A111694.P10360190150979546833.a, A034856, A034856.P1676305901281367657.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111694

/-! ## A111694.P16178224899391606260

`∑[or(n+3, char[1])]*n`
-/

namespace A111694.P16178224899391606260
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n + 3) (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * n

end

end A111694.P16178224899391606260

namespace A111694

/-- `∑[or(n+3, char[1])]*n` -/
def P16178224899391606260.Spec : Prop :=
  ∀ n, (P16178224899391606260.a n : ℤ) = A111694 (n + 1)

end A111694

/-! ## A111694.P10313631976478940703

`n*∑[ceil(record[abs(π-n)])]`
-/

namespace A111694.P10313631976478940703
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  |Real.pi - (n : ℝ)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111694.P10313631976478940703

namespace A111694

/-- `n*∑[ceil(record[abs(π-n)])]` -/
def P10313631976478940703.Spec : Prop :=
  ∀ n, P10313631976478940703.a n = A111694 (n + 1)

end A111694

/-! ## A111694.P6218640098714680051

`∑[∑[a(n-1)+3]]` with `a(0)=0, a(1)=8, a(2)=10`
-/

namespace A111694.P6218640098714680051
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 8, 10] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111694.P6218640098714680051

namespace A111694

/-- `∑[∑[a(n-1)+3]]` -/
def P6218640098714680051.Spec : Prop :=
  ∀ n, (P6218640098714680051.a n : ℤ) = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6218640098714680051.correct : P6218640098714680051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P6218640098714680051.f2, A111694.P6218640098714680051.f1, A111694.P6218640098714680051.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a]

end A111694

/-! ## A111694.P3017136466079610180

`n*(C(n+3, 2)+1+n)`
-/

namespace A111694.P3017136466079610180
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.choose (n + 3) 2 + 1 + n)

end

end A111694.P3017136466079610180

namespace A111694

/-- `n*(C(n+3, 2)+1+n)` -/
def P3017136466079610180.Spec : Prop :=
  ∀ n, (P3017136466079610180.a n : ℤ) = A111694 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3017136466079610180.correct : P3017136466079610180.Spec := by
  intro n
  simp only [A111694, Nat.add_sub_cancel, A111694.P3017136466079610180.a, A111694.P10360190150979546833.a, A034856, A034856.P1676305901281367657.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111694

/-! ## A111694.P9289686329657374043

`n-n*∑[a(n-1)-1]` with `a(0)=-3`
-/

namespace A111694.P9289686329657374043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f1 =>
  f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111694.P9289686329657374043

namespace A111694

/-- `n-n*∑[a(n-1)-1]` -/
def P9289686329657374043.Spec : Prop :=
  ∀ n, P9289686329657374043.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9289686329657374043.correct : P9289686329657374043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P9289686329657374043.f1, A111694.P9289686329657374043.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a]

end A111694

/-! ## A111694.P17895252016304771940

`n*record[a(n-1)+n+1]` with `a(0)=4, a(1)=1`
-/

namespace A111694.P17895252016304771940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  f1 (n - 1) + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111694.P17895252016304771940

namespace A111694

/-- `n*record[a(n-1)+n+1]` -/
def P17895252016304771940.Spec : Prop :=
  ∀ n, (P17895252016304771940.a n : ℤ) = A111694 (n + 1)

end A111694

/-! ## A111694.P6594788001987893596

`∑[A059845(n)]+n`
-/

namespace A111694.P6594788001987893596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A111694.P6594788001987893596

namespace A111694

/-- `∑[A059845(n)]+n` -/
def P6594788001987893596.Spec : Prop :=
  ∀ n, P6594788001987893596.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6594788001987893596.correct : P6594788001987893596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P6594788001987893596.f1, A111694.P6594788001987893596.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A059845, A059845.P15675369638031481018.a]

end A111694

/-! ## A111694.P240667334092034900

`n*Δ[A008778(n)]`
-/

namespace A111694.P240667334092034900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A111694.P240667334092034900

namespace A111694

/-- `n*Δ[A008778(n)]` -/
def P240667334092034900.Spec : Prop :=
  ∀ n, P240667334092034900.a n = A111694 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P240667334092034900.correct : P240667334092034900.Spec := by
  intro n
  simp only [A111694, Nat.add_sub_cancel, A111694.P240667334092034900.f1, A111694.P240667334092034900.a, A111694.P10360190150979546833.a, A008778, A008778.P5727098079324999072.a, A034856, A034856.P1676305901281367657.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A111694

/-! ## A111694.P12918901565971628244

`n*(A052905(n)+3)`
-/

namespace A111694.P12918901565971628244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A052905 n + 3)

end

end A111694.P12918901565971628244

namespace A111694

/-- `n*(A052905(n)+3)` -/
def P12918901565971628244.Spec : Prop :=
  ∀ n, P12918901565971628244.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12918901565971628244.correct : P12918901565971628244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P12918901565971628244.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A052905, A052905.P4963333039952962522.a]

end A111694

/-! ## A111694.P3515393150604038239

`A393327(n)-2*n`
-/

namespace A111694.P3515393150604038239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393327 n - (2 * n : ℤ)

end

end A111694.P3515393150604038239

namespace A111694

/-- `A393327(n)-2*n` -/
def P3515393150604038239.Spec : Prop :=
  ∀ n, P3515393150604038239.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3515393150604038239.correct : P3515393150604038239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P3515393150604038239.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A393327, A393327.P2666079404015355865.a]

end A111694

/-! ## A111694.P558315944930023875

`n*(A055999(n)+4)`
-/

namespace A111694.P558315944930023875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A055999 n + 4)

end

end A111694.P558315944930023875

namespace A111694

/-- `n*(A055999(n)+4)` -/
def P558315944930023875.Spec : Prop :=
  ∀ n, P558315944930023875.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P558315944930023875.correct : P558315944930023875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P558315944930023875.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A055999, A055999.P16398122736794671467.a]

end A111694

/-! ## A111694.P6406072451300752054

`∑[A140673(n)]-n²`
-/

namespace A111694.P6406072451300752054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140673 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A111694.P6406072451300752054

namespace A111694

/-- `∑[A140673(n)]-n²` -/
def P6406072451300752054.Spec : Prop :=
  ∀ n, P6406072451300752054.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6406072451300752054.correct : P6406072451300752054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P6406072451300752054.f1, A111694.P6406072451300752054.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A140673, A140673.P2699349939488236431.a]

end A111694

/-! ## A111694.P16534943682855734949

`3*A006503(n)-n²`
-/

namespace A111694.P16534943682855734949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006503 n - (n ^ 2 : ℤ)

end

end A111694.P16534943682855734949

namespace A111694

/-- `3*A006503(n)-n²` -/
def P16534943682855734949.Spec : Prop :=
  ∀ n, P16534943682855734949.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16534943682855734949.correct : P16534943682855734949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P16534943682855734949.a, A111694.P10360190150979546833.a] [A006503, A006503.P12448017910382800998.a, A034856, A034856.P1676305901281367657.a]

end A111694

/-! ## A111694.P7417931169579718644

`A154560(n)+∑[n-1]`
-/

namespace A111694.P7417931169579718644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154560 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111694.P7417931169579718644

namespace A111694

/-- `A154560(n)+∑[n-1]` -/
def P7417931169579718644.Spec : Prop :=
  ∀ n, P7417931169579718644.a n = A111694 (n + 1)

end A111694

/-! ## A111694.P2542399833873016500

`n*∑[A243427(n+1)]`
-/

namespace A111694.P2542399833873016500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111694.P2542399833873016500

namespace A111694

/-- `n*∑[A243427(n+1)]` -/
def P2542399833873016500.Spec : Prop :=
  ∀ n, P2542399833873016500.a n = A111694 (n + 1)

end A111694

/-! ## A111694.P1017174496072322591

`∑[A140091(n)+n]+n`
-/

namespace A111694.P1017174496072322591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140091 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A111694.P1017174496072322591

namespace A111694

/-- `∑[A140091(n)+n]+n` -/
def P1017174496072322591.Spec : Prop :=
  ∀ n, P1017174496072322591.a n = A111694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1017174496072322591.correct : P1017174496072322591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111694] [A111694.P1017174496072322591.f1, A111694.P1017174496072322591.a, A111694.P10360190150979546833.a] [A034856, A034856.P1676305901281367657.a, A140091, A140091.P14997291960642192641.a]

end A111694

/-!
# A111695: a(n) = C(n,a)*C(n,b)*C(n,c)... where n = abc... are the decimal digits of n.

The programs for A111695, the canonical program `A111695.P16935215953645270612` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111695 has offset 1).

The definition of A111695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111695.P16935215953645270612

`∏{digits}[1+n, C(n+1, #)]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111695

/-- `∏{digits}[1+n, C(n+1, #)]` -/
def P16935215953645270612.Spec : Prop :=
  ∀ n, (P16935215953645270612.a n : ℤ) = A111695 (n + 1)

theorem P16935215953645270612.correct : P16935215953645270612.Spec := by
  intro n
  simp only [A111695, Nat.add_sub_cancel]

end A111695

/-! ## A111695.P16253392249329459282

`(n+1)^∑[C(floor((n+1)/2), 5)^3]`
-/

namespace A111695.P16253392249329459282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(n + 1 : ℚ) / 2⌋.toNat 5 ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111695.P16253392249329459282

namespace A111695

/-- `(n+1)^∑[C(floor((n+1)/2), 5)^3]` -/
def P16253392249329459282.Spec : Prop :=
  ∀ n, (P16253392249329459282.a n : ℤ) = A111695 (n + 1)

end A111695

/-! ## A111695.P2786106575393134619

`(n+1)^and(dr(2*n+1)!, a(n-1))` with `a(0)=1`
-/

namespace A111695.P2786106575393134619
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) ^ Nat.land (Nat.factorial (SequenceMachineLib.digitalRoot (2 * n + 1 : ℤ))) (a (n - 1))

end

end A111695.P2786106575393134619

namespace A111695

/-- `(n+1)^and(dr(2*n+1)!, a(n-1))` -/
def P2786106575393134619.Spec : Prop :=
  ∀ n, (P2786106575393134619.a n : ℤ) = A111695 (n + 1)

end A111695

/-! ## A111695.P9355060015213364228

`(n+1)^Δ[A185238(3*n)]`
-/

namespace A111695.P9355060015213364228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (3 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A111695.P9355060015213364228

namespace A111695

/-- `(n+1)^Δ[A185238(3*n)]` -/
def P9355060015213364228.Spec : Prop :=
  ∀ n, P9355060015213364228.a n = (A111695 (n + 1) : ℚ)

end A111695

/-! ## A111695.P7193396288004654285

`C(n, A145540(2*n+5))+1`
-/

namespace A111695.P7193396288004654285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A145540 (2 * n + 5)).toNat + 1

end

end A111695.P7193396288004654285

namespace A111695

/-- `C(n, A145540(2*n+5))+1` -/
def P7193396288004654285.Spec : Prop :=
  ∀ n, (P7193396288004654285.a n : ℤ) = A111695 (n + 1)

end A111695

/-!
# A111696: a(n) = C(n,a)+C(n,b)+C(n,c)... where n = abc... are the decimal digits of n.

The programs for A111696, there is no canonical definition to state claims against.
-/

/-! ## A111696.P13441769989071751976

`∑{digits}[n, C(n, #)]`
-/

namespace A111696.P13441769989071751976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose n x).sum

end

end A111696.P13441769989071751976

/-! ## A111696.P7427208640133092860

`A243745(n)+n^A245795(n)`
-/

namespace A111696.P7427208640133092860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243745 (n + 10) : ℚ) + (n : ℚ) ^ (A245795 n : ℤ)

end

end A111696.P7427208640133092860

/-! ## A111696.P16581680414021779975

`A243745(n)+n^A245794(A267458(n))^A019425(n)`
-/

namespace A111696.P16581680414021779975
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A243745 (n + 10) : ℝ) + (n : ℝ) ^ ((A245794 (A267458 n).toNat : ℚ) ^ (A019425 n : ℤ) : ℝ)

end

end A111696.P16581680414021779975

