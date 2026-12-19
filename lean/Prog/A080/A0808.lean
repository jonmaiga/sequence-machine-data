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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A080800: Similar to A080799 but count only division steps.

The programs for A080800, the canonical program `A080800.P8648020751685802204` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080800 has offset 1).

The definition of A080800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080800.P8648020751685802204

`floor(log2(2+n))+3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080800

/-- `floor(log2(2+n))+3` -/
def P8648020751685802204.Spec : Prop :=
  ∀ n, (P8648020751685802204.a n : ℤ) = A080800 (n + 1)

theorem P8648020751685802204.correct : P8648020751685802204.Spec := by
  intro n
  simp only [A080800, Nat.add_sub_cancel]

end A080800

/-! ## A080800.P8023855957616676398

`fp[2^(n-2)-2]`
-/

namespace A080800.P8023855957616676398
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080800.P8023855957616676398

namespace A080800

/-- `fp[2^(n-2)-2]` -/
def P8023855957616676398.Spec : Prop :=
  ∀ n, (P8023855957616676398.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P5079299771574305434

`ceil(record[log2(lcm(2, n)+11)])`
-/

namespace A080800.P5079299771574305434
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.lcm 2 n + 11 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A080800.P5079299771574305434

namespace A080800

/-- `ceil(record[log2(lcm(2, n)+11)])` -/
def P5079299771574305434.Spec : Prop :=
  ∀ n, P5079299771574305434.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P15387800114835474136

`ceil(log2(record[or(5, n)+4]))`
-/

namespace A080800.P15387800114835474136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 5 n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)⌉

end

end A080800.P15387800114835474136

namespace A080800

/-- `ceil(log2(record[or(5, n)+4]))` -/
def P15387800114835474136.Spec : Prop :=
  ∀ n, P15387800114835474136.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P8139204740802254891

`ceil(record[log2(xor(3, n)+6)])`
-/

namespace A080800.P8139204740802254891
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.xor 3 n + 6 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A080800.P8139204740802254891

namespace A080800

/-- `ceil(record[log2(xor(3, n)+6)])` -/
def P8139204740802254891.Spec : Prop :=
  ∀ n, P8139204740802254891.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P17231579007729681657

`ceil(log2(4/acot(n+2)))`
-/

namespace A080800.P17231579007729681657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (4 / SequenceMachineLib.acot (n + 2 : ℝ))⌉

end

end A080800.P17231579007729681657

namespace A080800

/-- `ceil(log2(4/acot(n+2)))` -/
def P17231579007729681657.Spec : Prop :=
  ∀ n, P17231579007729681657.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P917855556862309362

`and(31, ceil(log2(n+3))+2)`
-/

namespace A080800.P917855556862309362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 31 (⌈Real.logb 2 (n + 3 : ℝ)⌉ + 2)

end

end A080800.P917855556862309362

namespace A080800

/-- `and(31, ceil(log2(n+3))+2)` -/
def P917855556862309362.Spec : Prop :=
  ∀ n, P917855556862309362.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P2761987175094894572

`a(floor(n/2)-1)+1` with `a(0)=4, a(1)=4`
-/

namespace A080800.P2761987175094894572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 4] fun n a =>
  a (⌊(n : ℚ) / 2⌋ - 1).toNat + 1

end

end A080800.P2761987175094894572

namespace A080800

/-- `a(floor(n/2)-1)+1` -/
def P2761987175094894572.Spec : Prop :=
  ∀ n, (P2761987175094894572.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P1151158038254549815

`ceil(log2(or(2, 4*(n+2))+1))`
-/

namespace A080800.P1151158038254549815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Nat.lor 2 (4 * (n + 2)) + 1 : ℝ)⌉

end

end A080800.P1151158038254549815

namespace A080800

/-- `ceil(log2(or(2, 4*(n+2))+1))` -/
def P1151158038254549815.Spec : Prop :=
  ∀ n, P1151158038254549815.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P4412556656819372352

`ceil(log2(2*xor(1, 2*n)+9))`
-/

namespace A080800.P4412556656819372352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (2 * Nat.xor 1 (2 * n) + 9 : ℝ)⌉

end

end A080800.P4412556656819372352

namespace A080800

/-- `ceil(log2(2*xor(1, 2*n)+9))` -/
def P4412556656819372352.Spec : Prop :=
  ∀ n, P4412556656819372352.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P6533901576450595232

`ceil(log2(Δ[C(2*(n+2), 2)]+1))`
-/

namespace A080800.P6533901576450595232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (n + 2)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1 : ℝ)⌉

end

end A080800.P6533901576450595232

namespace A080800

/-- `ceil(log2(Δ[C(2*(n+2), 2)]+1))` -/
def P6533901576450595232.Spec : Prop :=
  ∀ n, P6533901576450595232.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P8322936793716729717

`floor(log2(A004768(n+1)))`
-/

namespace A080800.P8322936793716729717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A004768 (n + 1)).toNat

end

end A080800.P8322936793716729717

namespace A080800

/-- `floor(log2(A004768(n+1)))` -/
def P8322936793716729717.Spec : Prop :=
  ∀ n, (P8322936793716729717.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P16106547207397467030

`floor(log2(A004769(n+1)))`
-/

namespace A080800.P16106547207397467030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A004769 (n + 1)).toNat

end

end A080800.P16106547207397467030

namespace A080800

/-- `floor(log2(A004769(n+1)))` -/
def P16106547207397467030.Spec : Prop :=
  ∀ n, (P16106547207397467030.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P3886782022527070451

`A020705(A059939(n+1))`
-/

namespace A080800.P3886782022527070451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 (A059939 (n + 1)).toNat

end

end A080800.P3886782022527070451

namespace A080800

/-- `A020705(A059939(n+1))` -/
def P3886782022527070451.Spec : Prop :=
  ∀ n, P3886782022527070451.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P6047633015330407817

`floor(log2(Δ[A078371(n)]))`
-/

namespace A080800.P6047633015330407817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078371 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (f1 (n + 1) - f1 n).toNat

end

end A080800.P6047633015330407817

namespace A080800

/-- `floor(log2(Δ[A078371(n)]))` -/
def P6047633015330407817.Spec : Prop :=
  ∀ n, (P6047633015330407817.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P13856832528858813071

`floor(log2(A273481(n+1)))`
-/

namespace A080800.P13856832528858813071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A273481 (n + 1)).toNat

end

end A080800.P13856832528858813071

namespace A080800

/-- `floor(log2(A273481(n+1)))` -/
def P13856832528858813071.Spec : Prop :=
  ∀ n, (P13856832528858813071.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P15320453891610731806

`Δ[A033156(n+2)]`
-/

namespace A080800.P15320453891610731806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033156 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080800.P15320453891610731806

namespace A080800

/-- `Δ[A033156(n+2)]` -/
def P15320453891610731806.Spec : Prop :=
  ∀ n, P15320453891610731806.a n = A080800 (n + 1)

end A080800

/-! ## A080800.P13876671163294675165

`floor(log2(A004771(n+2)))`
-/

namespace A080800.P13876671163294675165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A004771 (n + 2)).toNat

end

end A080800.P13876671163294675165

namespace A080800

/-- `floor(log2(A004771(n+2)))` -/
def P13876671163294675165.Spec : Prop :=
  ∀ n, (P13876671163294675165.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P5673967291311237828

`floor(log2(A008590(n+2)))`
-/

namespace A080800.P5673967291311237828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A008590 (n + 2)).toNat

end

end A080800.P5673967291311237828

namespace A080800

/-- `floor(log2(A008590(n+2)))` -/
def P5673967291311237828.Spec : Prop :=
  ∀ n, (P5673967291311237828.a n : ℤ) = A080800 (n + 1)

end A080800

/-! ## A080800.P3744369610794469153

`floor(log2(A017077(n+2)))`
-/

namespace A080800.P3744369610794469153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A017077 (n + 2)).toNat

end

end A080800.P3744369610794469153

namespace A080800

/-- `floor(log2(A017077(n+2)))` -/
def P3744369610794469153.Spec : Prop :=
  ∀ n, (P3744369610794469153.a n : ℤ) = A080800 (n + 1)

end A080800

/-!
# A080801: Similar to A080799 but count only addition steps.

The programs for A080801, the canonical program `A080801.P9987531529484354991` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080801 has offset 1).

The definition of A080801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080801.P2017568387277614267

`A023416(n+2)+1`
-/

namespace A080801.P2017568387277614267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (n + 2) + 1

end

end A080801.P2017568387277614267

namespace A080801

/-- `A023416(n+2)+1` -/
def P2017568387277614267.Spec : Prop :=
  ∀ n, P2017568387277614267.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P9987531529484354991

`A008687(n+3)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080801

/-- `A008687(n+3)` -/
def P9987531529484354991.Spec : Prop :=
  ∀ n, P9987531529484354991.a n = A080801 (n + 1)

theorem P9987531529484354991.correct : P9987531529484354991.Spec := by
  intro n
  simp only [A080801, Nat.add_sub_cancel]

end A080801

/-! ## A080801.P16622684368362912366

`a(gcd(n, ∑[n])-1)+(-1)^n` with `a(0)=2`
-/

namespace A080801.P16622684368362912366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) - 1) + (-1) ^ n

end

end A080801.P16622684368362912366

namespace A080801

/-- `a(gcd(n, ∑[n])-1)+(-1)^n` -/
def P16622684368362912366.Spec : Prop :=
  ∀ n, P16622684368362912366.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P2228417846611021753

`a(∑[n-1]%n)+(-1)^n` with `a(0)=2`
-/

namespace A080801.P2228417846611021753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (n : ℤ)).toNat + (-1) ^ n

end

end A080801.P2228417846611021753

namespace A080801

/-- `a(∑[n-1]%n)+(-1)^n` -/
def P2228417846611021753.Spec : Prop :=
  ∀ n, P2228417846611021753.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P16250730818855046333

`a(n-1-∑[n]%n)+(-1)^n` with `a(0)=2`
-/

namespace A080801.P16250730818855046333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a ((n : ℤ) - 1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % n : ℕ) : ℤ)).toNat + (-1) ^ n

end

end A080801.P16250730818855046333

namespace A080801

/-- `a(n-1-∑[n]%n)+(-1)^n` -/
def P16250730818855046333.Spec : Prop :=
  ∀ n, P16250730818855046333.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P1179182574253934689

`a(floor(n/2)-1)+(n+1)%2` with `a(0)=2, a(1)=1`
-/

namespace A080801.P1179182574253934689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (⌊(n : ℚ) / 2⌋ - 1).toNat + (n + 1) % 2

end

end A080801.P1179182574253934689

namespace A080801

/-- `a(floor(n/2)-1)+(n+1)%2` -/
def P1179182574253934689.Spec : Prop :=
  ∀ n, (P1179182574253934689.a n : ℤ) = A080801 (n + 1)

end A080801

/-! ## A080801.P15260365695736949596

`char[2*n]+floor(a(floor(n/2)-1))` with `a(0)=2, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A080801.P15260365695736949596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + a (⌊(n : ℚ) / 2⌋ - 1).toNat

end

end A080801.P15260365695736949596

namespace A080801

/-- `char[2*n]+floor(a(floor(n/2)-1))` -/
def P15260365695736949596.Spec : Prop :=
  ∀ n, (P15260365695736949596.a n : ℤ) = A080801 (n + 1)

end A080801

/-! ## A080801.P9848687662547476984

`a(n-ceil(C(or(1, n), n)/2))+(-1)^n` with `a(0)=2`
-/

namespace A080801.P9848687662547476984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a ((n : ℤ) - ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉).toNat + (-1) ^ n

end

end A080801.P9848687662547476984

namespace A080801

/-- `a(n-ceil(C(or(1, n), n)/2))+(-1)^n` -/
def P9848687662547476984.Spec : Prop :=
  ∀ n, P9848687662547476984.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P4556810228277572329

`A290251(n+2)`
-/

namespace A080801.P4556810228277572329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290251 (n + 2)

end

end A080801.P4556810228277572329

namespace A080801

/-- `A290251(n+2)` -/
def P4556810228277572329.Spec : Prop :=
  ∀ n, P4556810228277572329.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P13632354555453694297

`log2(A267584(n+2))`
-/

namespace A080801.P13632354555453694297
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A267584 (n + 2) : ℝ)

end

end A080801.P13632354555453694297

namespace A080801

/-- `log2(A267584(n+2))` -/
def P13632354555453694297.Spec : Prop :=
  ∀ n, P13632354555453694297.a n = (A080801 (n + 1) : ℝ)

end A080801

/-! ## A080801.P12437301006115930807

`∑[A135523(n+2)]-n`
-/

namespace A080801.P12437301006115930807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135523 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A080801.P12437301006115930807

namespace A080801

/-- `∑[A135523(n+2)]-n` -/
def P12437301006115930807.Spec : Prop :=
  ∀ n, P12437301006115930807.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P15740769284740444813

`A193532(n+1)-(2*n+1)`
-/

namespace A080801.P15740769284740444813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193532 (n + 1) - (2 * n + 1 : ℤ)

end

end A080801.P15740769284740444813

namespace A080801

/-- `A193532(n+1)-(2*n+1)` -/
def P15740769284740444813.Spec : Prop :=
  ∀ n, P15740769284740444813.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P4382416687423816594

`A080799(n+1)-A080800(n+1)`
-/

namespace A080801.P4382416687423816594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080799 (n + 1) - A080800 (n + 1)

end

end A080801.P4382416687423816594

namespace A080801

/-- `A080799(n+1)-A080800(n+1)` -/
def P4382416687423816594.Spec : Prop :=
  ∀ n, P4382416687423816594.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P12751896168143183228

`A080791(n+2)+1`
-/

namespace A080801.P12751896168143183228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (n + 2) + 1

end

end A080801.P12751896168143183228

namespace A080801

/-- `A080791(n+2)+1` -/
def P12751896168143183228.Spec : Prop :=
  ∀ n, P12751896168143183228.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P13620250852184469713

`Δ[A059015(n+1)]+1`
-/

namespace A080801.P13620250852184469713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A080801.P13620250852184469713

namespace A080801

/-- `Δ[A059015(n+1)]+1` -/
def P13620250852184469713.Spec : Prop :=
  ∀ n, P13620250852184469713.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P9207904058201092326

`n+3-A117123(n+2)`
-/

namespace A080801.P9207904058201092326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - A117123 (n + 2)

end

end A080801.P9207904058201092326

namespace A080801

/-- `n+3-A117123(n+2)` -/
def P9207904058201092326.Spec : Prop :=
  ∀ n, P9207904058201092326.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P12221660622820260661

`A002326(A115378(n+2))`
-/

namespace A080801.P12221660622820260661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 (A115378 (n + 2)).toNat

end

end A080801.P12221660622820260661

namespace A080801

/-- `A002326(A115378(n+2))` -/
def P12221660622820260661.Spec : Prop :=
  ∀ n, P12221660622820260661.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P17355209486667788826

`A065120(A073137(n+2))`
-/

namespace A080801.P17355209486667788826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065120 (A073137 (n + 2)).toNat

end

end A080801.P17355209486667788826

namespace A080801

/-- `A065120(A073137(n+2))` -/
def P17355209486667788826.Spec : Prop :=
  ∀ n, P17355209486667788826.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P4984699125247574806

`A063787(A080079(n+2))`
-/

namespace A080801.P4984699125247574806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063787 (A080079 (n + 2)).toNat

end

end A080801.P4984699125247574806

namespace A080801

/-- `A063787(A080079(n+2))` -/
def P4984699125247574806.Spec : Prop :=
  ∀ n, P4984699125247574806.a n = A080801 (n + 1)

end A080801

/-! ## A080801.P4261614894838640890

`A077168(A080791(n+2))`
-/

namespace A080801.P4261614894838640890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077168 (A080791 (n + 2)).toNat

end

end A080801.P4261614894838640890

namespace A080801

/-- `A077168(A080791(n+2))` -/
def P4261614894838640890.Spec : Prop :=
  ∀ n, P4261614894838640890.a n = A080801 (n + 1)

end A080801

/-!
# A080804: Least number of connected subgraphs of the binary cube GF(2)^n such that every vertex of GF(2)^n lies in at least one of the subgraphs and no two vertices lie in the same set of subgraphs (such a collection is called an identifying set).

The programs for A080804, the canonical program `A080804.P8435519799802809666` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080804 has offset 1).

The definition of A080804 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080804.P8435519799802809666

`n+1+floor(log2(n+1))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080804

/-- `n+1+floor(log2(n+1))` -/
def P8435519799802809666.Spec : Prop :=
  ∀ n, (P8435519799802809666.a n : ℤ) = A080804 (n + 1)

theorem P8435519799802809666.correct : P8435519799802809666.Spec := by
  intro n
  simp only [A080804, Nat.add_sub_cancel]

end A080804

/-! ## A080804.P11635475236087197796

`comp[or(2^n, n)-1]`
-/

namespace A080804.P11635475236087197796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 ^ n) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080804.P11635475236087197796

namespace A080804

/-- `comp[or(2^n, n)-1]` -/
def P11635475236087197796.Spec : Prop :=
  ∀ n, (P11635475236087197796.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P3245652424077284314

`comp[xor(2^n, n)-1]`
-/

namespace A080804.P3245652424077284314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor (2 ^ n) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080804.P3245652424077284314

namespace A080804

/-- `comp[xor(2^n, n)-1]` -/
def P3245652424077284314.Spec : Prop :=
  ∀ n, (P3245652424077284314.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P10505492644595984275

`fp[2^n-1]+n`
-/

namespace A080804.P10505492644595984275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + n

end

end A080804.P10505492644595984275

namespace A080804

/-- `fp[2^n-1]+n` -/
def P10505492644595984275.Spec : Prop :=
  ∀ n, (P10505492644595984275.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P5369765966650421399

`n-floor(log2(acot(n+1)))`
-/

namespace A080804.P5369765966650421399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊Real.logb 2 (SequenceMachineLib.acot (n + 1 : ℝ))⌋

end

end A080804.P5369765966650421399

namespace A080804

/-- `n-floor(log2(acot(n+1)))` -/
def P5369765966650421399.Spec : Prop :=
  ∀ n, P5369765966650421399.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P13798503906562368039

`comp[∑[or(1, 2^n)]]+1`
-/

namespace A080804.P13798503906562368039
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A080804.P13798503906562368039

namespace A080804

/-- `comp[∑[or(1, 2^n)]]+1` -/
def P13798503906562368039.Spec : Prop :=
  ∀ n, (P13798503906562368039.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P6197006510278620274

`∑[1+char[xor(n+1, n)]]`
-/

namespace A080804.P6197006510278620274
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P6197006510278620274

namespace A080804

/-- `∑[1+char[xor(n+1, n)]]` -/
def P6197006510278620274.Spec : Prop :=
  ∀ n, (P6197006510278620274.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P12565180965468576778

`∑[C(2, C(2, ∏{p}[n+1, #]))]`
-/

namespace A080804.P12565180965468576778
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.choose 2 (∏ p ∈ Nat.primeFactors (f2 n), p))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P12565180965468576778

namespace A080804

/-- `∑[C(2, C(2, ∏{p}[n+1, #]))]` -/
def P12565180965468576778.Spec : Prop :=
  ∀ n, (P12565180965468576778.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P10444126205791364396

`∑[Δ[fp[2^(n+1)]]+1]`
-/

namespace A080804.P10444126205791364396
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P10444126205791364396

namespace A080804

/-- `∑[Δ[fp[2^(n+1)]]+1]` -/
def P10444126205791364396.Spec : Prop :=
  ∀ n, P10444126205791364396.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P9927931773827452601

`∑[ratio[2^fp[2^(n+1)]]]`
-/

namespace A080804.P9927931773827452601
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P9927931773827452601

namespace A080804

/-- `∑[ratio[2^fp[2^(n+1)]]]` -/
def P9927931773827452601.Spec : Prop :=
  ∀ n, P9927931773827452601.a n = (A080804 (n + 1) : ℚ)

end A080804

/-! ## A080804.P8181245999564860423

`∑[ceil(acot(and(n+1, n-1)))]`
-/

namespace A080804.P8181245999564860423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (Int.land (n + 1 : ℤ) ((n : ℤ) - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P8181245999564860423

namespace A080804

/-- `∑[ceil(acot(and(n+1, n-1)))]` -/
def P8181245999564860423.Spec : Prop :=
  ∀ n, P8181245999564860423.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P448204947325807210

`∑[ratio[2*a(floor(n/2))]]` with `a(0)=1, a(1)=1`
-/

namespace A080804.P448204947325807210
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  2 * f2 ⌊(n : ℚ) / 2⌋.toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P448204947325807210

namespace A080804

/-- `∑[ratio[2*a(floor(n/2))]]` -/
def P448204947325807210.Spec : Prop :=
  ∀ n, P448204947325807210.a n = (A080804 (n + 1) : ℚ)

end A080804

/-! ## A080804.P2250034183063260373

`∑[round(or(n, n+1)/(n+1))]`
-/

namespace A080804.P2250034183063260373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor n (n + 1) : ℚ) / (n + 1 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P2250034183063260373

namespace A080804

/-- `∑[round(or(n, n+1)/(n+1))]` -/
def P2250034183063260373.Spec : Prop :=
  ∀ n, P2250034183063260373.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P5263874004902612603

`∑[ceil(xor(n, n+1)/(n+1))]`
-/

namespace A080804.P5263874004902612603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor n (n + 1) : ℚ) / (n + 1 : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P5263874004902612603

namespace A080804

/-- `∑[ceil(xor(n, n+1)/(n+1))]` -/
def P5263874004902612603.Spec : Prop :=
  ∀ n, P5263874004902612603.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P18233832284282845596

`∑[round(ratio[or(2*n+1, n+2)])]`
-/

namespace A080804.P18233832284282845596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 * n + 1) (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P18233832284282845596

namespace A080804

/-- `∑[round(ratio[or(2*n+1, n+2)])]` -/
def P18233832284282845596.Spec : Prop :=
  ∀ n, P18233832284282845596.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P12629145456607761495

`∑[floor(and(n+1, 2*n)/(n+1))+1]`
-/

namespace A080804.P12629145456607761495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land (n + 1) (2 * n) : ℚ) / (n + 1 : ℚ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P12629145456607761495

namespace A080804

/-- `∑[floor(and(n+1, 2*n)/(n+1))+1]` -/
def P12629145456607761495.Spec : Prop :=
  ∀ n, P12629145456607761495.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P2042304095824575306

`comp[A052944(n)]`
-/

namespace A080804.P2042304095824575306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052944 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A080804.P2042304095824575306

namespace A080804

/-- `comp[A052944(n)]` -/
def P2042304095824575306.Spec : Prop :=
  ∀ n, (P2042304095824575306.a n : ℤ) = A080804 (n + 1)

end A080804

/-! ## A080804.P15184487020799782949

`∑[abs(A286299(n))]`
-/

namespace A080804.P15184487020799782949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A286299 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P15184487020799782949

namespace A080804

/-- `∑[abs(A286299(n))]` -/
def P15184487020799782949.Spec : Prop :=
  ∀ n, P15184487020799782949.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P7740832419674775877

`∑[2-A267442(n)]`
-/

namespace A080804.P7740832419674775877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A267442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P7740832419674775877

namespace A080804

/-- `∑[2-A267442(n)]` -/
def P7740832419674775877.Spec : Prop :=
  ∀ n, P7740832419674775877.a n = A080804 (n + 1)

end A080804

/-! ## A080804.P3065472916456102968

`∑[A069517(n+1)!]`
-/

namespace A080804.P3065472916456102968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A069517 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080804.P3065472916456102968

namespace A080804

/-- `∑[A069517(n+1)!]` -/
def P3065472916456102968.Spec : Prop :=
  ∀ n, (P3065472916456102968.a n : ℤ) = A080804 (n + 1)

end A080804

/-!
# A080806: Positive integer values of n such that 6*n^2-5 is a square.

The programs for A080806, the canonical program `A080806.P3674201817425840537` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080806 has offset 1).

The definition of A080806 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080806.P11342867569227296411

`ogf((1+3x-3x^2-x^3)/(1-10x^2+x^4))`
-/

namespace A080806.P11342867569227296411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3, -1] [1, 0, -10, 0, 1] n

end

end A080806.P11342867569227296411

namespace A080806

/-- `ogf((1+3x-3x^2-x^3)/(1-10x^2+x^4))` -/
def P11342867569227296411.Spec : Prop :=
  ∀ n, P11342867569227296411.a n = A080806 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11342867569227296411.correct : P11342867569227296411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080806, Nat.add_sub_cancel, A080806.P11342867569227296411.a, A080806.P3674201817425840537.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080806

/-! ## A080806.P3674201817425840537

`10*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=29`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080806

/-- `10*a(n-2)-a(n-4)` -/
def P3674201817425840537.Spec : Prop :=
  ∀ n, P3674201817425840537.a n = A080806 (n + 1)

theorem P3674201817425840537.correct : P3674201817425840537.Spec := by
  intro n
  simp only [A080806, Nat.add_sub_cancel]

end A080806

/-! ## A080806.P12448881141883170055

`2*A077288(n)+1`
-/

namespace A080806.P12448881141883170055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A077288 n + 1

end

end A080806.P12448881141883170055

namespace A080806

/-- `2*A077288(n)+1` -/
def P12448881141883170055.Spec : Prop :=
  ∀ n, P12448881141883170055.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12448881141883170055.correct : P12448881141883170055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P12448881141883170055.a, A080806.P3674201817425840537.a] [A077288, A077288.P17818442123973628716.a]

end A080806

/-! ## A080806.P12670285815812537965

`2*A181442(n)-1`
-/

namespace A080806.P12670285815812537965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181442 n - 1

end

end A080806.P12670285815812537965

namespace A080806

/-- `2*A181442(n)-1` -/
def P12670285815812537965.Spec : Prop :=
  ∀ n, P12670285815812537965.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12670285815812537965.correct : P12670285815812537965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P12670285815812537965.a, A080806.P3674201817425840537.a] [A181442, A181442.P7107322903478687717.a]

end A080806

/-! ## A080806.P2041800329012100809

`A131093(∑[gcd(2, n+1)])`
-/

namespace A080806.P2041800329012100809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131093 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080806.P2041800329012100809

namespace A080806

/-- `A131093(∑[gcd(2, n+1)])` -/
def P2041800329012100809.Spec : Prop :=
  ∀ n, P2041800329012100809.a n = A080806 (n + 1)

end A080806

/-! ## A080806.P16074670917036716974

`A181442(n)+A077288(n)`
-/

namespace A080806.P16074670917036716974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181442 n + A077288 n

end

end A080806.P16074670917036716974

namespace A080806

/-- `A181442(n)+A077288(n)` -/
def P16074670917036716974.Spec : Prop :=
  ∀ n, P16074670917036716974.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16074670917036716974.correct : P16074670917036716974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P16074670917036716974.a, A080806.P3674201817425840537.a] [A077288, A077288.P17818442123973628716.a, A181442, A181442.P7107322903478687717.a]

end A080806

/-! ## A080806.P703395600448412567

`Δ[A041007(n)-A080872(n)]`
-/

namespace A080806.P703395600448412567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041007 n - A080872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080806.P703395600448412567

namespace A080806

/-- `Δ[A041007(n)-A080872(n)]` -/
def P703395600448412567.Spec : Prop :=
  ∀ n, P703395600448412567.a n = A080806 (n + 1)

end A080806

/-! ## A080806.P13845991030644038577

`A233450(n+2)-A077291(n)`
-/

namespace A080806.P13845991030644038577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 2) - A077291 n

end

end A080806.P13845991030644038577

namespace A080806

/-- `A233450(n+2)-A077291(n)` -/
def P13845991030644038577.Spec : Prop :=
  ∀ n, P13845991030644038577.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13845991030644038577.correct : P13845991030644038577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P13845991030644038577.a, A080806.P3674201817425840537.a] [A077291, A077291.P18405443492975437405.a, A233450, A233450.P5186238525161446861.a]

end A080806

/-! ## A080806.P5364584445943536899

`Δ[A080873(n+1)-A080874(n)]`
-/

namespace A080806.P5364584445943536899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 1) - A080874 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080806.P5364584445943536899

namespace A080806

/-- `Δ[A080873(n+1)-A080874(n)]` -/
def P5364584445943536899.Spec : Prop :=
  ∀ n, P5364584445943536899.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5364584445943536899.correct : P5364584445943536899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P5364584445943536899.f1, A080806.P5364584445943536899.a, A080806.P3674201817425840537.a] [A080873, A080873.P4260100937000409475.a, A080874, A080874.P2681462505490945935.a]

end A080806

/-! ## A080806.P14985501273344487588

`A165517(n+1)+1-A077291(n)`
-/

namespace A080806.P14985501273344487588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165517 (n + 1) + (1 - A077291 n)

end

end A080806.P14985501273344487588

namespace A080806

/-- `A165517(n+1)+1-A077291(n)` -/
def P14985501273344487588.Spec : Prop :=
  ∀ n, P14985501273344487588.a n = A080806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14985501273344487588.correct : P14985501273344487588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P14985501273344487588.a, A080806.P3674201817425840537.a] [A077291, A077291.P18405443492975437405.a, A165517, A165517.P10357588564748643786.a]

end A080806

/-! ## A080806.P15916195120159043460

`(A080872(n+1)+A080872(n))/2`
-/

namespace A080806.P15916195120159043460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080872 (n + 1) + A080872 n : ℚ) / 2

end

end A080806.P15916195120159043460

namespace A080806

/-- `(A080872(n+1)+A080872(n))/2` -/
def P15916195120159043460.Spec : Prop :=
  ∀ n, P15916195120159043460.a n = (A080806 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15916195120159043460.correct : P15916195120159043460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P15916195120159043460.a, A080806.P3674201817425840537.a] [A080872, A080872.P4709834132088589509.a]

end A080806

/-! ## A080806.P13597545776828320478

`(A129445(n+1)+A074061(n))/2`
-/

namespace A080806.P13597545776828320478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129445 (n + 1) + A074061 n : ℚ) / 2

end

end A080806.P13597545776828320478

namespace A080806

/-- `(A129445(n+1)+A074061(n))/2` -/
def P13597545776828320478.Spec : Prop :=
  ∀ n, P13597545776828320478.a n = (A080806 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13597545776828320478.correct : P13597545776828320478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080806] [A080806.P13597545776828320478.a, A080806.P3674201817425840537.a] [A074061, A074061.P9174633497465309769.a, A129445, A129445.P7630243299878493607.a]

end A080806

/-!
# A080808: a(1) = 4, a(n)= smallest n-th power obtained by inserting digits anywhere in a(n-1).

The programs for A080808, there is no canonical definition to state claims against.
-/

/-! ## A080808.P5162553058932420670

`A097661(n+1)^(n+1)`
-/

namespace A080808.P5162553058932420670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097661 (n + 1) ^ (n + 1)

end

end A080808.P5162553058932420670

/-!
# A080812: a(1) = 9, a(n)= smallest n-th power obtained by inserting digits anywhere in a(n-1).

The programs for A080812, there is no canonical definition to state claims against.
-/

/-! ## A080812.P15880429619949160069

`A080808(n+1)+A007954(A319888(n+1))`
-/

namespace A080812.P15880429619949160069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080808 (n + 1) + A007954 (A319888 (n + 1)).toNat

end

end A080812.P15880429619949160069

/-!
# A080813: Lexicographically largest overlap-free binary sequence.

The programs for A080813, the canonical program `A080813.P10164319532213098643` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080813 has offset 1).

The definition of A080813 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080813.P14409938367622553549

`1-A308901(1+n)`
-/

namespace A080813.P14409938367622553549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A308901 (1 + n)

end

end A080813.P14409938367622553549

namespace A080813

/-- `1-A308901(1+n)` -/
def P14409938367622553549.Spec : Prop :=
  ∀ n, P14409938367622553549.a n = A080813 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14409938367622553549.correct : P14409938367622553549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080813] [A080813.P14409938367622553549.a, A080813.P10164319532213098643.a] [A000120, A000120.P2816527436160941581.a, A008574, A008574.P1300280032690682112.a, A308901, A308901.P3778579934493563837.a, A005187, A005187.P3874015513960485494.a]

end A080813

/-! ## A080813.P2920908016510659427

`xor(1, A308901(n+1))`
-/

namespace A080813.P2920908016510659427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A308901 (n + 1))

end

end A080813.P2920908016510659427

namespace A080813

/-- `xor(1, A308901(n+1))` -/
def P2920908016510659427.Spec : Prop :=
  ∀ n, P2920908016510659427.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P6054436056531530840

`xor(3, A308901(abs(2*n-abs(1-n))))-2`
-/

namespace A080813.P6054436056531530840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A308901 |((2 * n : ℤ) - |1 - (n : ℤ)|)|.toNat) - 2

end

end A080813.P6054436056531530840

namespace A080813

/-- `xor(3, A308901(abs(2*n-abs(1-n))))-2` -/
def P6054436056531530840.Spec : Prop :=
  ∀ n, P6054436056531530840.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P12220684738255296886

`A254377(abs(10-A004273(n)))`
-/

namespace A080813.P12220684738255296886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 |10 - A004273 n|.toNat

end

end A080813.P12220684738255296886

namespace A080813

/-- `A254377(abs(10-A004273(n)))` -/
def P12220684738255296886.Spec : Prop :=
  ∀ n, P12220684738255296886.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P15462826852589102415

`A000007(n*A308901(n+1))`
-/

namespace A080813.P15462826852589102415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ((n : ℤ) * A308901 (n + 1)).toNat

end

end A080813.P15462826852589102415

namespace A080813

/-- `A000007(n*A308901(n+1))` -/
def P15462826852589102415.Spec : Prop :=
  ∀ n, P15462826852589102415.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P10164319532213098643

`A000120(A008574(n)%(n+2))%2`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080813

/-- `A000120(A008574(n)%(n+2))%2` -/
def P10164319532213098643.Spec : Prop :=
  ∀ n, P10164319532213098643.a n = A080813 (n + 1)

theorem P10164319532213098643.correct : P10164319532213098643.Spec := by
  intro n
  simp only [A080813, Nat.add_sub_cancel]

end A080813

/-! ## A080813.P15583964453747516213

`C(A007318(n), A308901(n+1)+A007318(n))`
-/

namespace A080813.P15583964453747516213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007318 n).toNat (A308901 (n + 1) + A007318 n).toNat

end

end A080813.P15583964453747516213

namespace A080813

/-- `C(A007318(n), A308901(n+1)+A007318(n))` -/
def P15583964453747516213.Spec : Prop :=
  ∀ n, (P15583964453747516213.a n : ℤ) = A080813 (n + 1)

end A080813

/-! ## A080813.P13635409612703136131

`A010060((n+1)²%A241749(n))`
-/

namespace A080813.P13635409612703136131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Int.tmod ((n + 1) ^ 2 : ℤ) (A241749 n)).toNat

end

end A080813.P13635409612703136131

namespace A080813

/-- `A010060((n+1)²%A241749(n))` -/
def P13635409612703136131.Spec : Prop :=
  ∀ n, P13635409612703136131.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P5502155714254275099

`A010059(abs(10-A004273(n)))`
-/

namespace A080813.P5502155714254275099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 |10 - A004273 n|.toNat

end

end A080813.P5502155714254275099

namespace A080813

/-- `A010059(abs(10-A004273(n)))` -/
def P5502155714254275099.Spec : Prop :=
  ∀ n, P5502155714254275099.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P4741313763686322088

`(A000120(abs(10-A004273(n)))+1)%2`
-/

namespace A080813.P4741313763686322088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 |10 - A004273 n|.toNat + 1) 2

end

end A080813.P4741313763686322088

namespace A080813

/-- `(A000120(abs(10-A004273(n)))+1)%2` -/
def P4741313763686322088.Spec : Prop :=
  ∀ n, P4741313763686322088.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P7561725106944213960

`A159782((2*n+1)*A308901(n+1))`
-/

namespace A080813.P7561725106944213960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159782 ((2 * n + 1 : ℤ) * A308901 (n + 1)).toNat

end

end A080813.P7561725106944213960

namespace A080813

/-- `A159782((2*n+1)*A308901(n+1))` -/
def P7561725106944213960.Spec : Prop :=
  ∀ n, P7561725106944213960.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P4298711695432458720

`A000035(A308901(n+1)+2*n+1)`
-/

namespace A080813.P4298711695432458720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A308901 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A080813.P4298711695432458720

namespace A080813

/-- `A000035(A308901(n+1)+2*n+1)` -/
def P4298711695432458720.Spec : Prop :=
  ∀ n, P4298711695432458720.a n = A080813 (n + 1)

end A080813

/-! ## A080813.P1776941975441929471

`C(A000108(n), A308901(n+1)+A000108(n))`
-/

namespace A080813.P1776941975441929471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000108 n).toNat (A308901 (n + 1) + A000108 n).toNat

end

end A080813.P1776941975441929471

namespace A080813

/-- `C(A000108(n), A308901(n+1)+A000108(n))` -/
def P1776941975441929471.Spec : Prop :=
  ∀ n, (P1776941975441929471.a n : ℤ) = A080813 (n + 1)

end A080813

/-!
# A080814: Successive words in the formal D0L language that produces the Thue-Morse sequence A001285 (start with 1, map 1 -> 12, 2 -> 21).

The programs for A080814, there is no canonical definition to state claims against.
-/

/-! ## A080814.P4624309371107803533

`A225188(∑[A046930(n+2)])`
-/

namespace A080814.P4624309371107803533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046930 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225188 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080814.P4624309371107803533

/-!
# A080815: Successive strings in the construction of the Thue-Morse sequence A001285.

The programs for A080815, there is no canonical definition to state claims against.
-/

/-! ## A080815.P10928832567473482650

`A225188(∑[A046930(n+1)])`
-/

namespace A080815.P10928832567473482650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046930 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225188 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080815.P10928832567473482650

/-!
# A080816: Triangle read by rows in which n-th row gives trajectory of n (omitting n itself) under the map k -> k+1 if k odd, k -> k/2 if k even.

The programs for A080816, there is no canonical definition to state claims against.
-/

/-! ## A080816.P17288154473458199803

`A046951(A000040(∑[∑[n+10]])+1)`
-/

namespace A080816.P17288154473458199803
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 10

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A000040 (∑ j ∈ Finset.range (n + 1), f1 j) + 1).toNat

end

end A080816.P17288154473458199803

/-!
# A080817: Leading diagonal of triangle in A080818.

The programs for A080817, the canonical program `A080817.P14735791595344315394` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080817 has offset 1).

The definition of A080817 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080817.P14735791595344315394

`ceil(sqrt((n+1)*(n+2)/2))²-(n+1)*n/2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080817

/-- `ceil(sqrt((n+1)*(n+2)/2))²-(n+1)*n/2` -/
def P14735791595344315394.Spec : Prop :=
  ∀ n, P14735791595344315394.a n = (A080817 (n + 1) : ℚ)

end A080817

/-! ## A080817.P763396068734847068

`∑[Δ[A175032(n)]+1]`
-/

namespace A080817.P763396068734847068
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175032 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080817.P763396068734847068

namespace A080817

/-- `∑[Δ[A175032(n)]+1]` -/
def P763396068734847068.Spec : Prop :=
  ∀ n, P763396068734847068.a n = A080817 (n + 1)

end A080817

/-! ## A080817.P5790077272419507280

`A080820(A214857(A175032(n+1)+n))`
-/

namespace A080817.P5790077272419507280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080820 (A214857 (A175032 (n + 1) + (n : ℤ)).toNat).toNat

end

end A080817.P5790077272419507280

namespace A080817

/-- `A080820(A214857(A175032(n+1)+n))` -/
def P5790077272419507280.Spec : Prop :=
  ∀ n, P5790077272419507280.a n = A080817 (n + 1)

end A080817

/-! ## A080817.P10322281134488084218

`A080818(∑[n+1])`
-/

namespace A080817.P10322281134488084218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080818 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080817.P10322281134488084218

namespace A080817

/-- `A080818(∑[n+1])` -/
def P10322281134488084218.Spec : Prop :=
  ∀ n, P10322281134488084218.a n = A080817 (n + 1)

end A080817

/-! ## A080817.P3737394606408694145

`∑[Δ[A068527(C(n+1, 2))]+1]`
-/

namespace A080817.P3737394606408694145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (Nat.choose (n + 1) 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080817.P3737394606408694145

namespace A080817

/-- `∑[Δ[A068527(C(n+1, 2))]+1]` -/
def P3737394606408694145.Spec : Prop :=
  ∀ n, P3737394606408694145.a n = A080817 (n + 1)

end A080817

/-! ## A080817.P3835785829597945222

`∑[Δ[A048761(A000217(n))]-n]`
-/

namespace A080817.P3835785829597945222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048761 (A000217 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080817.P3835785829597945222

namespace A080817

/-- `∑[Δ[A048761(A000217(n))]-n]` -/
def P3835785829597945222.Spec : Prop :=
  ∀ n, P3835785829597945222.a n = A080817 (n + 1)

end A080817

/-!
# A080818: Triangle read by rows in which the n-th row contains n distinct numbers whose sum is the smallest square.

The programs for A080818, the canonical program `A080818.P16206206201295920908` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080818 has offset 1).

The definition of A080818 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080818.P15854021081042191885

`A068527(A127773(n+1))+col(n)+1`
-/

namespace A080818.P15854021081042191885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A127773 (n + 1)).toNat + (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A080818.P15854021081042191885

namespace A080818

/-- `A068527(A127773(n+1))+col(n)+1` -/
def P15854021081042191885.Spec : Prop :=
  ∀ n, P15854021081042191885.a n = A080818 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15854021081042191885.correct : P15854021081042191885.Spec := by
  intro n
  simp only [A080818, Nat.add_sub_cancel, A080818.P15854021081042191885.a, A080818.P16206206201295920908.a, A002260, A002260.P9170571874073898642.a, A068527, A068527.P16594543609173014161.a, A127773, A127773.P9937400391671782841.f3, A127773.P9937400391671782841.f2, A127773.P9937400391671782841.f1, A127773.P9937400391671782841.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A080818

/-! ## A080818.P16206206201295920908

`A068527(A127773(n+1))+A002260(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080818

/-- `A068527(A127773(n+1))+A002260(n+1)` -/
def P16206206201295920908.Spec : Prop :=
  ∀ n, P16206206201295920908.a n = A080818 (n + 1)

theorem P16206206201295920908.correct : P16206206201295920908.Spec := by
  intro n
  simp only [A080818, Nat.add_sub_cancel]

end A080818

/-! ## A080818.P11519916675649245556

`A068527(A127773(n+1))+A002262(n)+1`
-/

namespace A080818.P11519916675649245556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A127773 (n + 1)).toNat + (A002262 n + 1)

end

end A080818.P11519916675649245556

namespace A080818

/-- `A068527(A127773(n+1))+A002262(n)+1` -/
def P11519916675649245556.Spec : Prop :=
  ∀ n, P11519916675649245556.a n = A080818 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11519916675649245556.correct : P11519916675649245556.Spec := by
  intro n
  simp only [A080818, Nat.add_sub_cancel, A080818.P11519916675649245556.a, A080818.P16206206201295920908.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A068527, A068527.P16594543609173014161.a, A127773, A127773.P9937400391671782841.f3, A127773.P9937400391671782841.f2, A127773.P9937400391671782841.f1, A127773.P9937400391671782841.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A080818

/-! ## A080818.P7071564671692607575

`A068527(A127773(n+1))+1-A057944(n)+n`
-/

namespace A080818.P7071564671692607575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A127773 (n + 1)).toNat + (1 - A057944 n + (n : ℤ))

end

end A080818.P7071564671692607575

namespace A080818

/-- `A068527(A127773(n+1))+1-A057944(n)+n` -/
def P7071564671692607575.Spec : Prop :=
  ∀ n, P7071564671692607575.a n = A080818 (n + 1)

end A080818

/-! ## A080818.P8343919839251163830

`A068527(A127773(n+1))+A004736(A038722(n+1))`
-/

namespace A080818.P8343919839251163830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A127773 (n + 1)).toNat + A004736 (A038722 (n + 1)).toNat

end

end A080818.P8343919839251163830

namespace A080818

/-- `A068527(A127773(n+1))+A004736(A038722(n+1))` -/
def P8343919839251163830.Spec : Prop :=
  ∀ n, P8343919839251163830.a n = A080818 (n + 1)

end A080818

/-! ## A080818.P14186748725033012477

`A122197(A189151(n+1))+A068527(A127773(n+1))`
-/

namespace A080818.P14186748725033012477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122197 (A189151 (n + 1)).toNat + A068527 (A127773 (n + 1)).toNat

end

end A080818.P14186748725033012477

namespace A080818

/-- `A122197(A189151(n+1))+A068527(A127773(n+1))` -/
def P14186748725033012477.Spec : Prop :=
  ∀ n, P14186748725033012477.a n = A080818 (n + 1)

end A080818

/-! ## A080818.P9970687893610521628

`A068527(A127773(n+1))+A000005(A059268(n))`
-/

namespace A080818.P9970687893610521628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A127773 (n + 1)).toNat + A000005 (A059268 n).toNat

end

end A080818.P9970687893610521628

namespace A080818

/-- `A068527(A127773(n+1))+A000005(A059268(n))` -/
def P9970687893610521628.Spec : Prop :=
  ∀ n, P9970687893610521628.a n = A080818 (n + 1)

end A080818

/-!
# A080819: Row sums from triangle in A080818.

The programs for A080819, the canonical program `A080819.P1687394603607133439` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080819 has offset 1).

The definition of A080819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080819.P1687394603607133439

`ceil(sqrt((n+1)*(n+2)/2))²`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080819

/-- `ceil(sqrt((n+1)*(n+2)/2))²` -/
def P1687394603607133439.Spec : Prop :=
  ∀ n, P1687394603607133439.a n = A080819 (n + 1)

theorem P1687394603607133439.correct : P1687394603607133439.Spec := by
  intro n
  simp only [A080819, Nat.add_sub_cancel]

end A080819

/-! ## A080819.P1813237602854835169

`∑[char[row(n²)]]²`
-/

namespace A080819.P1813237602854835169
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n ^ 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A080819.P1813237602854835169

namespace A080819

/-- `∑[char[row(n²)]]²` -/
def P1813237602854835169.Spec : Prop :=
  ∀ n, (P1813237602854835169.a n : ℤ) = A080819 (n + 1)

end A080819

/-! ## A080819.P3815895549791035963

`ceil(sqrt(C(2+n, 2)))²`
-/

namespace A080819.P3815895549791035963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.choose (2 + n) 2 : ℝ)⌉ ^ 2

end

end A080819.P3815895549791035963

namespace A080819

/-- `ceil(sqrt(C(2+n, 2)))²` -/
def P3815895549791035963.Spec : Prop :=
  ∀ n, P3815895549791035963.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P8440539351543185677

`ceil(sqrt(C(n+2, 2)))^2`
-/

namespace A080819.P8440539351543185677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.choose (n + 2) 2 : ℝ)⌉ ^ 2

end

end A080819.P8440539351543185677

namespace A080819

/-- `ceil(sqrt(C(n+2, 2)))^2` -/
def P8440539351543185677.Spec : Prop :=
  ∀ n, P8440539351543185677.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P9165466483167956870

`floor(-sqrt(C(n+2, 2)))²`
-/

namespace A080819.P9165466483167956870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊-Real.sqrt (Nat.choose (n + 2) 2 : ℝ)⌋ ^ 2

end

end A080819.P9165466483167956870

namespace A080819

/-- `floor(-sqrt(C(n+2, 2)))²` -/
def P9165466483167956870.Spec : Prop :=
  ∀ n, P9165466483167956870.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P17742482034807159936

`ceil(sqrt(∑[n]-xor(n, -1)))²`
-/

namespace A080819.P17742482034807159936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - Int.xor (n : ℤ) (-1) : ℝ)⌉ ^ 2

end

end A080819.P17742482034807159936

namespace A080819

/-- `ceil(sqrt(∑[n]-xor(n, -1)))²` -/
def P17742482034807159936.Spec : Prop :=
  ∀ n, P17742482034807159936.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P10624166869655920509

`root(ceil(sqrt(C(n+2, 2))), 1/2)`
-/

namespace A080819.P10624166869655920509
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (⌈Real.sqrt (Nat.choose (n + 2) 2 : ℝ)⌉ : ℝ) ^ (1 / ((1 : ℚ) / 2 : ℝ))

end

end A080819.P10624166869655920509

namespace A080819

/-- `root(ceil(sqrt(C(n+2, 2))), 1/2)` -/
def P10624166869655920509.Spec : Prop :=
  ∀ n, P10624166869655920509.a n = (A080819 (n + 1) : ℝ)

end A080819

/-! ## A080819.P2476887322971457197

`ceil(sqrt(∑[a(n-1)+1]))²` with `a(0)=1`
-/

namespace A080819.P2476887322971457197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉ ^ 2

end

end A080819.P2476887322971457197

namespace A080819

/-- `ceil(sqrt(∑[a(n-1)+1]))²` -/
def P2476887322971457197.Spec : Prop :=
  ∀ n, P2476887322971457197.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P6000190547481502308

`ceil(sqrt(tan(3)+∑[n+1]))^2`
-/

namespace A080819.P6000190547481502308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.tan (3 : ℝ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))⌉ ^ 2

end

end A080819.P6000190547481502308

namespace A080819

/-- `ceil(sqrt(tan(3)+∑[n+1]))^2` -/
def P6000190547481502308.Spec : Prop :=
  ∀ n, P6000190547481502308.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P5021984694459457873

`and(-3, floor(-sqrt(∑[n+1]))²)`
-/

namespace A080819.P5021984694459457873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (⌊-Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌋ ^ 2)

end

end A080819.P5021984694459457873

namespace A080819

/-- `and(-3, floor(-sqrt(∑[n+1]))²)` -/
def P5021984694459457873.Spec : Prop :=
  ∀ n, P5021984694459457873.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P11745362079045349736

`A080817(n+1)+∑[n]`
-/

namespace A080819.P11745362079045349736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080817 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080819.P11745362079045349736

namespace A080819

/-- `A080817(n+1)+∑[n]` -/
def P11745362079045349736.Spec : Prop :=
  ∀ n, P11745362079045349736.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P18393675799075411144

`A000290(ceil(sqrt(∑[n+1])))`
-/

namespace A080819.P18393675799075411144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉.toNat

end

end A080819.P18393675799075411144

namespace A080819

/-- `A000290(ceil(sqrt(∑[n+1])))` -/
def P18393675799075411144.Spec : Prop :=
  ∀ n, P18393675799075411144.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P3867515634156397014

`∑[Δ[A175032(n)]+1+n]`
-/

namespace A080819.P3867515634156397014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175032 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080819.P3867515634156397014

namespace A080819

/-- `∑[Δ[A175032(n)]+1+n]` -/
def P3867515634156397014.Spec : Prop :=
  ∀ n, P3867515634156397014.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P17494002089934031704

`A175032(n+1)+∑[n+1]`
-/

namespace A080819.P17494002089934031704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175032 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080819.P17494002089934031704

namespace A080819

/-- `A175032(n+1)+∑[n+1]` -/
def P17494002089934031704.Spec : Prop :=
  ∀ n, P17494002089934031704.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P13706250747327822950

`A080820(n+1)*A080820(n+1)`
-/

namespace A080819.P13706250747327822950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080820 (n + 1) * A080820 (n + 1)

end

end A080819.P13706250747327822950

namespace A080819

/-- `A080820(n+1)*A080820(n+1)` -/
def P13706250747327822950.Spec : Prop :=
  ∀ n, P13706250747327822950.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P5482193278955164245

`fp[fp[sqrt(∑[n+1])]]²`
-/

namespace A080819.P5482193278955164245
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2

end

end A080819.P5482193278955164245

namespace A080819

/-- `fp[fp[sqrt(∑[n+1])]]²` -/
def P5482193278955164245.Spec : Prop :=
  ∀ n, (P5482193278955164245.a n : ℤ) = A080819 (n + 1)

end A080819

/-! ## A080819.P8601042094446199963

`fp[fp[sqrt(∑[n])]-1]²`
-/

namespace A080819.P8601042094446199963
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0 : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 ^ 2

end

end A080819.P8601042094446199963

namespace A080819

/-- `fp[fp[sqrt(∑[n])]-1]²` -/
def P8601042094446199963.Spec : Prop :=
  ∀ n, (P8601042094446199963.a n : ℤ) = A080819 (n + 1)

end A080819

/-! ## A080819.P12995348031138940245

`A048761(∑[n+1])`
-/

namespace A080819.P12995348031138940245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048761 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080819.P12995348031138940245

namespace A080819

/-- `A048761(∑[n+1])` -/
def P12995348031138940245.Spec : Prop :=
  ∀ n, P12995348031138940245.a n = A080819 (n + 1)

end A080819

/-! ## A080819.P15462923142983432865

`A080818(A000217(n+1))+A000217(n)`
-/

namespace A080819.P15462923142983432865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080818 (A000217 (n + 1)).toNat + A000217 n

end

end A080819.P15462923142983432865

namespace A080819

/-- `A080818(A000217(n+1))+A000217(n)` -/
def P15462923142983432865.Spec : Prop :=
  ∀ n, P15462923142983432865.a n = A080819 (n + 1)

end A080819

/-!
# A080820: Least m such that m^2 >= n*(n+1)/2.

The programs for A080820, the canonical program `A080820.P3405857355669494182` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080820 has offset 1).

The definition of A080820 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080820.P17657544528802132944

`ceil(sqrt((n+1)*(n+2)/2))`
-/

namespace A080820.P17657544528802132944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (((n + 1) * (n + 2) : ℚ) / 2 : ℝ)⌉

end

end A080820.P17657544528802132944

namespace A080820

/-- `ceil(sqrt((n+1)*(n+2)/2))` -/
def P17657544528802132944.Spec : Prop :=
  ∀ n, P17657544528802132944.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P3405857355669494182

`A080819(n+1)^(1/2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080820

/-- `A080819(n+1)^(1/2)` -/
def P3405857355669494182.Spec : Prop :=
  ∀ n, P3405857355669494182.a n = (A080820 (n + 1) : ℝ)

end A080820

/-! ## A080820.P6101188707254978501

`∑[char[row(n²)]]`
-/

namespace A080820.P6101188707254978501
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n ^ 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080820.P6101188707254978501

namespace A080820

/-- `∑[char[row(n²)]]` -/
def P6101188707254978501.Spec : Prop :=
  ∀ n, (P6101188707254978501.a n : ℤ) = A080820 (n + 1)

end A080820

/-! ## A080820.P3916203179967139957

`ceil(sqrt(C(2+n, 2)))`
-/

namespace A080820.P3916203179967139957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Nat.choose (2 + n) 2 : ℝ)⌉

end

end A080820.P3916203179967139957

namespace A080820

/-- `ceil(sqrt(C(2+n, 2)))` -/
def P3916203179967139957.Spec : Prop :=
  ∀ n, P3916203179967139957.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P17942475596299410661

`ceil(root(C(n+2, 2), 2))`
-/

namespace A080820.P17942475596299410661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + 2) 2 : ℝ) ^ (1 / (2 : ℝ))⌉

end

end A080820.P17942475596299410661

namespace A080820

/-- `ceil(root(C(n+2, 2), 2))` -/
def P17942475596299410661.Spec : Prop :=
  ∀ n, P17942475596299410661.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P5498522903533194722

`fp[fp[sqrt(C(n+2, 2))]]`
-/

namespace A080820.P5498522903533194722
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.choose (n + 2) 2 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A080820.P5498522903533194722

namespace A080820

/-- `fp[fp[sqrt(C(n+2, 2))]]` -/
def P5498522903533194722.Spec : Prop :=
  ∀ n, (P5498522903533194722.a n : ℤ) = A080820 (n + 1)

end A080820

/-! ## A080820.P12108440152559173423

`∑[char[fp[sqrt(∑[n+1])]]]`
-/

namespace A080820.P12108440152559173423
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∑ j ∈ Finset.range (n + 1), f4 j : ℕ) : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080820.P12108440152559173423

namespace A080820

/-- `∑[char[fp[sqrt(∑[n+1])]]]` -/
def P12108440152559173423.Spec : Prop :=
  ∀ n, (P12108440152559173423.a n : ℤ) = A080820 (n + 1)

end A080820

/-! ## A080820.P3895406598010403340

`comp[row(n²)+n]-n`
-/

namespace A080820.P3895406598010403340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n ^ 2) + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A080820.P3895406598010403340

namespace A080820

/-- `comp[row(n²)+n]-n` -/
def P3895406598010403340.Spec : Prop :=
  ∀ n, P3895406598010403340.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P1067490106407023327

`ceil(sqrt(∑[1+a(n-1)]))` with `a(0)=1`
-/

namespace A080820.P1067490106407023327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉

end

end A080820.P1067490106407023327

namespace A080820

/-- `ceil(sqrt(∑[1+a(n-1)]))` -/
def P1067490106407023327.Spec : Prop :=
  ∀ n, P1067490106407023327.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P9989326620099684267

`ceil(sqrt(∑[gcd(n+1, n+1)]))`
-/

namespace A080820.P9989326620099684267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉

end

end A080820.P9989326620099684267

namespace A080820

/-- `ceil(sqrt(∑[gcd(n+1, n+1)]))` -/
def P9989326620099684267.Spec : Prop :=
  ∀ n, P9989326620099684267.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P14309886903426102183

`ceil(sqrt(∑[or(n+1, n+1)]))`
-/

namespace A080820.P14309886903426102183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n + 1) (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉

end

end A080820.P14309886903426102183

namespace A080820

/-- `ceil(sqrt(∑[or(n+1, n+1)]))` -/
def P14309886903426102183.Spec : Prop :=
  ∀ n, P14309886903426102183.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P1998185362244490262

`ceil(sqrt(∑[lcm(n, n)]+1+n))`
-/

namespace A080820.P1998185362244490262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j + 1 + n : ℕ) : ℝ)⌉

end

end A080820.P1998185362244490262

namespace A080820

/-- `ceil(sqrt(∑[lcm(n, n)]+1+n))` -/
def P1998185362244490262.Spec : Prop :=
  ∀ n, P1998185362244490262.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P14088423144101866652

`ceil(tan(asin(ratio[ratio[2*n+1]])))`
-/

namespace A080820.P14088423144101866652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (Real.arcsin (f1 (n + 1) / f1 n : ℝ))⌉

end

end A080820.P14088423144101866652

namespace A080820

/-- `ceil(tan(asin(ratio[ratio[2*n+1]])))` -/
def P14088423144101866652.Spec : Prop :=
  ∀ n, P14088423144101866652.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P14054950351987185691

`ceil(cot(acos(ratio[ratio[2*n+1]])))`
-/

namespace A080820.P14054950351987185691
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Real.arccos (f1 (n + 1) / f1 n : ℝ))⌉

end

end A080820.P14054950351987185691

namespace A080820

/-- `ceil(cot(acos(ratio[ratio[2*n+1]])))` -/
def P14054950351987185691.Spec : Prop :=
  ∀ n, P14054950351987185691.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P330311252399827594

`floor(sqrt(C(n+2, 2)-1))+1`
-/

namespace A080820.P330311252399827594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt ((Nat.choose (n + 2) 2 : ℤ) - 1) + 1

end

end A080820.P330311252399827594

namespace A080820

/-- `floor(sqrt(C(n+2, 2)-1))+1` -/
def P330311252399827594.Spec : Prop :=
  ∀ n, P330311252399827594.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P4352308454185515965

`round(sqrt(∑[n+1]+a(n-1)))` with `a(0)=1`
-/

namespace A080820.P4352308454185515965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + a (n - 1) : ℝ))

end

end A080820.P4352308454185515965

namespace A080820

/-- `round(sqrt(∑[n+1]+a(n-1)))` -/
def P4352308454185515965.Spec : Prop :=
  ∀ n, P4352308454185515965.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P15088643096999933451

`n+1-floor(∑[n]/(a(n-1)+n+1))` with `a(0)=1`
-/

namespace A080820.P15088643096999933451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) - ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 1) + (n + 1 : ℤ) : ℚ)⌋

end

end A080820.P15088643096999933451

namespace A080820

/-- `n+1-floor(∑[n]/(a(n-1)+n+1))` -/
def P15088643096999933451.Spec : Prop :=
  ∀ n, P15088643096999933451.a n = A080820 (n + 1)

end A080820

/-! ## A080820.P4215346509549631320

`sqrt(A080819(n+1))`
-/

namespace A080820.P4215346509549631320
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A080819 (n + 1) : ℝ)

end

end A080820.P4215346509549631320

namespace A080820

/-- `sqrt(A080819(n+1))` -/
def P4215346509549631320.Spec : Prop :=
  ∀ n, P4215346509549631320.a n = (A080820 (n + 1) : ℝ)

end A080820

/-! ## A080820.P9333101161927235380

`fp[A214857(n)-1]`
-/

namespace A080820.P9333101161927235380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214857 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A080820.P9333101161927235380

namespace A080820

/-- `fp[A214857(n)-1]` -/
def P9333101161927235380.Spec : Prop :=
  ∀ n, (P9333101161927235380.a n : ℤ) = A080820 (n + 1)

end A080820

/-! ## A080820.P4047702470011086481

`A186219(n+1)-n`
-/

namespace A080820.P4047702470011086481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186219 (n + 1) - (n : ℤ)

end

end A080820.P4047702470011086481

namespace A080820

/-- `A186219(n+1)-n` -/
def P4047702470011086481.Spec : Prop :=
  ∀ n, P4047702470011086481.a n = A080820 (n + 1)

end A080820

/-!
# A080821: Primes in the accumulated tally of steps in the x+1 problem: Repeat until 1 is reached: if x is even divide by 2, otherwise add 1.

The programs for A080821, the canonical program `A080821.P11448847452303854669` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080821 has offset 1).

The definition of A080821 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 942 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080821.P8695979750999730982

`p?[∑[A061313(n+1)]]`
-/

namespace A080821.P8695979750999730982
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061313 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080821.P8695979750999730982

namespace A080821

/-- `p?[∑[A061313(n+1)]]` -/
def P8695979750999730982.Spec : Prop :=
  ∀ n, P8695979750999730982.a n = A080821 (n + 1)

end A080821

/-! ## A080821.P1609535228349428242

`p?[∑[A119477(n+1)-1]]`
-/

namespace A080821.P1609535228349428242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119477 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080821.P1609535228349428242

namespace A080821

/-- `p?[∑[A119477(n+1)-1]]` -/
def P1609535228349428242.Spec : Prop :=
  ∀ n, P1609535228349428242.a n = A080821 (n + 1)

end A080821

/-! ## A080821.P11448847452303854669

`p?[A181132(n)+A001855(n+1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A080821

/-- `p?[A181132(n)+A001855(n+1)]` -/
def P11448847452303854669.Spec : Prop :=
  ∀ n, P11448847452303854669.a n = A080821 (n + 1)

theorem P11448847452303854669.correct : P11448847452303854669.Spec := by
  intro n
  simp only [A080821, Nat.add_sub_cancel]

end A080821

/-! ## A080821.P2311019192590555386

`p?[A083652(n)+A181132(n)-1]`
-/

namespace A080821.P2311019192590555386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083652 n + (A181132 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080821.P2311019192590555386

namespace A080821

/-- `p?[A083652(n)+A181132(n)-1]` -/
def P2311019192590555386.Spec : Prop :=
  ∀ n, P2311019192590555386.a n = A080821 (n + 1)

end A080821

/-! ## A080821.P9051739447524323810

`p?[∑[A056792(A054429(n+1))]]`
-/

namespace A080821.P9051739447524323810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056792 (A054429 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080821.P9051739447524323810

namespace A080821

/-- `p?[∑[A056792(A054429(n+1))]]` -/
def P9051739447524323810.Spec : Prop :=
  ∀ n, P9051739447524323810.a n = A080821 (n + 1)

end A080821

/-!
# A080822: Primes in A058633.

The programs for A080822, there is no canonical definition to state claims against.
-/

/-! ## A080822.P9355545959195029356

`p?[A058633(n+1)]`
-/

namespace A080822.P9355545959195029356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P9355545959195029356

/-! ## A080822.P13720324944894879286

`p?[∑[A006577(n+1)]]`
-/

namespace A080822.P13720324944894879286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P13720324944894879286

/-! ## A080822.P8311910124089247460

`p?[∑[A008908(n+1)-1]]`
-/

namespace A080822.P8311910124089247460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P8311910124089247460

/-! ## A080822.P13395141145025555660

`p?[A186701(n+1)-(n+1)]`
-/

namespace A080822.P13395141145025555660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186701 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P13395141145025555660

/-! ## A080822.P11086845457029211199

`p?[∑[A139399(2*(n+1))]+n]`
-/

namespace A080822.P11086845457029211199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P11086845457029211199

/-! ## A080822.P18221407773298775640

`p?[∑[A139399(4*(n+1))]]`
-/

namespace A080822.P18221407773298775640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (4 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080822.P18221407773298775640

/-! ## A080822.P9329655459840084320

`∩[A000040(n+1), A058633(n+1)]`
-/

namespace A080822.P9329655459840084320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P9329655459840084320

/-! ## A080822.P9550402609306342881

`∩[A004139(n+1), A058633(n+1)]`
-/

namespace A080822.P9550402609306342881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P9550402609306342881

/-! ## A080822.P10825681343594265654

`∩[A045319(n+1), A058633(n+1)]`
-/

namespace A080822.P10825681343594265654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P10825681343594265654

/-! ## A080822.P5195044081754005341

`∩[A045344(n+1), A058633(n+1)]`
-/

namespace A080822.P5195044081754005341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P5195044081754005341

/-! ## A080822.P803196740010253420

`∩[A051948(n+1), A058633(n+1)]`
-/

namespace A080822.P803196740010253420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P803196740010253420

/-! ## A080822.P3388180774791803960

`∩[A053813(n+1), A058633(n+1)]`
-/

namespace A080822.P3388180774791803960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P3388180774791803960

/-! ## A080822.P9479856245287784673

`∩[A058633(n+1), A064728(n+1)]`
-/

namespace A080822.P9479856245287784673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P9479856245287784673

/-! ## A080822.P5928478670288683665

`∩[A058633(n+1), A065091(n+1)]`
-/

namespace A080822.P5928478670288683665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P5928478670288683665

/-! ## A080822.P3004406730183986364

`∩[A058633(n+1), A070303(n+1)]`
-/

namespace A080822.P3004406730183986364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P3004406730183986364

/-! ## A080822.P15036318469409077102

`∩[A058633(n+1), A071621(n+1)]`
-/

namespace A080822.P15036318469409077102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P15036318469409077102

/-! ## A080822.P4803532468077855461

`∩[A058633(n+1), A075763(n+1)]`
-/

namespace A080822.P4803532468077855461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P4803532468077855461

/-! ## A080822.P10676087594400834068

`∩[A058633(n+1), A083249(n+1)]`
-/

namespace A080822.P10676087594400834068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P10676087594400834068

/-! ## A080822.P7717878594265839812

`∩[A058633(n+1), A106118(n+1)]`
-/

namespace A080822.P7717878594265839812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P7717878594265839812

/-! ## A080822.P10604432314889456781

`∩[A058633(n+1), A106119(n+1)]`
-/

namespace A080822.P10604432314889456781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080822.P10604432314889456781

/-!
# A080825: Triangle read by rows in which n-th row gives trajectory of n (omitting n itself) under the map k -> k-1 if k odd, k -> k/2 if k even.

The programs for A080825, there is no canonical definition to state claims against.
-/

/-! ## A080825.P16058776018056378170

`A340581(∑[A340285(n+4)])`
-/

namespace A080825.P16058776018056378170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340285 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340581 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080825.P16058776018056378170

/-! ## A080825.P3731484927247849043

`A123584(A330914(n+1)+4)`
-/

namespace A080825.P3731484927247849043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123584 (A330914 (n + 1) + 4).toNat

end

end A080825.P3731484927247849043

/-! ## A080825.P13605622852195689060

`A209279(lt[1, A268482(n+1)])`
-/

namespace A080825.P13605622852195689060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268482 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209279 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A080825.P13605622852195689060

/-! ## A080825.P4810589193344833938

`A082404(∑[A000045(A046643(n+1))])`
-/

namespace A080825.P4810589193344833938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A046643 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082404 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080825.P4810589193344833938

/-! ## A080825.P9807559972277050849

`A345116(A057546(n)+A054055(n))`
-/

namespace A080825.P9807559972277050849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345116 (A057546 n + A054055 n).toNat

end

end A080825.P9807559972277050849

/-!
# A080827: Rounded up staircase on natural numbers.

The programs for A080827, the canonical program `A080827.P6240030565834132494` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080827 has offset 1).

The definition of A080827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080827.P6240030565834132494

`floor((n+1)²/2)+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080827

/-- `floor((n+1)²/2)+1` -/
def P6240030565834132494.Spec : Prop :=
  ∀ n, P6240030565834132494.a n = A080827 (n + 1)

theorem P6240030565834132494.correct : P6240030565834132494.Spec := by
  intro n
  simp only [A080827, Nat.add_sub_cancel]

end A080827

/-! ## A080827.P3011236163845381763

`ogf((1+x-x^2+x^3)/(1-2x+2x^3-x^4))`
-/

namespace A080827.P3011236163845381763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 1] [1, -2, 0, 2, -1] n

end

end A080827.P3011236163845381763

namespace A080827

/-- `ogf((1+x-x^2+x^3)/(1-2x+2x^3-x^4))` -/
def P3011236163845381763.Spec : Prop :=
  ∀ n, P3011236163845381763.a n = A080827 (n + 1)

/-- Found by the tactic `generating_function_floor`. -/
theorem P3011236163845381763.correct : P3011236163845381763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080827, Nat.add_sub_cancel, A080827.P3011236163845381763.a, A080827.P6240030565834132494.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A080827

/-! ## A080827.P1546516310049138422

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=9`
-/

namespace A080827.P1546516310049138422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 9] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A080827.P1546516310049138422

namespace A080827

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P1546516310049138422.Spec : Prop :=
  ∀ n, P1546516310049138422.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P12709205614078060497

`or(1, ∑[or(1, n)])`
-/

namespace A080827.P12709205614078060497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080827.P12709205614078060497

namespace A080827

/-- `or(1, ∑[or(1, n)])` -/
def P12709205614078060497.Spec : Prop :=
  ∀ n, (P12709205614078060497.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P15276904813262628902

`∑[fp[xor(1, n)]]+1`
-/

namespace A080827.P15276904813262628902
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080827.P15276904813262628902

namespace A080827

/-- `∑[fp[xor(1, n)]]+1` -/
def P15276904813262628902.Spec : Prop :=
  ∀ n, (P15276904813262628902.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P14042824756259085096

`xor(1, ∑[fp[xor(1, n)]])`
-/

namespace A080827.P14042824756259085096
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080827.P14042824756259085096

namespace A080827

/-- `xor(1, ∑[fp[xor(1, n)]])` -/
def P14042824756259085096.Spec : Prop :=
  ∀ n, (P14042824756259085096.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P11035173768810264523

`ceil(cosh(log((n+1)²)))`
-/

namespace A080827.P11035173768810264523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log ((n + 1) ^ 2 : ℝ))⌉

end

end A080827.P11035173768810264523

namespace A080827

/-- `ceil(cosh(log((n+1)²)))` -/
def P11035173768810264523.Spec : Prop :=
  ∀ n, P11035173768810264523.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P15971889681562345763

`1+∑[n%2+n]`
-/

namespace A080827.P15971889681562345763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080827.P15971889681562345763

namespace A080827

/-- `1+∑[n%2+n]` -/
def P15971889681562345763.Spec : Prop :=
  ∀ n, (P15971889681562345763.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P4644762253637317389

`∑[and(1, n)+n]+1`
-/

namespace A080827.P4644762253637317389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080827.P4644762253637317389

namespace A080827

/-- `∑[and(1, n)+n]+1` -/
def P4644762253637317389.Spec : Prop :=
  ∀ n, (P4644762253637317389.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P12621872545585669952

`or(1, a(n-1)+n)` with `a(0)=1`
-/

namespace A080827.P12621872545585669952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (a (n - 1) + n)

end

end A080827.P12621872545585669952

namespace A080827

/-- `or(1, a(n-1)+n)` -/
def P12621872545585669952.Spec : Prop :=
  ∀ n, (P12621872545585669952.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P10446867925895432546

`or(1, ceil((n+1)²/2))`
-/

namespace A080827.P10446867925895432546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌈((n + 1) ^ 2 : ℚ) / 2⌉

end

end A080827.P10446867925895432546

namespace A080827

/-- `or(1, ceil((n+1)²/2))` -/
def P10446867925895432546.Spec : Prop :=
  ∀ n, P10446867925895432546.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P17968476769095301072

`round(or(1, (n+1)²)/2)`
-/

namespace A080827.P17968476769095301072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 1 ((n + 1) ^ 2) : ℚ) / 2)

end

end A080827.P17968476769095301072

namespace A080827

/-- `round(or(1, (n+1)²)/2)` -/
def P17968476769095301072.Spec : Prop :=
  ∀ n, P17968476769095301072.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P14805639674154085592

`∑[a(n-2)+2]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A080827.P14805639674154085592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080827.P14805639674154085592

namespace A080827

/-- `∑[a(n-2)+2]` -/
def P14805639674154085592.Spec : Prop :=
  ∀ n, (P14805639674154085592.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P512230244882965854

`(or(1, (n+1)²)+1)/2`
-/

namespace A080827.P512230244882965854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 ((n + 1) ^ 2) + 1 : ℚ) / 2

end

end A080827.P512230244882965854

namespace A080827

/-- `(or(1, (n+1)²)+1)/2` -/
def P512230244882965854.Spec : Prop :=
  ∀ n, P512230244882965854.a n = (A080827 (n + 1) : ℚ)

end A080827

/-! ## A080827.P17199792689331348211

`a(n-2)+2*n` with `a(0)=1, a(1)=3`
-/

namespace A080827.P17199792689331348211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 2 * n

end

end A080827.P17199792689331348211

namespace A080827

/-- `a(n-2)+2*n` -/
def P17199792689331348211.Spec : Prop :=
  ∀ n, (P17199792689331348211.a n : ℤ) = A080827 (n + 1)

end A080827

/-! ## A080827.P3454998070368200542

`ceil(C(n+2, 2)-n/2)`
-/

namespace A080827.P3454998070368200542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + 2) 2 : ℚ) - (n : ℚ) / 2⌉

end

end A080827.P3454998070368200542

namespace A080827

/-- `ceil(C(n+2, 2)-n/2)` -/
def P3454998070368200542.Spec : Prop :=
  ∀ n, P3454998070368200542.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P12120357107489792910

`round(C(n+2, 2)-n/2)`
-/

namespace A080827.P12120357107489792910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 2) 2 : ℚ) - (n : ℚ) / 2)

end

end A080827.P12120357107489792910

namespace A080827

/-- `round(C(n+2, 2)-n/2)` -/
def P12120357107489792910.Spec : Prop :=
  ∀ n, P12120357107489792910.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P1384679310063492489

`xor(1, ceil((n+2)*n/2))`
-/

namespace A080827.P1384679310063492489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ⌈(n + 2 : ℚ) * ((n : ℚ) / 2)⌉

end

end A080827.P1384679310063492489

namespace A080827

/-- `xor(1, ceil((n+2)*n/2))` -/
def P1384679310063492489.Spec : Prop :=
  ∀ n, P1384679310063492489.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P7617037364766981691

`ceil(record[((1-n)²+1)/2])`
-/

namespace A080827.P7617037364766981691
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 + 1 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A080827.P7617037364766981691

namespace A080827

/-- `ceil(record[((1-n)²+1)/2])` -/
def P7617037364766981691.Spec : Prop :=
  ∀ n, P7617037364766981691.a n = A080827 (n + 1)

end A080827

/-! ## A080827.P15882529756808343450

`round(record[((1-n)²+1)/2])`
-/

namespace A080827.P15882529756808343450
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 + 1 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A080827.P15882529756808343450

namespace A080827

/-- `round(record[((1-n)²+1)/2])` -/
def P15882529756808343450.Spec : Prop :=
  ∀ n, P15882529756808343450.a n = A080827 (n + 1)

end A080827

/-!
# A080829: Primes that terminate at 20,10,5 in the 3x-1 problem: Repeat, if x is even divide by 2 else multiply by 3 and subtract 1, until 5 is reached.

The programs for A080829, there is no canonical definition to state claims against.
-/

/-! ## A080829.P10742190233936192367

`p?[A039504(n+1)]`
-/

namespace A080829.P10742190233936192367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080829.P10742190233936192367

/-! ## A080829.P14897026179582405981

`filter[A039504(1+n), A010051(#)]`
-/

namespace A080829.P14897026179582405981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A080829.P14897026179582405981

/-! ## A080829.P10656055618942107050

`filter[A039504(1+n), A323152(#)]`
-/

namespace A080829.P10656055618942107050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A080829.P10656055618942107050

/-! ## A080829.P11270805187070753950

`filter[A039504(n+1), A323153(#)]`
-/

namespace A080829.P11270805187070753950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A080829.P11270805187070753950

/-! ## A080829.P16508724951387187964

`filter[A039504(n+1), A340371(#)]`
-/

namespace A080829.P16508724951387187964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A080829.P16508724951387187964

/-! ## A080829.P2479523263025328926

`filter[A039504(n+1), A353670(#)]`
-/

namespace A080829.P2479523263025328926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A080829.P2479523263025328926

/-! ## A080829.P1192510612767522702

`filter[A039504(n+1), A365716(#)]`
-/

namespace A080829.P1192510612767522702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A080829.P1192510612767522702

/-! ## A080829.P2880944594312584380

`filter[A039504(n+1), A379969(#)]`
-/

namespace A080829.P2880944594312584380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A080829.P2880944594312584380

/-! ## A080829.P16360502337315975810

`filter[A039504(n+1), A380467(#)]`
-/

namespace A080829.P16360502337315975810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A080829.P16360502337315975810

/-! ## A080829.P12790181081004024505

`∩[A000040(n+1), A039504(n+1)]`
-/

namespace A080829.P12790181081004024505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P12790181081004024505

/-! ## A080829.P1229994754860879144

`∩[A001751(n+1), A039504(n+1)]`
-/

namespace A080829.P1229994754860879144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P1229994754860879144

/-! ## A080829.P2815732180563261512

`∩[A006005(n+1), A039504(n+1)]`
-/

namespace A080829.P2815732180563261512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P2815732180563261512

/-! ## A080829.P2561701500386459078

`∩[A008578(n+1), A039504(n+1)]`
-/

namespace A080829.P2561701500386459078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P2561701500386459078

/-! ## A080829.P2907925524410353200

`∩[A039504(n+1), A045344(n+1)]`
-/

namespace A080829.P2907925524410353200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P2907925524410353200

/-! ## A080829.P16255309951343544322

`∩[A039504(n+1), A046022(n+1)]`
-/

namespace A080829.P16255309951343544322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P16255309951343544322

/-! ## A080829.P16441636108184579449

`∩[A039504(n+1), A051948(n+1)]`
-/

namespace A080829.P16441636108184579449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P16441636108184579449

/-! ## A080829.P11798105138218828974

`∩[A039504(n+1), A053577(n+1)]`
-/

namespace A080829.P11798105138218828974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P11798105138218828974

/-! ## A080829.P11344368042071323041

`∩[A039504(n+1), A053813(n+1)]`
-/

namespace A080829.P11344368042071323041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P11344368042071323041

/-! ## A080829.P2730272974549683142

`∩[A039504(n+1), A058363(n+1)]`
-/

namespace A080829.P2730272974549683142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058363 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P2730272974549683142

/-! ## A080829.P7277160344136070263

`∩[A039504(n+1), A062972(n+1)]`
-/

namespace A080829.P7277160344136070263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080829.P7277160344136070263

/-!
# A080830: Primes that terminate at 68,34,17 in the 3x-1 problem: Repeat, if x is even divide by 2 else multiply by 3 and subtract 1, until 17 is reached.

The programs for A080830, there is no canonical definition to state claims against.
-/

/-! ## A080830.P12300447475090590311

`p?[A039505(n+1)]`
-/

namespace A080830.P12300447475090590311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080830.P12300447475090590311

/-! ## A080830.P2803760049896380939

`filter[A039505(1+n), A001222(#)]`
-/

namespace A080830.P2803760049896380939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A080830.P2803760049896380939

/-! ## A080830.P14651075233568767352

`filter[A039505(n+1), A010051(#)]`
-/

namespace A080830.P14651075233568767352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A080830.P14651075233568767352

/-! ## A080830.P9221251172019581913

`filter[A039505(n+1), A323152(#)]`
-/

namespace A080830.P9221251172019581913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A080830.P9221251172019581913

/-! ## A080830.P9102235354709488753

`filter[A039505(n+1), A323153(#)]`
-/

namespace A080830.P9102235354709488753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A080830.P9102235354709488753

/-! ## A080830.P6418776920291901727

`filter[A039505(n+1), A340371(#)]`
-/

namespace A080830.P6418776920291901727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340371 (f1 j).toNat = 1) n)

end

end A080830.P6418776920291901727

/-! ## A080830.P11068156837007611792

`filter[A039505(n+1), A353670(#)]`
-/

namespace A080830.P11068156837007611792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A080830.P11068156837007611792

/-! ## A080830.P7311579763993154427

`filter[A039505(n+1), A365716(#)]`
-/

namespace A080830.P7311579763993154427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A080830.P7311579763993154427

/-! ## A080830.P13064671009082246777

`filter[A039505(n+1), A379969(#)]`
-/

namespace A080830.P13064671009082246777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A080830.P13064671009082246777

/-! ## A080830.P2572160467401133110

`filter[A039505(n+1), A380467(#)]`
-/

namespace A080830.P2572160467401133110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A080830.P2572160467401133110

/-! ## A080830.P1332553727276863284

`record[A006530(or(1, A039505(n+1)))]`
-/

namespace A080830.P1332553727276863284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.lor 1 (A039505 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080830.P1332553727276863284

/-! ## A080830.P17539657679101238768

`record[A020639(or(1, A039505(n+1)))]`
-/

namespace A080830.P17539657679101238768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.lor 1 (A039505 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080830.P17539657679101238768

/-! ## A080830.P13633971971205880584

`∩[A000040(n+1), A039505(n+1)]`
-/

namespace A080830.P13633971971205880584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P13633971971205880584

/-! ## A080830.P3904521830889931002

`∩[A001751(n+1), A039505(n+1)]`
-/

namespace A080830.P3904521830889931002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P3904521830889931002

/-! ## A080830.P8704836574870087611

`∩[A004139(n+1), A039505(n+1)]`
-/

namespace A080830.P8704836574870087611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P8704836574870087611

/-! ## A080830.P2185026563463270939

`∩[A006005(n+1), A039505(n+1)]`
-/

namespace A080830.P2185026563463270939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P2185026563463270939

/-! ## A080830.P1912343365732223708

`∩[A008578(n+1), A039505(n+1)]`
-/

namespace A080830.P1912343365732223708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P1912343365732223708

/-! ## A080830.P237607152792844454

`∩[A033946(n+1), A039505(n+1)]`
-/

namespace A080830.P237607152792844454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P237607152792844454

/-! ## A080830.P2554600599154465722

`∩[A039505(n+1), A045319(n+1)]`
-/

namespace A080830.P2554600599154465722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P2554600599154465722

/-! ## A080830.P1202835838031997629

`∩[A039505(n+1), A045344(n+1)]`
-/

namespace A080830.P1202835838031997629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080830.P1202835838031997629

/-!
# A080831: Expansion of e.g.f. exp(tan(exp(x)-1)).

The programs for A080831, there is no canonical definition to state claims against.
-/

/-! ## A080831.P7060246699033491330

`A326178(A037143(n!))`
-/

namespace A080831.P7060246699033491330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (A037143 (Nat.factorial n)).toNat

end

end A080831.P7060246699033491330

/-! ## A080831.P9933056338038107219

`A060143(A386467(n)+1)`
-/

namespace A080831.P9933056338038107219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A386467 n + 1).toNat

end

end A080831.P9933056338038107219

/-! ## A080831.P1324490059872276386

`A201690(n+1)+A000389(A049988(n))`
-/

namespace A080831.P1324490059872276386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201690 (n + 1) + A000389 (A049988 n).toNat

end

end A080831.P1324490059872276386

/-!
# A080832: Expansion of e.g.f. exp(x) * (sec(exp(x) - 1))^2.

The programs for A080832, there is no canonical definition to state claims against.
-/

/-! ## A080832.P3288656370201777384

`A317022(n+1)-A139134(n+1)`
-/

namespace A080832.P3288656370201777384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317022 (n + 1) - A139134 (n + 1)

end

end A080832.P3288656370201777384

/-! ## A080832.P15296911718358457228

`xor(A194019(n), A237451(A113731(n+1)))`
-/

namespace A080832.P15296911718358457228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A194019 n) (A237451 (A113731 (n + 1)).toNat)

end

end A080832.P15296911718358457228

/-!
# A080833: E.g.f.: exp( x/(1 - x - x^2) ).

The programs for A080833, there is no canonical definition to state claims against.
-/

/-! ## A080833.P4890008934121876777

`A019554(A293527(n))`
-/

namespace A080833.P4890008934121876777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (A293527 n).toNat

end

end A080833.P4890008934121876777

/-! ## A080833.P12702809773305586368

`A014681(A293527(n)+1)`
-/

namespace A080833.P12702809773305586368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A293527 n + 1).toNat

end

end A080833.P12702809773305586368

/-!
# A080835: E.g.f.: exp( x/( 1 - x - x^2 - x^3 ) ).

The programs for A080835, there is no canonical definition to state claims against.
-/

/-! ## A080835.P5901024008796324177

`A165998(A293021(n)-n!)`
-/

namespace A080835.P5901024008796324177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165998 (A293021 n - (Nat.factorial n : ℤ)).toNat

end

end A080835.P5901024008796324177

/-! ## A080835.P8201302597631304272

`A008611(A322943(n)-(n+1))`
-/

namespace A080835.P8201302597631304272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A322943 n - (n + 1 : ℤ)).toNat

end

end A080835.P8201302597631304272

/-!
# A080837: Jouka numbers: either the number is divisible by 7 or 11 or has a 7 in its decimal representation.

The programs for A080837, there is no canonical definition to state claims against.
-/

/-! ## A080837.P17343480855187448731

`A196245(A212449(n+1)+A016116(n))`
-/

namespace A080837.P17343480855187448731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196245 (A212449 (n + 1) + A016116 n).toNat

end

end A080837.P17343480855187448731

/-! ## A080837.P16869379216227424519

`A347878(2*n+5)-A351014(A006265(n+3))`
-/

namespace A080837.P16869379216227424519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347878 (2 * n + 5) - A351014 (A006265 (n + 3)).toNat

end

end A080837.P16869379216227424519

/-! ## A080837.P17100415986616177516

`eq[(n-∑{digits}[n, #])/9, A140086(n+2)]`
-/

namespace A080837.P17100415986616177516
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) : ℚ) / 9

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140086 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f3 j : ℚ)) n

end

end A080837.P17100415986616177516

/-! ## A080837.P8462138052636495408

`eq[A059995(n), A140086(n+2)]`
-/

namespace A080837.P8462138052636495408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140086 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080837.P8462138052636495408

/-! ## A080837.P13472728667544931782

`A088243(A103921(n)+A000040(2*n+3))`
-/

namespace A080837.P13472728667544931782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088243 (A103921 n + A000040 (2 * n + 3)).toNat

end

end A080837.P13472728667544931782

/-!
# A080838: Orchard crossing number of complete bipartite graph K_{1,n}.

The programs for A080838, the canonical program `A080838.P13835426070764825620` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080838 has offset 1).

The definition of A080838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080838.P13835426070764825620

`ogf((2x^3+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080838

/-- `ogf((2x^3+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P13835426070764825620.Spec : Prop :=
  ∀ n, P13835426070764825620.a n = A080838 (n + 1)

theorem P13835426070764825620.correct : P13835426070764825620.Spec := by
  intro n
  simp only [A080838, Nat.add_sub_cancel]

end A080838

/-! ## A080838.P16648489435193970896

`(n+1)/16*(2*(n+1)²-8*(n+1)+7+(-1)^(n+1))`
-/

namespace A080838.P16648489435193970896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 16 * ((2 * (n + 1) ^ 2 : ℤ) - (8 * (n + 1) : ℤ) + 7 + (-1) ^ (n + 1) : ℚ)

end

end A080838.P16648489435193970896

namespace A080838

/-- `(n+1)/16*(2*(n+1)²-8*(n+1)+7+(-1)^(n+1))` -/
def P16648489435193970896.Spec : Prop :=
  ∀ n, P16648489435193970896.a n = (A080838 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16648489435193970896.correct : P16648489435193970896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080838, Nat.add_sub_cancel, A080838.P16648489435193970896.a, A080838.P13835426070764825620.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080838

/-! ## A080838.P1052670808821540409

`∑[∑[gcd(n, ∑[n])]-n]`
-/

namespace A080838.P1052670808821540409
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P1052670808821540409

namespace A080838

/-- `∑[∑[gcd(n, ∑[n])]-n]` -/
def P1052670808821540409.Spec : Prop :=
  ∀ n, P1052670808821540409.a n = A080838 (n + 1)

end A080838

/-! ## A080838.P7186075840192784234

`∑[∑[lcm(2, n)/2]-n]`
-/

namespace A080838.P7186075840192784234
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P7186075840192784234

namespace A080838

/-- `∑[∑[lcm(2, n)/2]-n]` -/
def P7186075840192784234.Spec : Prop :=
  ∀ n, P7186075840192784234.a n = (A080838 (n + 1) : ℚ)

end A080838

/-! ## A080838.P16771625339015550284

`C(ceil(n/2), 2)*xor(1, n)`
-/

namespace A080838.P16771625339015550284
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 * Nat.xor 1 n

end

end A080838.P16771625339015550284

namespace A080838

/-- `C(ceil(n/2), 2)*xor(1, n)` -/
def P16771625339015550284.Spec : Prop :=
  ∀ n, (P16771625339015550284.a n : ℤ) = A080838 (n + 1)

end A080838

/-! ## A080838.P13062140793071226156

`∑[∑[n/(2-n%2)]-n]`
-/

namespace A080838.P13062140793071226156
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P13062140793071226156

namespace A080838

/-- `∑[∑[n/(2-n%2)]-n]` -/
def P13062140793071226156.Spec : Prop :=
  ∀ n, P13062140793071226156.a n = (A080838 (n + 1) : ℚ)

end A080838

/-! ## A080838.P3676864037051351449

`∑[∑[n/(2-and(1, n))]-n]`
-/

namespace A080838.P3676864037051351449
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P3676864037051351449

namespace A080838

/-- `∑[∑[n/(2-and(1, n))]-n]` -/
def P3676864037051351449.Spec : Prop :=
  ∀ n, P3676864037051351449.a n = (A080838 (n + 1) : ℚ)

end A080838

/-! ## A080838.P4217571892848918357

`∑[∑[-(n/or(n, -2))]-n]`
-/

namespace A080838.P4217571892848918357
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P4217571892848918357

namespace A080838

/-- `∑[∑[-(n/or(n, -2))]-n]` -/
def P4217571892848918357.Spec : Prop :=
  ∀ n, P4217571892848918357.a n = (A080838 (n + 1) : ℚ)

end A080838

/-! ## A080838.P1257207881846710315

`∑[a(n-2)+3]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A080838.P1257207881846710315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 2] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A080838.P1257207881846710315

namespace A080838

/-- `∑[a(n-2)+3]+a(n-2)` -/
def P1257207881846710315.Spec : Prop :=
  ∀ n, (P1257207881846710315.a n : ℤ) = A080838 (n + 1)

end A080838

/-! ## A080838.P17741460680137763816

`A361276(n)-1`
-/

namespace A080838.P17741460680137763816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361276 n - 1

end

end A080838.P17741460680137763816

namespace A080838

/-- `A361276(n)-1` -/
def P17741460680137763816.Spec : Prop :=
  ∀ n, P17741460680137763816.a n = A080838 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17741460680137763816.correct : P17741460680137763816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080838, Nat.add_sub_cancel, A080838.P17741460680137763816.a, A080838.P13835426070764825620.a, A361276, A361276.P2286089839893847386.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, -2, 4, 2, -1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A080838

/-! ## A080838.P17187641439367619930

`∑[A131355(n)-1]`
-/

namespace A080838.P17187641439367619930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131355 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P17187641439367619930

namespace A080838

/-- `∑[A131355(n)-1]` -/
def P17187641439367619930.Spec : Prop :=
  ∀ n, P17187641439367619930.a n = A080838 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17187641439367619930.correct : P17187641439367619930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080838, Nat.add_sub_cancel, A080838.P17187641439367619930.f1, A080838.P17187641439367619930.a, A080838.P13835426070764825620.a, A131355, A131355.P3501845915071661537.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A080838

/-! ## A080838.P7680426255827558934

`∑[A001318(n)-n]`
-/

namespace A080838.P7680426255827558934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P7680426255827558934

namespace A080838

/-- `∑[A001318(n)-n]` -/
def P7680426255827558934.Spec : Prop :=
  ∀ n, P7680426255827558934.a n = A080838 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7680426255827558934.correct : P7680426255827558934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080838] [A080838.P7680426255827558934.f1, A080838.P7680426255827558934.a, A080838.P13835426070764825620.a] [A001318, A001318.P1703379608458692801.a]

end A080838

/-! ## A080838.P3111848407579368927

`A109900(n)-∑[n]`
-/

namespace A080838.P3111848407579368927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109900 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080838.P3111848407579368927

namespace A080838

/-- `A109900(n)-∑[n]` -/
def P3111848407579368927.Spec : Prop :=
  ∀ n, P3111848407579368927.a n = A080838 (n + 1)

end A080838

/-! ## A080838.P11470480777001567108

`∑[A211539(abs(1-n))]`
-/

namespace A080838.P11470480777001567108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211539 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P11470480777001567108

namespace A080838

/-- `∑[A211539(abs(1-n))]` -/
def P11470480777001567108.Spec : Prop :=
  ∀ n, P11470480777001567108.a n = A080838 (n + 1)

end A080838

/-! ## A080838.P15461339214094195585

`∑[n²-A085787(n)]`
-/

namespace A080838.P15461339214094195585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A085787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P15461339214094195585

namespace A080838

/-- `∑[n²-A085787(n)]` -/
def P15461339214094195585.Spec : Prop :=
  ∀ n, P15461339214094195585.a n = A080838 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15461339214094195585.correct : P15461339214094195585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080838, Nat.add_sub_cancel, A080838.P15461339214094195585.f1, A080838.P15461339214094195585.a, A080838.P13835426070764825620.a, A085787, A085787.P15793213974452487297.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A080838

/-! ## A080838.P11270334589356732791

`∑[A319390(n)-(n+1)]`
-/

namespace A080838.P11270334589356732791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319390 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080838.P11270334589356732791

namespace A080838

/-- `∑[A319390(n)-(n+1)]` -/
def P11270334589356732791.Spec : Prop :=
  ∀ n, P11270334589356732791.a n = A080838 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11270334589356732791.correct : P11270334589356732791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080838, Nat.add_sub_cancel, A080838.P11270334589356732791.f1, A080838.P11270334589356732791.a, A080838.P13835426070764825620.a, A319390, A319390.P15060225293002748640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A080838

/-! ## A080838.P5800391341788608335

`A172517(n+1)/(4*(n+1))`
-/

namespace A080838.P5800391341788608335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172517 (n + 1) : ℚ) / (4 * (n + 1) : ℚ)

end

end A080838.P5800391341788608335

namespace A080838

/-- `A172517(n+1)/(4*(n+1))` -/
def P5800391341788608335.Spec : Prop :=
  ∀ n, P5800391341788608335.a n = (A080838 (n + 1) : ℚ)

end A080838

/-! ## A080838.P13303230002117948511

`∑[A211539(n)]-A211539(n)`
-/

namespace A080838.P13303230002117948511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211539 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211539 n

end

end A080838.P13303230002117948511

namespace A080838

/-- `∑[A211539(n)]-A211539(n)` -/
def P13303230002117948511.Spec : Prop :=
  ∀ n, P13303230002117948511.a n = A080838 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13303230002117948511.correct : P13303230002117948511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080838] [A080838.P13303230002117948511.f1, A080838.P13303230002117948511.a, A080838.P13835426070764825620.a] [A211539, A211539.P10983255820154818639.a]

end A080838

/-! ## A080838.P10475527183033062762

`A111384(n+1)-A002620(n)`
-/

namespace A080838.P10475527183033062762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111384 (n + 1) - A002620 n

end

end A080838.P10475527183033062762

namespace A080838

/-- `A111384(n+1)-A002620(n)` -/
def P10475527183033062762.Spec : Prop :=
  ∀ n, P10475527183033062762.a n = A080838 (n + 1)

end A080838

/-! ## A080838.P13165743949330305645

`A167875(n)-A088003(n+1)`
-/

namespace A080838.P13165743949330305645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167875 n - A088003 (n + 1)

end

end A080838.P13165743949330305645

namespace A080838

/-- `A167875(n)-A088003(n+1)` -/
def P13165743949330305645.Spec : Prop :=
  ∀ n, P13165743949330305645.a n = A080838 (n + 1)

end A080838

/-!
# A080839: Number of positive increasing integer sequences of length n with Gilbreath transform (that is, the diagonal of leading successive absolute differences) given by {1,1,1,1,1,...}.

The programs for A080839, there is no canonical definition to state claims against.
-/

/-! ## A080839.P15657852101090018439

`A130571(A000930(∑[n]-n))`
-/

namespace A080839.P15657852101090018439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 (A000930 (∑ j ∈ Finset.range (n + 1), f1 j - n)).toNat

end

end A080839.P15657852101090018439

/-! ## A080839.P15525217964319718201

`A208134(A006608(n+1))+A001349(n)`
-/

namespace A080839.P15525217964319718201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208134 (A006608 (n + 1)).toNat + A001349 n

end

end A080839.P15525217964319718201

/-! ## A080839.P9316327321045743338

`floor(∏[sqrt(A274168(3*n))])`
-/

namespace A080839.P9316327321045743338
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A274168 (3 * n) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A080839.P9316327321045743338

/-!
# A080840: Number of cousin primes < 10^n, such that only the upper member of each prime cousin pair is counted.

The programs for A080840, there is no canonical definition to state claims against.
-/

/-! ## A080840.P10081214831325289355

`A093737(1+n)+1`
-/

namespace A080840.P10081214831325289355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093737 (1 + n) + 1

end

end A080840.P10081214831325289355

/-! ## A080840.P13943602336991375767

`A152052(n+1)-A010056(A180422(n+4))`
-/

namespace A080840.P13943602336991375767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152052 (n + 1) - A010056 (A180422 (n + 4)).toNat

end

end A080840.P13943602336991375767

/-! ## A080840.P10623328692772115543

`A152052(n+1)-A010054((6*n)²)`
-/

namespace A080840.P10623328692772115543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152052 (n + 1) - A010054 ((6 * n) ^ 2)

end

end A080840.P10623328692772115543

/-! ## A080840.P15882954707783433413

`A152052(n+1)-A070563(A034386(n))`
-/

namespace A080840.P15882954707783433413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152052 (n + 1) - A070563 (A034386 n).toNat

end

end A080840.P15882954707783433413

/-! ## A080840.P6171741288641087397

`A152052(n+1)-A070563(A215928(n))`
-/

namespace A080840.P6171741288641087397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152052 (n + 1) - A070563 (A215928 n).toNat

end

end A080840.P6171741288641087397

/-!
# A080841: Number of pairs (p,q) of (not necessarily consecutive) primes with q-p = 6 and q < 10^n.

The programs for A080841, there is no canonical definition to state claims against.
-/

/-! ## A080841.P7026411894918175640

`A093738(n+1)+A055737(n+1)`
-/

namespace A080841.P7026411894918175640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093738 (n + 1) + A055737 (n + 1)

end

end A080841.P7026411894918175640

/-! ## A080841.P9012839408608991825

`A055737(n+1)+∑[A397456(n+1)]`
-/

namespace A080841.P9012839408608991825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397456 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055737 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080841.P9012839408608991825

/-!
# A080843: Tribonacci word: limit S(infinity), where S(0) = 0, S(1) = 0,1, S(2) = 0,1,0,2 and for n >= 0, S(n+3) = S(n+2) S(n+1) S(n).

The programs for A080843, the canonical program `A080843.P14729485223719297457` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080843 has offset 0).

The definition of A080843 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A092782, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A080843.P14729485223719297457

`A092782(n+1)-1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A080843

/-- `A092782(n+1)-1` -/
def P14729485223719297457.Spec : Prop :=
  ∀ n, P14729485223719297457.a n = A080843 n

theorem P14729485223719297457.correct : P14729485223719297457.Spec := by
  intro n
  simp only [A080843]

end A080843

/-! ## A080843.P7066540387730964749

`val(eq[0, and(n, 2*and(n, 2*n))]+1, 2)`
-/

namespace A080843.P7066540387730964749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1) 2

end

end A080843.P7066540387730964749

namespace A080843

/-- `val(eq[0, and(n, 2*and(n, 2*n))]+1, 2)` -/
def P7066540387730964749.Spec : Prop :=
  ∀ n, (P7066540387730964749.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P3598274813930305065

`1-A317198(n)`
-/

namespace A080843.P3598274813930305065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A317198 n

end

end A080843.P3598274813930305065

namespace A080843

/-- `1-A317198(n)` -/
def P3598274813930305065.Spec : Prop :=
  ∀ n, P3598274813930305065.a n = A080843 n

/-- Found by the tactic `unfold_references`. -/
theorem P3598274813930305065.correct : P3598274813930305065.Spec := by
  intro n
  simp only [A080843, Nat.add_sub_cancel, A080843.P3598274813930305065.a, A080843.P14729485223719297457.a, A092782, A092782.P12994304615251165252.a, A317198, A317198.P16178072195932306559.a, A317193, A317193.P18004838650772544633.a, A057078, A057078.P4951435475119423572.a, A356898, A356898.P16091136273710875746.a, A003796, A003796.P430726989961333611.f1, A003796.P430726989961333611.f2, A003796.P430726989961333611.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080843

/-! ## A080843.P16980860186226940696

`A356898(n)%3`
-/

namespace A080843.P16980860186226940696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356898 n) 3

end

end A080843.P16980860186226940696

namespace A080843

/-- `A356898(n)%3` -/
def P16980860186226940696.Spec : Prop :=
  ∀ n, P16980860186226940696.a n = A080843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16980860186226940696.correct : P16980860186226940696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080843] [A080843.P16980860186226940696.a, A080843.P14729485223719297457.a] [A092782, A092782.P12994304615251165252.a, A356898, A356898.P16091136273710875746.a, A003796, A003796.P430726989961333611.f1, A003796.P430726989961333611.f2, A003796.P430726989961333611.a, A317198, A317198.P16178072195932306559.a, A056974, A056974.P14269005406388105579.a, A317193, A317193.P18004838650772544633.a, A014082, A014082.P16446960074050354385.a, A035327, A035327.P258997810375859489.a, A057078, A057078.P4951435475119423572.a]

end A080843

/-! ## A080843.P8901480493583340507

`4-Δ[A278040(n)]`
-/

namespace A080843.P8901480493583340507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (f1 (n + 1) - f1 n)

end

end A080843.P8901480493583340507

namespace A080843

/-- `4-Δ[A278040(n)]` -/
def P8901480493583340507.Spec : Prop :=
  ∀ n, P8901480493583340507.a n = A080843 n

end A080843

/-! ## A080843.P14125989973808285464

`val(Δ[A278041(n)], 2)`
-/

namespace A080843.P14125989973808285464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278041 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A080843.P14125989973808285464

namespace A080843

/-- `val(Δ[A278041(n)], 2)` -/
def P14125989973808285464.Spec : Prop :=
  ∀ n, (P14125989973808285464.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P220750602448426929

`4-A276789(n+1)`
-/

namespace A080843.P220750602448426929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A276789 (n + 1)

end

end A080843.P220750602448426929

namespace A080843

/-- `4-A276789(n+1)` -/
def P220750602448426929.Spec : Prop :=
  ∀ n, P220750602448426929.a n = A080843 n

end A080843

/-! ## A080843.P16931054594424589578

`5-A305394(n+1)`
-/

namespace A080843.P16931054594424589578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A305394 (n + 1)

end

end A080843.P16931054594424589578

namespace A080843

/-- `5-A305394(n+1)` -/
def P16931054594424589578.Spec : Prop :=
  ∀ n, P16931054594424589578.a n = A080843 n

end A080843

/-! ## A080843.P11544694197245228882

`A278045(n+1)%3`
-/

namespace A080843.P11544694197245228882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A278045 (n + 1)) 3

end

end A080843.P11544694197245228882

namespace A080843

/-- `A278045(n+1)%3` -/
def P11544694197245228882.Spec : Prop :=
  ∀ n, P11544694197245228882.a n = A080843 n

end A080843

/-! ## A080843.P14130165274991565667

`val(A276792(n+1), 2)`
-/

namespace A080843.P14130165274991565667
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276792 (n + 1)).toNat 2

end

end A080843.P14130165274991565667

namespace A080843

/-- `val(A276792(n+1), 2)` -/
def P14130165274991565667.Spec : Prop :=
  ∀ n, (P14130165274991565667.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P2986687402930049367

`val(A278038(n)+1, 2)`
-/

namespace A080843.P2986687402930049367
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A278038 n + 1).toNat 2

end

end A080843.P2986687402930049367

namespace A080843

/-- `val(A278038(n)+1, 2)` -/
def P2986687402930049367.Spec : Prop :=
  ∀ n, (P2986687402930049367.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P12009547446103555312

`val(A352103(n+1), 2)`
-/

namespace A080843.P12009547446103555312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A352103 (n + 1)).toNat 2

end

end A080843.P12009547446103555312

namespace A080843

/-- `val(A352103(n+1), 2)` -/
def P12009547446103555312.Spec : Prop :=
  ∀ n, (P12009547446103555312.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P3231929409059935814

`4-Δ[A003145(n+1)]`
-/

namespace A080843.P3231929409059935814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (f1 (n + 1) - f1 n)

end

end A080843.P3231929409059935814

namespace A080843

/-- `4-Δ[A003145(n+1)]` -/
def P3231929409059935814.Spec : Prop :=
  ∀ n, P3231929409059935814.a n = A080843 n

end A080843

/-! ## A080843.P12255436358553059292

`5-Δ[A140103(n+1)]`
-/

namespace A080843.P12255436358553059292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (f1 (n + 1) - f1 n)

end

end A080843.P12255436358553059292

namespace A080843

/-- `5-Δ[A140103(n+1)]` -/
def P12255436358553059292.Spec : Prop :=
  ∀ n, P12255436358553059292.a n = A080843 n

end A080843

/-! ## A080843.P18359984088412573324

`val(Δ[A003146(n+1)], 2)`
-/

namespace A080843.P18359984088412573324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003146 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A080843.P18359984088412573324

namespace A080843

/-- `val(Δ[A003146(n+1)], 2)` -/
def P18359984088412573324.Spec : Prop :=
  ∀ n, (P18359984088412573324.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P11750550749783678984

`(A317193(n+1)+2)%3`
-/

namespace A080843.P11750550749783678984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317193 (n + 1) + 2) 3

end

end A080843.P11750550749783678984

namespace A080843

/-- `(A317193(n+1)+2)%3` -/
def P11750550749783678984.Spec : Prop :=
  ∀ n, P11750550749783678984.a n = A080843 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11750550749783678984.correct : P11750550749783678984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080843] [A080843.P11750550749783678984.a, A080843.P14729485223719297457.a] [A092782, A092782.P12994304615251165252.a, A317193, A317193.P18004838650772544633.a, A057078, A057078.P4951435475119423572.a, A317198, A317198.P16178072195932306559.a, A356898, A356898.P16091136273710875746.a, A003796, A003796.P430726989961333611.f1, A003796.P430726989961333611.f2, A003796.P430726989961333611.a, A056974, A056974.P14269005406388105579.a]

end A080843

/-! ## A080843.P7517167779901129822

`val(A003726(n+1)+1, 2)`
-/

namespace A080843.P7517167779901129822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003726 (n + 1) + 1).toNat 2

end

end A080843.P7517167779901129822

namespace A080843

/-- `val(A003726(n+1)+1, 2)` -/
def P7517167779901129822.Spec : Prop :=
  ∀ n, (P7517167779901129822.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P18117626904812131583

`val(A319431(n+1)-1, 2)`
-/

namespace A080843.P18117626904812131583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A319431 (n + 1) - 1).toNat 2

end

end A080843.P18117626904812131583

namespace A080843

/-- `val(A319431(n+1)-1, 2)` -/
def P18117626904812131583.Spec : Prop :=
  ∀ n, (P18117626904812131583.a n : ℤ) = A080843 n

end A080843

/-! ## A080843.P14755492419247883425

`floor(log2(round(8/A275925(n+2)))²)`
-/

namespace A080843.P14755492419247883425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (SequenceMachineLib.roundAway (8 / (A275925 (n + 2) : ℚ)) : ℝ) ^ 2⌋

end

end A080843.P14755492419247883425

namespace A080843

/-- `floor(log2(round(8/A275925(n+2)))²)` -/
def P14755492419247883425.Spec : Prop :=
  ∀ n, P14755492419247883425.a n = A080843 n

end A080843

/-!
# A080844: G.f. is F^2, where F is g.f. for Fibonacci word (A003849).

The programs for A080844, there is no canonical definition to state claims against.
-/

/-! ## A080844.P235429371370955345

`A019446(A019446(n+1))-A295540(n+2)`
-/

namespace A080844.P235429371370955345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019446 (A019446 (n + 1)).toNat - A295540 (n + 2)

end

end A080844.P235429371370955345

/-! ## A080844.P16658407987812790270

`∑{#}[n, A003849(#)*A003849(n-#)]`
-/

namespace A080844.P16658407987812790270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A003849 k * A003849 (n - k)

end

end A080844.P16658407987812790270

/-! ## A080844.P17055464796151630697

`(A113533(n+1)-∑[A003842(n)])/2`
-/

namespace A080844.P17055464796151630697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A113533 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A080844.P17055464796151630697

/-! ## A080844.P7797048368408640601

`A014682(A113533(n+1)-∑[A003842(n)])`
-/

namespace A080844.P7797048368408640601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A113533 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080844.P7797048368408640601

/-! ## A080844.P6804041647025921110

`(A113533(A008619(2*n))-∑[A003842(n)])*1/2`
-/

namespace A080844.P6804041647025921110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A113533 (A008619 (2 * n)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) * ((1 : ℚ) / 2)

end

end A080844.P6804041647025921110

/-! ## A080844.P13062846541726946510

`∑[A003849(n)]-A259598(n+2)`
-/

namespace A080844.P13062846541726946510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A259598 (n + 2)

end

end A080844.P13062846541726946510

/-! ## A080844.P8726858025476423881

`∑[A003842(n)-1]-A259598(n+2)`
-/

namespace A080844.P8726858025476423881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A259598 (n + 2)

end

end A080844.P8726858025476423881

/-! ## A080844.P18038654490961484514

`A005206(A005206(n))-A259598(n+2)`
-/

namespace A080844.P18038654490961484514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A005206 n).toNat - A259598 (n + 2)

end

end A080844.P18038654490961484514

/-!
# A080845: G.f. is 1/F, where x*F is g.f. for Fibonacci word (A003849).

The programs for A080845, there is no canonical definition to state claims against.
-/

/-! ## A080845.P1319361711279385716

`(-1)^n*A000045(A052920(n)^A128059(n))`
-/

namespace A080845.P1319361711279385716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000045 (SequenceMachineLib.roundAway ((A052920 n : ℚ) ^ (A128059 n : ℤ))).toNat

end

end A080845.P1319361711279385716

/-! ## A080845.P14306272219296553385

`(-1)^n*A005206(A052920(n)^A128059(n))`
-/

namespace A080845.P14306272219296553385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A005206 (SequenceMachineLib.roundAway ((A052920 n : ℚ) ^ (A128059 n : ℤ))).toNat

end

end A080845.P14306272219296553385

/-! ## A080845.P4926071441876996195

`A000045(A052920(n)^A128059(n))*A033999(n)`
-/

namespace A080845.P4926071441876996195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((A052920 n : ℚ) ^ (A128059 n : ℤ))).toNat * A033999 n

end

end A080845.P4926071441876996195

/-! ## A080845.P7701525647830750693

`A000045(A052920(n)^A128059(n))*A062157(n+1)`
-/

namespace A080845.P7701525647830750693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((A052920 n : ℚ) ^ (A128059 n : ℤ))).toNat * A062157 (n + 1)

end

end A080845.P7701525647830750693

/-! ## A080845.P8345440326747565867

`A000045(A052920(n)^A128059(n))/A033999(n+2)`
-/

namespace A080845.P8345440326747565867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (SequenceMachineLib.roundAway ((A052920 n : ℚ) ^ (A128059 n : ℤ))).toNat : ℚ) / (A033999 (n + 2) : ℚ)

end

end A080845.P8345440326747565867

/-!
# A080846: Fixed point of the morphism 0->010, 1->011, starting from a(1) = 0.

The programs for A080846, the canonical program `A080846.P6350490556575780844` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080846 has offset 1).

The definition of A080846 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080846.P6350490556575780844

`(A062756(n)-A062756(n+1)+1)/2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080846

/-- `(A062756(n)-A062756(n+1)+1)/2` -/
def P6350490556575780844.Spec : Prop :=
  ∀ n, P6350490556575780844.a n = (A080846 (n + 1) : ℚ)

end A080846

/-! ## A080846.P3744483530662407670

`Δ[a(floor(n/3))+round(n/3)]` with `a(0)=0`
-/

namespace A080846.P3744483530662407670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 3⌋.toNat + SequenceMachineLib.roundAway ((n : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080846.P3744483530662407670

namespace A080846

/-- `Δ[a(floor(n/3))+round(n/3)]` -/
def P3744483530662407670.Spec : Prop :=
  ∀ n, P3744483530662407670.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P7758269860870471445

`log2(((n+1)/3^val(n+1, 3))%3)`
-/

namespace A080846.P7758269860870471445
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))) 3 : ℝ)

end

end A080846.P7758269860870471445

namespace A080846

/-- `log2(((n+1)/3^val(n+1, 3))%3)` -/
def P7758269860870471445.Spec : Prop :=
  ∀ n, P7758269860870471445.a n = (A080846 (n + 1) : ℝ)

end A080846

/-! ## A080846.P7932848000506732663

`((n+1)/3^val(n+1, 3)-1)%3`
-/

namespace A080846.P7932848000506732663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ) - 1)) 3

end

end A080846.P7932848000506732663

namespace A080846

/-- `((n+1)/3^val(n+1, 3)-1)%3` -/
def P7932848000506732663.Spec : Prop :=
  ∀ n, P7932848000506732663.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P14020754643178800571

`Δ[a(floor((n+3)/3)-1)+floor((n+1)/3)]²` with `a(0)=1`
-/

namespace A080846.P14020754643178800571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (⌊(n + 3 : ℚ) / 3⌋ - 1).toNat + ⌊(n + 1 : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A080846.P14020754643178800571

namespace A080846

/-- `Δ[a(floor((n+3)/3)-1)+floor((n+1)/3)]²` -/
def P14020754643178800571.Spec : Prop :=
  ∀ n, P14020754643178800571.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P8689964163491260018

`abs(Δ[A136690(n)])`
-/

namespace A080846.P8689964163491260018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136690 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A080846.P8689964163491260018

namespace A080846

/-- `abs(Δ[A136690(n)])` -/
def P8689964163491260018.Spec : Prop :=
  ∀ n, P8689964163491260018.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P11954891879996820443

`log2(A060236(n+1))`
-/

namespace A080846.P11954891879996820443
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A060236 (n + 1) : ℝ)

end

end A080846.P11954891879996820443

namespace A080846

/-- `log2(A060236(n+1))` -/
def P11954891879996820443.Spec : Prop :=
  ∀ n, P11954891879996820443.a n = (A080846 (n + 1) : ℝ)

end A080846

/-! ## A080846.P2390842368573469833

`1-A137893(n+1)`
-/

namespace A080846.P2390842368573469833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A137893 (n + 1)

end

end A080846.P2390842368573469833

namespace A080846

/-- `1-A137893(n+1)` -/
def P2390842368573469833.Spec : Prop :=
  ∀ n, P2390842368573469833.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P6310080451817060411

`A319444(n+1)%2`
-/

namespace A080846.P6310080451817060411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319444 (n + 1)) 2

end

end A080846.P6310080451817060411

namespace A080846

/-- `A319444(n+1)%2` -/
def P6310080451817060411.Spec : Prop :=
  ∀ n, P6310080451817060411.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P16317906347825629628

`A373592(n+1)%2`
-/

namespace A080846.P16317906347825629628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373592 (n + 1)) 2

end

end A080846.P16317906347825629628

namespace A080846

/-- `A373592(n+1)%2` -/
def P16317906347825629628.Spec : Prop :=
  ∀ n, P16317906347825629628.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P9960950941621062444

`Δ[fp[A026179(n+2)]]`
-/

namespace A080846.P9960950941621062444
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026179 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080846.P9960950941621062444

namespace A080846

/-- `Δ[fp[A026179(n+2)]]` -/
def P9960950941621062444.Spec : Prop :=
  ∀ n, P9960950941621062444.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P10671790565523515331

`ceil(1/A109041(n+1))`
-/

namespace A080846.P10671790565523515331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / (A109041 (n + 1) : ℚ)⌉

end

end A080846.P10671790565523515331

namespace A080846

/-- `ceil(1/A109041(n+1))` -/
def P10671790565523515331.Spec : Prop :=
  ∀ n, P10671790565523515331.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P17947357494181388775

`(1-Δ[A062756(n)])/2`
-/

namespace A080846.P17947357494181388775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062756 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A080846.P17947357494181388775

namespace A080846

/-- `(1-Δ[A062756(n)])/2` -/
def P17947357494181388775.Spec : Prop :=
  ∀ n, P17947357494181388775.a n = (A080846 (n + 1) : ℚ)

end A080846

/-! ## A080846.P13085267290048728686

`char[A026232(n+1)-2]`
-/

namespace A080846.P13085267290048728686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026232 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A080846.P13085267290048728686

namespace A080846

/-- `char[A026232(n+1)-2]` -/
def P13085267290048728686.Spec : Prop :=
  ∀ n, (P13085267290048728686.a n : ℤ) = A080846 (n + 1)

end A080846

/-! ## A080846.P10206760828070758487

`and(2, Δ[A117966(n)])/2`
-/

namespace A080846.P10206760828070758487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land 2 (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A080846.P10206760828070758487

namespace A080846

/-- `and(2, Δ[A117966(n)])/2` -/
def P10206760828070758487.Spec : Prop :=
  ∀ n, P10206760828070758487.a n = (A080846 (n + 1) : ℚ)

end A080846

/-! ## A080846.P297458816022076548

`char[lt[A327252(n+1), 0]]`
-/

namespace A080846.P297458816022076548
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327252 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A080846.P297458816022076548

namespace A080846

/-- `char[lt[A327252(n+1), 0]]` -/
def P297458816022076548.Spec : Prop :=
  ∀ n, (P297458816022076548.a n : ℤ) = A080846 (n + 1)

end A080846

/-! ## A080846.P17106822299603870163

`char[lt[A327252(n), 1]-1]`
-/

namespace A080846.P17106822299603870163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327252 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A080846.P17106822299603870163

namespace A080846

/-- `char[lt[A327252(n), 1]-1]` -/
def P17106822299603870163.Spec : Prop :=
  ∀ n, (P17106822299603870163.a n : ℤ) = A080846 (n + 1)

end A080846

/-! ## A080846.P2897226823474205330

`round(n/A026215(n+1))`
-/

namespace A080846.P2897226823474205330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (A026215 (n + 1) : ℚ))

end

end A080846.P2897226823474205330

namespace A080846

/-- `round(n/A026215(n+1))` -/
def P2897226823474205330.Spec : Prop :=
  ∀ n, P2897226823474205330.a n = A080846 (n + 1)

end A080846

/-! ## A080846.P3924107999218170108

`(1-A343785(n+1))/2`
-/

namespace A080846.P3924107999218170108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A343785 (n + 1) : ℚ) / 2

end

end A080846.P3924107999218170108

namespace A080846

/-- `(1-A343785(n+1))/2` -/
def P3924107999218170108.Spec : Prop :=
  ∀ n, P3924107999218170108.a n = (A080846 (n + 1) : ℚ)

end A080846

/-!
# A080847: a(n) = mu(n)+2, where mu is the Moebius function (A008683).

The programs for A080847, the canonical program `A080847.P17042895332239696920` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080847 has offset 1).

The definition of A080847 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(n+1)+2` (program `A080847.P17042895332239696920`, by `A080847.P17042895332239696920.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080847.P17042895332239696920

`A008683(n+1)+2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080847

/-- `A008683(n+1)+2` -/
def P17042895332239696920.Spec : Prop :=
  ∀ n, P17042895332239696920.a n = A080847 (n + 1)

theorem P17042895332239696920.correct : P17042895332239696920.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel]

end A080847

/-! ## A080847.P13707489992085095768

`∏{e}[1+n, -floor(1/#)]+2`
-/

namespace A080847.P13707489992085095768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 2

end

end A080847.P13707489992085095768

namespace A080847

/-- `∏{e}[1+n, -floor(1/#)]+2` -/
def P13707489992085095768.Spec : Prop :=
  ∀ n, P13707489992085095768.a n = A080847 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13707489992085095768.correct : P13707489992085095768.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P13707489992085095768.f1, A080847.P13707489992085095768.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P7550077549944401341

`∏{e}[1+n, -#!]%2+2`
-/

namespace A080847.P7550077549944401341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorial (Nat.factorization (f1 n) p) : ℤ))) 2 + 2

end

end A080847.P7550077549944401341

namespace A080847

/-- `∏{e}[1+n, -#!]%2+2` -/
def P7550077549944401341.Spec : Prop :=
  ∀ n, P7550077549944401341.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P502046387167037840

`round(1/∏{e}[n+1, -#²])+2`
-/

namespace A080847.P502046387167037840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) + 2

end

end A080847.P502046387167037840

namespace A080847

/-- `round(1/∏{e}[n+1, -#²])+2` -/
def P502046387167037840.Spec : Prop :=
  ∀ n, P502046387167037840.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P2712191338342212441

`round(∏{e}[n+1, -#^-2])+2`
-/

namespace A080847.P2712191338342212441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (-((Nat.factorization (f1 n) p : ℚ) ^ (-2 : ℤ)))) + 2

end

end A080847.P2712191338342212441

namespace A080847

/-- `round(∏{e}[n+1, -#^-2])+2` -/
def P2712191338342212441.Spec : Prop :=
  ∀ n, P2712191338342212441.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P14966701338914004580

`round(∏{p}[n+1, -#]/(n+2))+2`
-/

namespace A080847.P14966701338914004580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 2 : ℚ)) + 2

end

end A080847.P14966701338914004580

namespace A080847

/-- `round(∏{p}[n+1, -#]/(n+2))+2` -/
def P14966701338914004580.Spec : Prop :=
  ∀ n, P14966701338914004580.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P2333780344215245813

`round(acot(∏{e}[n+1, -#])+n+1)+1-n`
-/

namespace A080847.P2333780344215245813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p : ℤ)) : ℤ) : ℝ) + (n + 1 : ℝ)) + (1 - (n : ℤ))

end

end A080847.P2333780344215245813

namespace A080847

/-- `round(acot(∏{e}[n+1, -#])+n+1)+1-n` -/
def P2333780344215245813.Spec : Prop :=
  ∀ n, P2333780344215245813.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P1450610311466442103

`A007423(n+1)+1`
-/

namespace A080847.P1450610311466442103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007423 (n + 1) + 1

end

end A080847.P1450610311466442103

namespace A080847

/-- `A007423(n+1)+1` -/
def P1450610311466442103.Spec : Prop :=
  ∀ n, P1450610311466442103.a n = A080847 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1450610311466442103.correct : P1450610311466442103.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P1450610311466442103.a, A080847.P17042895332239696920.a, A007423, A007423.P17981127199039660822.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P4245717260755005427

`A231821(n+1)-1`
-/

namespace A080847.P4245717260755005427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231821 (n + 1) - 1

end

end A080847.P4245717260755005427

namespace A080847

/-- `A231821(n+1)-1` -/
def P4245717260755005427.Spec : Prop :=
  ∀ n, P4245717260755005427.a n = A080847 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4245717260755005427.correct : P4245717260755005427.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P4245717260755005427.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A231821, A231821.P12304754178482988977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P7066986035925146362

`4-A129979(n+1)`
-/

namespace A080847.P7066986035925146362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A129979 (n + 1)

end

end A080847.P7066986035925146362

namespace A080847

/-- `4-A129979(n+1)` -/
def P7066986035925146362.Spec : Prop :=
  ∀ n, P7066986035925146362.a n = A080847 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7066986035925146362.correct : P7066986035925146362.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P7066986035925146362.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A129979, A129979.P5213750874207387056.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P14740401048192201076

`floor(sqrt(A228409(n+1)))`
-/

namespace A080847.P14740401048192201076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A228409 (n + 1))

end

end A080847.P14740401048192201076

namespace A080847

/-- `floor(sqrt(A228409(n+1)))` -/
def P14740401048192201076.Spec : Prop :=
  ∀ n, P14740401048192201076.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P12117211639286058451

`abs(A076544(n+1))+1`
-/

namespace A080847.P12117211639286058451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A076544 (n + 1)| + 1

end

end A080847.P12117211639286058451

namespace A080847

/-- `abs(A076544(n+1))+1` -/
def P12117211639286058451.Spec : Prop :=
  ∀ n, P12117211639286058451.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P5728166275263242171

`(A133695(n+1)+5)/2`
-/

namespace A080847.P5728166275263242171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133695 (n + 1) + 5 : ℚ) / 2

end

end A080847.P5728166275263242171

namespace A080847

/-- `(A133695(n+1)+5)/2` -/
def P5728166275263242171.Spec : Prop :=
  ∀ n, P5728166275263242171.a n = (A080847 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5728166275263242171.correct : P5728166275263242171.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P5728166275263242171.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A133695, A133695.P14090460044357670883.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P4257294953801191138

`A162512(n+1)%2+2`
-/

namespace A080847.P4257294953801191138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162512 (n + 1)) 2 + 2

end

end A080847.P4257294953801191138

namespace A080847

/-- `A162512(n+1)%2+2` -/
def P4257294953801191138.Spec : Prop :=
  ∀ n, P4257294953801191138.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P14507875767349621907

`A076369(n+1)+1-n`
-/

namespace A080847.P14507875767349621907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076369 (n + 1) + (1 - (n : ℤ))

end

end A080847.P14507875767349621907

namespace A080847

/-- `A076369(n+1)+1-n` -/
def P14507875767349621907.Spec : Prop :=
  ∀ n, P14507875767349621907.a n = A080847 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14507875767349621907.correct : P14507875767349621907.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P14507875767349621907.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P14810596672623557273

`A080848(n+1)/(n+1)`
-/

namespace A080847.P14810596672623557273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080848 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A080847.P14810596672623557273

namespace A080847

/-- `A080848(n+1)/(n+1)` -/
def P14810596672623557273.Spec : Prop :=
  ∀ n, P14810596672623557273.a n = (A080847 (n + 1) : ℚ)

end A080847

/-! ## A080847.P2867587855360136977

`A127440(n)+a(n-1)` with `a(0)=3`
-/

namespace A080847.P2867587855360136977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A127440 n + a (n - 1)

end

end A080847.P2867587855360136977

namespace A080847

/-- `A127440(n)+a(n-1)` -/
def P2867587855360136977.Spec : Prop :=
  ∀ n, P2867587855360136977.a n = A080847 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P2867587855360136977.correct : P2867587855360136977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A080847, Nat.add_sub_cancel, A080847.P2867587855360136977.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A127440, A127440.P13819688515437632303.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A080847, Nat.add_sub_cancel, A080847.P2867587855360136977.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A127440, A127440.P13819688515437632303.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A080847

/-! ## A080847.P10668852228331555896

`floor(exp(A140664(n+1)))+1`
-/

namespace A080847.P10668852228331555896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (A140664 (n + 1) : ℝ)⌋ + 1

end

end A080847.P10668852228331555896

namespace A080847

/-- `floor(exp(A140664(n+1)))+1` -/
def P10668852228331555896.Spec : Prop :=
  ∀ n, P10668852228331555896.a n = A080847 (n + 1)

end A080847

/-! ## A080847.P9970068044571425459

`A080849(n+1)/(n+1)²`
-/

namespace A080847.P9970068044571425459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080849 (n + 1) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A080847.P9970068044571425459

namespace A080847

/-- `A080849(n+1)/(n+1)²` -/
def P9970068044571425459.Spec : Prop :=
  ∀ n, P9970068044571425459.a n = (A080847 (n + 1) : ℚ)

end A080847

/-! ## A080847.P17555225986898518246

`A061669(n+1)/(n+1)+1`
-/

namespace A080847.P17555225986898518246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061669 (n + 1) : ℚ) / (n + 1 : ℚ) + 1

end

end A080847.P17555225986898518246

namespace A080847

/-- `A061669(n+1)/(n+1)+1` -/
def P17555225986898518246.Spec : Prop :=
  ∀ n, P17555225986898518246.a n = (A080847 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17555225986898518246.correct : P17555225986898518246.Spec := by
  intro n
  simp only [A080847, Nat.add_sub_cancel, A080847.P17555225986898518246.a, A080847.P17042895332239696920.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061669, A061669.P9904449998917605232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080847

/-!
# A080848: a(n) = n*(mu(n)+2), where mu is the Moebius function (A008683).

The programs for A080848, the canonical program `A080848.P7283304606114589538` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080848 has offset 1).

The definition of A080848 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(A008683(n+1)+2)` (program `A080848.P7283304606114589538`, by `A080848.P7283304606114589538.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080848.P7283304606114589538

`(n+1)*(A008683(n+1)+2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080848

/-- `(n+1)*(A008683(n+1)+2)` -/
def P7283304606114589538.Spec : Prop :=
  ∀ n, P7283304606114589538.a n = A080848 (n + 1)

theorem P7283304606114589538.correct : P7283304606114589538.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel]

end A080848

/-! ## A080848.P2517182798099753122

`(∏{e}[n+1, -floor(1/#)]+2)*(n+1)`
-/

namespace A080848.P2517182798099753122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 2) * (n + 1 : ℤ)

end

end A080848.P2517182798099753122

namespace A080848

/-- `(∏{e}[n+1, -floor(1/#)]+2)*(n+1)` -/
def P2517182798099753122.Spec : Prop :=
  ∀ n, P2517182798099753122.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2517182798099753122.correct : P2517182798099753122.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P2517182798099753122.f1, A080848.P2517182798099753122.a, A080848.P7283304606114589538.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P18347680518141622261

`(round(1/∏{e}[n+1, -#²])+2)*(n+1)`
-/

namespace A080848.P18347680518141622261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) + 2) * (n + 1 : ℤ)

end

end A080848.P18347680518141622261

namespace A080848

/-- `(round(1/∏{e}[n+1, -#²])+2)*(n+1)` -/
def P18347680518141622261.Spec : Prop :=
  ∀ n, P18347680518141622261.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P17894467107944324149

`(n+1)*(round(∏{e}[n+1, -#^-2])+2)`
-/

namespace A080848.P17894467107944324149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (-((Nat.factorization (f1 n) p : ℚ) ^ (-2 : ℤ)))) + 2)

end

end A080848.P17894467107944324149

namespace A080848

/-- `(n+1)*(round(∏{e}[n+1, -#^-2])+2)` -/
def P17894467107944324149.Spec : Prop :=
  ∀ n, P17894467107944324149.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P2913952135948047231

`(n+1)*(round(∏{p}[n+1, -#]/(n+2))+2)`
-/

namespace A080848.P2913952135948047231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 2 : ℚ)) + 2)

end

end A080848.P2913952135948047231

namespace A080848

/-- `(n+1)*(round(∏{p}[n+1, -#]/(n+2))+2)` -/
def P2913952135948047231.Spec : Prop :=
  ∀ n, P2913952135948047231.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P9395207365822612076

`A061669(1+n)+1+n`
-/

namespace A080848.P9395207365822612076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061669 (1 + n) + (1 + n : ℤ)

end

end A080848.P9395207365822612076

namespace A080848

/-- `A061669(1+n)+1+n` -/
def P9395207365822612076.Spec : Prop :=
  ∀ n, P9395207365822612076.a n = A080848 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9395207365822612076.correct : P9395207365822612076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080848] [A080848.P9395207365822612076.a, A080848.P7283304606114589538.a] [A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061669, A061669.P9904449998917605232.a]

end A080848

/-! ## A080848.P13492995696508905078

`(n+1)*A080847(n+1)`
-/

namespace A080848.P13492995696508905078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A080847 (n + 1)

end

end A080848.P13492995696508905078

namespace A080848

/-- `(n+1)*A080847(n+1)` -/
def P13492995696508905078.Spec : Prop :=
  ∀ n, P13492995696508905078.a n = A080848 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13492995696508905078.correct : P13492995696508905078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080848] [A080848.P13492995696508905078.a, A080848.P7283304606114589538.a] [A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080847, A080847.P17042895332239696920.a]

end A080848

/-! ## A080848.P8399621187797586591

`A080849(n+1)/(n+1)`
-/

namespace A080848.P8399621187797586591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080849 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A080848.P8399621187797586591

namespace A080848

/-- `A080849(n+1)/(n+1)` -/
def P8399621187797586591.Spec : Prop :=
  ∀ n, P8399621187797586591.a n = (A080848 (n + 1) : ℚ)

end A080848

/-! ## A080848.P14651505541839538851

`(n+1)*(A007423(n+1)+1)`
-/

namespace A080848.P14651505541839538851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A007423 (n + 1) + 1)

end

end A080848.P14651505541839538851

namespace A080848

/-- `(n+1)*(A007423(n+1)+1)` -/
def P14651505541839538851.Spec : Prop :=
  ∀ n, P14651505541839538851.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14651505541839538851.correct : P14651505541839538851.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P14651505541839538851.a, A080848.P7283304606114589538.a, A007423, A007423.P17981127199039660822.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P16187580376611254630

`A055615(n+1)+2*(n+1)`
-/

namespace A080848.P16187580376611254630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (n + 1) + (2 * (n + 1) : ℤ)

end

end A080848.P16187580376611254630

namespace A080848

/-- `A055615(n+1)+2*(n+1)` -/
def P16187580376611254630.Spec : Prop :=
  ∀ n, P16187580376611254630.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16187580376611254630.correct : P16187580376611254630.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P16187580376611254630.a, A080848.P7283304606114589538.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A055615, A055615.P8993130195977213181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P9311386382751514441

`(n+1)*(A231821(n+1)-1)`
-/

namespace A080848.P9311386382751514441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A231821 (n + 1) - 1)

end

end A080848.P9311386382751514441

namespace A080848

/-- `(n+1)*(A231821(n+1)-1)` -/
def P9311386382751514441.Spec : Prop :=
  ∀ n, P9311386382751514441.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9311386382751514441.correct : P9311386382751514441.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P9311386382751514441.a, A080848.P7283304606114589538.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A231821, A231821.P12304754178482988977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P7647285123071832901

`(n+1)*(4-A129979(n+1))`
-/

namespace A080848.P7647285123071832901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (4 - A129979 (n + 1))

end

end A080848.P7647285123071832901

namespace A080848

/-- `(n+1)*(4-A129979(n+1))` -/
def P7647285123071832901.Spec : Prop :=
  ∀ n, P7647285123071832901.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7647285123071832901.correct : P7647285123071832901.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P7647285123071832901.a, A080848.P7283304606114589538.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A129979, A129979.P5213750874207387056.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P6504457730582928494

`(n+1)*(A162512(n+1)%2+2)`
-/

namespace A080848.P6504457730582928494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (Int.tmod (A162512 (n + 1)) 2 + 2)

end

end A080848.P6504457730582928494

namespace A080848

/-- `(n+1)*(A162512(n+1)%2+2)` -/
def P6504457730582928494.Spec : Prop :=
  ∀ n, P6504457730582928494.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P14203158105503053311

`(n+1)*(A076369(n+1)-(n-1))`
-/

namespace A080848.P14203158105503053311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A076369 (n + 1) - ((n : ℤ) - 1))

end

end A080848.P14203158105503053311

namespace A080848

/-- `(n+1)*(A076369(n+1)-(n-1))` -/
def P14203158105503053311.Spec : Prop :=
  ∀ n, P14203158105503053311.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14203158105503053311.correct : P14203158105503053311.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P14203158105503053311.a, A080848.P7283304606114589538.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P5025269854349518855

`(n+1)*A036584(A293227(n+1))`
-/

namespace A080848.P5025269854349518855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A036584 (A293227 (n + 1)).toNat

end

end A080848.P5025269854349518855

namespace A080848

/-- `(n+1)*A036584(A293227(n+1))` -/
def P5025269854349518855.Spec : Prop :=
  ∀ n, P5025269854349518855.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P4992438696706801781

`(n+1)*A068073(A349912(n+1))`
-/

namespace A080848.P4992438696706801781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A068073 (A349912 (n + 1)).toNat

end

end A080848.P4992438696706801781

namespace A080848

/-- `(n+1)*A068073(A349912(n+1))` -/
def P4992438696706801781.Spec : Prop :=
  ∀ n, P4992438696706801781.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P8390526732411707591

`(n+1)*A004572(A074823(n+1)+1)`
-/

namespace A080848.P8390526732411707591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A004572 (A074823 (n + 1) + 1).toNat

end

end A080848.P8390526732411707591

namespace A080848

/-- `(n+1)*A004572(A074823(n+1)+1)` -/
def P8390526732411707591.Spec : Prop :=
  ∀ n, P8390526732411707591.a n = A080848 (n + 1)

end A080848

/-! ## A080848.P5788385292606313130

`A000096(n+1)+A055615(n+1)-A000217(n)`
-/

namespace A080848.P5788385292606313130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (n + 1) + (A055615 (n + 1) - A000217 n)

end

end A080848.P5788385292606313130

namespace A080848

/-- `A000096(n+1)+A055615(n+1)-A000217(n)` -/
def P5788385292606313130.Spec : Prop :=
  ∀ n, P5788385292606313130.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5788385292606313130.correct : P5788385292606313130.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P5788385292606313130.a, A080848.P7283304606114589538.a, A000096, A000096.P6925830517264718723.a, A000217, A000217.P10269402890581615239.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A055615, A055615.P8993130195977213181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P3395902458232331999

`A002378(n+1)+A055615(n+1)-A002378(n)`
-/

namespace A080848.P3395902458232331999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (n + 1) + (A055615 (n + 1) - A002378 n)

end

end A080848.P3395902458232331999

namespace A080848

/-- `A002378(n+1)+A055615(n+1)-A002378(n)` -/
def P3395902458232331999.Spec : Prop :=
  ∀ n, P3395902458232331999.a n = A080848 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3395902458232331999.correct : P3395902458232331999.Spec := by
  intro n
  simp only [A080848, Nat.add_sub_cancel, A080848.P3395902458232331999.a, A080848.P7283304606114589538.a, A002378, A002378.P6342434596694243671.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A055615, A055615.P8993130195977213181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080848

/-! ## A080848.P224097615757115530

`abs((A181434(n+1)/2+1)*2*(n+1))`
-/

namespace A080848.P224097615757115530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |((A181434 (n + 1) : ℚ) / 2 + 1) * (2 * (n + 1) : ℚ)|

end

end A080848.P224097615757115530

namespace A080848

/-- `abs((A181434(n+1)/2+1)*2*(n+1))` -/
def P224097615757115530.Spec : Prop :=
  ∀ n, P224097615757115530.a n = (A080848 (n + 1) : ℚ)

end A080848

/-!
# A080849: a(n) = (mu(n)+2)*n^2, where mu is the Moebius function (A008683).

The programs for A080849, the canonical program `A080849.P2950935866036155147` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080849 has offset 1).

The definition of A080849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A008683(n+1)+2)*(n+1)²` (program `A080849.P2950935866036155147`, by `A080849.P2950935866036155147.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080849.P14518128900101485434

`(n+1)*A080848(n+1)`
-/

namespace A080849.P14518128900101485434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A080848 (n + 1)

end

end A080849.P14518128900101485434

namespace A080849

/-- `(n+1)*A080848(n+1)` -/
def P14518128900101485434.Spec : Prop :=
  ∀ n, P14518128900101485434.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14518128900101485434.correct : P14518128900101485434.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P14518128900101485434.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080848, A080848.P7283304606114589538.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P2950935866036155147

`(A008683(n+1)+2)*(n+1)²`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080849

/-- `(A008683(n+1)+2)*(n+1)²` -/
def P2950935866036155147.Spec : Prop :=
  ∀ n, P2950935866036155147.a n = A080849 (n + 1)

theorem P2950935866036155147.correct : P2950935866036155147.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel]

end A080849

/-! ## A080849.P5989520738049019981

`A000290(n+1)*A080847(n+1)`
-/

namespace A080849.P5989520738049019981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) * A080847 (n + 1)

end

end A080849.P5989520738049019981

namespace A080849

/-- `A000290(n+1)*A080847(n+1)` -/
def P5989520738049019981.Spec : Prop :=
  ∀ n, P5989520738049019981.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5989520738049019981.correct : P5989520738049019981.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P5989520738049019981.a, A080849.P2950935866036155147.a, A000290, A000290.P12206242496348924484.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080847, A080847.P17042895332239696920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P17668265418354365127

`(n+1)*(round(1/∏{e}[n+1, -#²])+2)*(n+1)`
-/

namespace A080849.P17668265418354365127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) + 2) * (n + 1 : ℤ)

end

end A080849.P17668265418354365127

namespace A080849

/-- `(n+1)*(round(1/∏{e}[n+1, -#²])+2)*(n+1)` -/
def P17668265418354365127.Spec : Prop :=
  ∀ n, P17668265418354365127.a n = A080849 (n + 1)

end A080849

/-! ## A080849.P1470273552226840284

`(n+1)²*A080847(n+1)`
-/

namespace A080849.P1470273552226840284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A080847 (n + 1)

end

end A080849.P1470273552226840284

namespace A080849

/-- `(n+1)²*A080847(n+1)` -/
def P1470273552226840284.Spec : Prop :=
  ∀ n, P1470273552226840284.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1470273552226840284.correct : P1470273552226840284.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P1470273552226840284.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080847, A080847.P17042895332239696920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P13821417825357303199

`(A007423(n+1)+1)*(n+1)²`
-/

namespace A080849.P13821417825357303199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007423 (n + 1) + 1) * ((n + 1) ^ 2 : ℤ)

end

end A080849.P13821417825357303199

namespace A080849

/-- `(A007423(n+1)+1)*(n+1)²` -/
def P13821417825357303199.Spec : Prop :=
  ∀ n, P13821417825357303199.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13821417825357303199.correct : P13821417825357303199.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P13821417825357303199.a, A080849.P2950935866036155147.a, A007423, A007423.P17981127199039660822.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P8501107039993904332

`(1+A061669(n+1)+n)*(n+1)`
-/

namespace A080849.P8501107039993904332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (A061669 (n + 1) + (n : ℤ))) * (n + 1 : ℤ)

end

end A080849.P8501107039993904332

namespace A080849

/-- `(1+A061669(n+1)+n)*(n+1)` -/
def P8501107039993904332.Spec : Prop :=
  ∀ n, P8501107039993904332.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8501107039993904332.correct : P8501107039993904332.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P8501107039993904332.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061669, A061669.P9904449998917605232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P3402320938850045996

`(A162512(n+1)%2+2)*(n+1)²`
-/

namespace A080849.P3402320938850045996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A162512 (n + 1)) 2 + 2) * ((n + 1) ^ 2 : ℤ)

end

end A080849.P3402320938850045996

namespace A080849

/-- `(A162512(n+1)%2+2)*(n+1)²` -/
def P3402320938850045996.Spec : Prop :=
  ∀ n, P3402320938850045996.a n = A080849 (n + 1)

end A080849

/-! ## A080849.P6200177745304849635

`(A076369(n+1)-n+1)*(n+1)²`
-/

namespace A080849.P6200177745304849635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A076369 (n + 1) - (n : ℤ) + 1) * ((n + 1) ^ 2 : ℤ)

end

end A080849.P6200177745304849635

namespace A080849

/-- `(A076369(n+1)-n+1)*(n+1)²` -/
def P6200177745304849635.Spec : Prop :=
  ∀ n, P6200177745304849635.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6200177745304849635.correct : P6200177745304849635.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P6200177745304849635.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P14070376765395528085

`(n+1)²+A334657(n+1)+(n+1)²`
-/

namespace A080849.P14070376765395528085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + (A334657 (n + 1) + ((n + 1) ^ 2 : ℤ))

end

end A080849.P14070376765395528085

namespace A080849

/-- `(n+1)²+A334657(n+1)+(n+1)²` -/
def P14070376765395528085.Spec : Prop :=
  ∀ n, P14070376765395528085.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14070376765395528085.correct : P14070376765395528085.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P14070376765395528085.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A334657, A334657.P15465611070505972424.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P16736695259212156623

`(n+1)²*A231821(n+1)-(n+1)²`
-/

namespace A080849.P16736695259212156623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A231821 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A080849.P16736695259212156623

namespace A080849

/-- `(n+1)²*A231821(n+1)-(n+1)²` -/
def P16736695259212156623.Spec : Prop :=
  ∀ n, P16736695259212156623.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16736695259212156623.correct : P16736695259212156623.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P16736695259212156623.a, A080849.P2950935866036155147.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A231821, A231821.P12304754178482988977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-! ## A080849.P7637144840789566492

`A080848(n+1)²/A080847(n+1)`
-/

namespace A080849.P7637144840789566492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080848 (n + 1) ^ 2 : ℚ) / (A080847 (n + 1) : ℚ)

end

end A080849.P7637144840789566492

namespace A080849

/-- `A080848(n+1)²/A080847(n+1)` -/
def P7637144840789566492.Spec : Prop :=
  ∀ n, P7637144840789566492.a n = (A080849 (n + 1) : ℚ)

end A080849

/-! ## A080849.P9685234111931156891

`A334657(n+1)+A000290(n+1)+A000290(n+1)`
-/

namespace A080849.P9685234111931156891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334657 (n + 1) + A000290 (n + 1) + A000290 (n + 1)

end

end A080849.P9685234111931156891

namespace A080849

/-- `A334657(n+1)+A000290(n+1)+A000290(n+1)` -/
def P9685234111931156891.Spec : Prop :=
  ∀ n, P9685234111931156891.a n = A080849 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9685234111931156891.correct : P9685234111931156891.Spec := by
  intro n
  simp only [A080849, Nat.add_sub_cancel, A080849.P9685234111931156891.a, A080849.P2950935866036155147.a, A000290, A000290.P12206242496348924484.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A334657, A334657.P15465611070505972424.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080849

/-!
# A080850: Number triangle related to a problem of Knuth.

The programs for A080850, the canonical program `A080850.P2028030586859551299` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080850 has offset 0).

The definition of A080850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080850.P12461703299050179514

`A128175(n+1)-T(n-1,k+1)` with `a(0)=1`
-/

namespace A080850.P12461703299050179514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A128175 (n + 1) - SequenceMachineLib.triUpRight a n

end

end A080850.P12461703299050179514

namespace A080850

/-- `A128175(n+1)-T(n-1,k+1)` -/
def P12461703299050179514.Spec : Prop :=
  ∀ n, P12461703299050179514.a n = A080850 n

end A080850

/-! ## A080850.P2028030586859551299

`A134318(n)/A232089(n)-T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A080850

/-- `A134318(n)/A232089(n)-T(n-1,k+1)` -/
def P2028030586859551299.Spec : Prop :=
  ∀ n, P2028030586859551299.a n = (A080850 n : ℚ)

end A080850

/-! ## A080850.P9663744143531263396

`A133729(n+1)/A158405(n+1)-T(n-1,k+1)` with `a(0)=1`
-/

namespace A080850.P9663744143531263396
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A133729 (n + 1) : ℚ) / (A158405 (n + 1) : ℚ) - SequenceMachineLib.triUpRight a n

end

end A080850.P9663744143531263396

namespace A080850

/-- `A133729(n+1)/A158405(n+1)-T(n-1,k+1)` -/
def P9663744143531263396.Spec : Prop :=
  ∀ n, P9663744143531263396.a n = (A080850 n : ℚ)

end A080850

/-! ## A080850.P7502388937212197173

`A159255(lt[A113360(n+3), A113360(n)])`
-/

namespace A080850.P7502388937212197173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113360 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159255 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A080850.P7502388937212197173

namespace A080850

/-- `A159255(lt[A113360(n+3), A113360(n)])` -/
def P7502388937212197173.Spec : Prop :=
  ∀ n, P7502388937212197173.a n = A080850 n

end A080850

/-! ## A080850.P17216396852418819698

`∑{e}[A246117(A115104(n+1)), #]+1`
-/

namespace A080850.P17216396852418819698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246117 (A115104 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A080850.P17216396852418819698

namespace A080850

/-- `∑{e}[A246117(A115104(n+1)), #]+1` -/
def P17216396852418819698.Spec : Prop :=
  ∀ n, (P17216396852418819698.a n : ℤ) = A080850 n

end A080850

/-!
# A080851: Square array of pyramidal numbers, read by antidiagonals.

The programs for A080851, the canonical program `A080851.P4710233518595234524` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080851 has offset 0).

The definition of A080851 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080851.P4710233518595234524

`C(col(n)+3, 3)+(row(n)-col(n)-1)*C(col(n)+2, 3)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080851

/-- `C(col(n)+3, 3)+(row(n)-col(n)-1)*C(col(n)+2, 3)` -/
def P4710233518595234524.Spec : Prop :=
  ∀ n, P4710233518595234524.a n = A080851 n

theorem P4710233518595234524.correct : P4710233518595234524.Spec := by
  intro n
  simp only [A080851]

end A080851

/-! ## A080851.P12188449760474174312

`(col(n)+1)*(col(n)+2)*(col(n)*(row(n)-col(n))+3)/6`
-/

namespace A080851.P12188449760474174312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triCol n + 2) : ℤ) * ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 3) : ℚ) / 6

end

end A080851.P12188449760474174312

namespace A080851

/-- `(col(n)+1)*(col(n)+2)*(col(n)*(row(n)-col(n))+3)/6` -/
def P12188449760474174312.Spec : Prop :=
  ∀ n, P12188449760474174312.a n = (A080851 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12188449760474174312.correct : P12188449760474174312.Spec := by
  intro n
  simp only [A080851, Nat.add_sub_cancel, A080851.P12188449760474174312.a, A080851.P4710233518595234524.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080851

/-! ## A080851.P9897022703671652796

`A057145(2+n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A080851.P9897022703671652796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057145 (2 + n) + SequenceMachineLib.triUpLeft a n

end

end A080851.P9897022703671652796

namespace A080851

/-- `A057145(2+n)+T(n-1,k-1)` -/
def P9897022703671652796.Spec : Prop :=
  ∀ n, P9897022703671652796.a n = A080851 n

end A080851

/-! ## A080851.P18329067213222068228

`A139600(n)+T(n-1,k-1)+1+col(n)*(row(n)-col(n))` with `a(0)=1`
-/

namespace A080851.P18329067213222068228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A139600 n + (SequenceMachineLib.triUpLeft a n + (1 + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))))

end

end A080851.P18329067213222068228

namespace A080851

/-- `A139600(n)+T(n-1,k-1)+1+col(n)*(row(n)-col(n))` -/
def P18329067213222068228.Spec : Prop :=
  ∀ n, P18329067213222068228.a n = A080851 n

end A080851

/-! ## A080851.P9853192738504944302

`T(n-1,k-1)+A244911(n)+A002262(n)` with `a(0)=1`
-/

namespace A080851.P9853192738504944302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A244911 n + A002262 n)

end

end A080851.P9853192738504944302

namespace A080851

/-- `T(n-1,k-1)+A244911(n)+A002262(n)` -/
def P9853192738504944302.Spec : Prop :=
  ∀ n, P9853192738504944302.a n = A080851 n

end A080851

/-! ## A080851.P18171032196027962243

`T(n-1,k-1)+A004247(n)+A139600(n)+1` with `a(0)=1`
-/

namespace A080851.P18171032196027962243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A004247 n + (A139600 n + 1))

end

end A080851.P18171032196027962243

namespace A080851

/-- `T(n-1,k-1)+A004247(n)+A139600(n)+1` -/
def P18171032196027962243.Spec : Prop :=
  ∀ n, P18171032196027962243.a n = A080851 n

end A080851

/-! ## A080851.P12443968886566488645

`T(n-1,k-1)+A086273(n+1)-A143844(n)` with `a(0)=1`
-/

namespace A080851.P12443968886566488645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A086273 (n + 1) - A143844 n)

end

end A080851.P12443968886566488645

namespace A080851

/-- `T(n-1,k-1)+A086273(n+1)-A143844(n)` -/
def P12443968886566488645.Spec : Prop :=
  ∀ n, P12443968886566488645.a n = A080851 n

end A080851

/-! ## A080851.P14506851219205608075

`T(n-1,k-1)+A244911(n)+n-A057944(n)` with `a(0)=1`
-/

namespace A080851.P14506851219205608075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A244911 n + ((n : ℤ) - A057944 n))

end

end A080851.P14506851219205608075

namespace A080851

/-- `T(n-1,k-1)+A244911(n)+n-A057944(n)` -/
def P14506851219205608075.Spec : Prop :=
  ∀ n, P14506851219205608075.a n = A080851 n

end A080851

/-! ## A080851.P4822058462173936300

`A139600(comp[∑[n]])+T(n-1,k-1)` with `a(0)=1`
-/

namespace A080851.P4822058462173936300
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A139600 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + SequenceMachineLib.triUpLeft a n

end

end A080851.P4822058462173936300

namespace A080851

/-- `A139600(comp[∑[n]])+T(n-1,k-1)` -/
def P4822058462173936300.Spec : Prop :=
  ∀ n, P4822058462173936300.a n = A080851 n

end A080851

/-! ## A080851.P15449721972601316123

`A134394(A038722(n+1))+T(n-1,k-1)` with `a(0)=1`
-/

namespace A080851.P15449721972601316123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134394 (A038722 (n + 1)).toNat + SequenceMachineLib.triUpLeft a n

end

end A080851.P15449721972601316123

namespace A080851

/-- `A134394(A038722(n+1))+T(n-1,k-1)` -/
def P15449721972601316123.Spec : Prop :=
  ∀ n, P15449721972601316123.a n = A080851 n

end A080851

/-!
# A080852: Square array of 4D pyramidal numbers, read by antidiagonals.

The programs for A080852, the canonical program `A080852.P18373361588694276831` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080852 has offset 0).

The definition of A080852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080852.P18373361588694276831

`C(col(n)+4, 4)+(row(n)-col(n)-1)*C(col(n)+3, 4)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080852

/-- `C(col(n)+4, 4)+(row(n)-col(n)-1)*C(col(n)+3, 4)` -/
def P18373361588694276831.Spec : Prop :=
  ∀ n, P18373361588694276831.a n = A080852 n

theorem P18373361588694276831.correct : P18373361588694276831.Spec := by
  intro n
  simp only [A080852]

end A080852

/-! ## A080852.P4735202921100921263

`C(col(n)+3, 3)+(row(n)-col(n))*C(col(n)+3, 4)`
-/

namespace A080852.P4735202921100921263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triCol n + 3) 3 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (Nat.choose (SequenceMachineLib.triCol n + 3) 4 : ℤ)

end

end A080852.P4735202921100921263

namespace A080852

/-- `C(col(n)+3, 3)+(row(n)-col(n))*C(col(n)+3, 4)` -/
def P4735202921100921263.Spec : Prop :=
  ∀ n, P4735202921100921263.a n = A080852 n

/-- Found by the tactic `unfold_references`. -/
theorem P4735202921100921263.correct : P4735202921100921263.Spec := by
  intro n
  simp only [A080852, Nat.add_sub_cancel, A080852.P4735202921100921263.a, A080852.P18373361588694276831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080852

/-! ## A080852.P73420978984854686

`A080851(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A080852.P73420978984854686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A080851 n + SequenceMachineLib.triUpLeft a n

end

end A080852.P73420978984854686

namespace A080852

/-- `A080851(n)+T(n-1,k-1)` -/
def P73420978984854686.Spec : Prop :=
  ∀ n, P73420978984854686.a n = A080852 n

end A080852

/-! ## A080852.P17299192039308186044

`T(n-1,k-1)+A261720(n+1)-A000292(A002262(n))` with `a(0)=1`
-/

namespace A080852.P17299192039308186044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A261720 (n + 1) - A000292 (A002262 n).toNat)

end

end A080852.P17299192039308186044

namespace A080852

/-- `T(n-1,k-1)+A261720(n+1)-A000292(A002262(n))` -/
def P17299192039308186044.Spec : Prop :=
  ∀ n, P17299192039308186044.a n = A080852 n

end A080852

/-! ## A080852.P1960960411526073852

`T(n-1,k-1)+A261720(n+1)-A000292(val(A036561(n), 3))` with `a(0)=1`
-/

namespace A080852.P1960960411526073852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (A261720 (n + 1) - A000292 (SequenceMachineLib.valuation (A036561 n).toNat 3))

end

end A080852.P1960960411526073852

namespace A080852

/-- `T(n-1,k-1)+A261720(n+1)-A000292(val(A036561(n), 3))` -/
def P1960960411526073852.Spec : Prop :=
  ∀ n, P1960960411526073852.a n = A080852 n

end A080852

/-!
# A080853: Square array of generalized polygonal numbers, read by antidiagonals.

The programs for A080853, the canonical program `A080853.P3766737024574548066` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080853 has offset 0).

The definition of A080853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080853.P543042551652096116

`(col(n)*(col(n)-1)*(row(n)-col(n))²+2*col(n)*(row(n)-col(n))+2)/2`
-/

namespace A080853.P543042551652096116
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triCol n : ℤ) - 1) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 + (2 * SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 2 : ℚ) / 2

end

end A080853.P543042551652096116

namespace A080853

/-- `(col(n)*(col(n)-1)*(row(n)-col(n))²+2*col(n)*(row(n)-col(n))+2)/2` -/
def P543042551652096116.Spec : Prop :=
  ∀ n, P543042551652096116.a n = (A080853 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P543042551652096116.correct : P543042551652096116.Spec := by
  intro n
  simp only [A080853, Nat.add_sub_cancel, A080853.P543042551652096116.a, A080853.P3766737024574548066.a, A139600, A139600.P2385885643436997506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080853

/-! ## A080853.P3766737024574548066

`(row(n)-col(n))*A139600(n)+1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080853

/-- `(row(n)-col(n))*A139600(n)+1` -/
def P3766737024574548066.Spec : Prop :=
  ∀ n, P3766737024574548066.a n = A080853 n

theorem P3766737024574548066.correct : P3766737024574548066.Spec := by
  intro n
  simp only [A080853]

end A080853

/-! ## A080853.P6366052973884127769

`A285192(n)+1-A062707(n)`
-/

namespace A080853.P6366052973884127769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285192 n + (1 - A062707 n)

end

end A080853.P6366052973884127769

namespace A080853

/-- `A285192(n)+1-A062707(n)` -/
def P6366052973884127769.Spec : Prop :=
  ∀ n, P6366052973884127769.a n = A080853 n

end A080853

/-! ## A080853.P9168002302931275366

`A025581(n)*A139600(n)+1`
-/

namespace A080853.P9168002302931275366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A139600 n + 1

end

end A080853.P9168002302931275366

namespace A080853

/-- `A025581(n)*A139600(n)+1` -/
def P9168002302931275366.Spec : Prop :=
  ∀ n, P9168002302931275366.a n = A080853 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9168002302931275366.correct : P9168002302931275366.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080853] [A080853.P9168002302931275366.a, A080853.P3766737024574548066.a] []

end A080853

/-! ## A080853.P14400545971311396976

`A285192(n)+2-A101321(n)`
-/

namespace A080853.P14400545971311396976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285192 n + (2 - A101321 n)

end

end A080853.P14400545971311396976

namespace A080853

/-- `A285192(n)+2-A101321(n)` -/
def P14400545971311396976.Spec : Prop :=
  ∀ n, P14400545971311396976.a n = A080853 n

end A080853

/-! ## A080853.P4382216278735816275

`A000217(A077028(n))-A062707(n)`
-/

namespace A080853.P4382216278735816275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A077028 n).toNat - A062707 n

end

end A080853.P4382216278735816275

namespace A080853

/-- `A000217(A077028(n))-A062707(n)` -/
def P4382216278735816275.Spec : Prop :=
  ∀ n, P4382216278735816275.a n = A080853 n

end A080853

/-! ## A080853.P10024320338251704325

`A000124(A077028(n))-A101321(n)`
-/

namespace A080853.P10024320338251704325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A077028 n).toNat - A101321 n

end

end A080853.P10024320338251704325

namespace A080853

/-- `A000124(A077028(n))-A101321(n)` -/
def P10024320338251704325.Spec : Prop :=
  ∀ n, P10024320338251704325.a n = A080853 n

end A080853

/-! ## A080853.P8031281038807290443

`A000124(A004247(n)+1)-A101321(n)`
-/

namespace A080853.P8031281038807290443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A004247 n + 1).toNat - A101321 n

end

end A080853.P8031281038807290443

namespace A080853

/-- `A000124(A004247(n)+1)-A101321(n)` -/
def P8031281038807290443.Spec : Prop :=
  ∀ n, P8031281038807290443.a n = A080853 n

end A080853

/-! ## A080853.P4671054927490993234

`A285192(n)+A024000(A062707(n))`
-/

namespace A080853.P4671054927490993234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285192 n + A024000 (A062707 n).toNat

end

end A080853.P4671054927490993234

namespace A080853

/-- `A285192(n)+A024000(A062707(n))` -/
def P4671054927490993234.Spec : Prop :=
  ∀ n, P4671054927490993234.a n = A080853 n

end A080853

/-! ## A080853.P12453176524420447558

`A239331(n)-A004247(n)`
-/

namespace A080853.P12453176524420447558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239331 n - A004247 n

end

end A080853.P12453176524420447558

namespace A080853

/-- `A239331(n)-A004247(n)` -/
def P12453176524420447558.Spec : Prop :=
  ∀ n, P12453176524420447558.a n = A080853 n

end A080853

/-!
# A080854: Numbers which can be expressed as the sum of two distinct primes in exactly five ways.

The programs for A080854, there is no canonical definition to state claims against.
-/

/-! ## A080854.P8993532963098443940

`eq[5, A347550(n)]`
-/

namespace A080854.P8993532963098443940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347550 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080854.P8993532963098443940

/-! ## A080854.P112297062400786290

`eq[11, or(1, A002126(n))]`
-/

namespace A080854.P112297062400786290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002126 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080854.P112297062400786290

/-! ## A080854.P5100012799622990631

`eq[5, A117929(1+n)]+1`
-/

namespace A080854.P5100012799622990631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117929 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080854.P5100012799622990631

/-! ## A080854.P9705967251178217189

`2*(eq[5, A061357(n+1)]+1)`
-/

namespace A080854.P9705967251178217189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061357 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A080854.P9705967251178217189

/-! ## A080854.P16705551712618150823

`eq[5, floor(A002126(abs(1-n)+1)/2)]`
-/

namespace A080854.P16705551712618150823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002126 (|1 - (n : ℤ)| + 1).toNat : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080854.P16705551712618150823

/-!
# A080855: a(n) = (9*n^2 - 3*n + 2)/2.

The programs for A080855, the canonical program `A080855.P11017831889788592155` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080855 has offset 0).

The definition of A080855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9*n²-3*n+2)/2` (program `A080855.P16973719529028597133`, by `A080855.P16973719529028597133.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080855.P11379711840234239783

`C(3*n, 2)+1`
-/

namespace A080855.P11379711840234239783
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 2 + 1

end

end A080855.P11379711840234239783

namespace A080855

/-- `C(3*n, 2)+1` -/
def P11379711840234239783.Spec : Prop :=
  ∀ n, (P11379711840234239783.a n : ℤ) = A080855 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11379711840234239783.correct : P11379711840234239783.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080855] [A080855.P11379711840234239783.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P14122088988978460447

`ogf((1+x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A080855.P14122088988978460447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 7] [1, -3, 3, -1] n

end

end A080855.P14122088988978460447

namespace A080855

/-- `ogf((1+x+7x^2)/(1-3x+3x^2-x^3))` -/
def P14122088988978460447.Spec : Prop :=
  ∀ n, P14122088988978460447.a n = A080855 n

/-- Found by the tactic `generating_function`. -/
theorem P14122088988978460447.correct : P14122088988978460447.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080855, Nat.add_sub_cancel, A080855.P14122088988978460447.a, A080855.P11017831889788592155.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080855

/-! ## A080855.P11017831889788592155

`9*n+a(n-1)-6` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080855

/-- `9*n+a(n-1)-6` -/
def P11017831889788592155.Spec : Prop :=
  ∀ n, P11017831889788592155.a n = A080855 n

theorem P11017831889788592155.correct : P11017831889788592155.Spec := by
  intro n
  simp only [A080855]

end A080855

/-! ## A080855.P16973719529028597133

`(9*n²-3*n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080855.P16973719529028597133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * n ^ 2 : ℤ) - (3 * n : ℤ) + 2 : ℚ) / 2

end

end A080855.P16973719529028597133

namespace A080855

/-- `(9*n²-3*n+2)/2` -/
def P16973719529028597133.Spec : Prop :=
  ∀ n, P16973719529028597133.a n = (A080855 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P16973719529028597133.correct : P16973719529028597133.Spec := by
  intro n
  induction n with
  | zero => simp [A080855, A080855.P16973719529028597133.a, A080855.P11017831889788592155.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080855, Nat.add_sub_cancel, A080855.P16973719529028597133.a, A080855.P11017831889788592155.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080855

/-! ## A080855.P7075387628512483199

`A227776(n)-3*A000217(n)`
-/

namespace A080855.P7075387628512483199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227776 n - 3 * A000217 n

end

end A080855.P7075387628512483199

namespace A080855

/-- `A227776(n)-3*A000217(n)` -/
def P7075387628512483199.Spec : Prop :=
  ∀ n, P7075387628512483199.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7075387628512483199.correct : P7075387628512483199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P7075387628512483199.a, A080855.P11017831889788592155.a] [A000217, A000217.P10269402890581615239.a, A227776, A227776.P10684709739672148907.a]

end A080855

/-! ## A080855.P18205164457706984244

`A152947(3*n+1)`
-/

namespace A080855.P18205164457706984244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (3 * n + 1)

end

end A080855.P18205164457706984244

namespace A080855

/-- `A152947(3*n+1)` -/
def P18205164457706984244.Spec : Prop :=
  ∀ n, P18205164457706984244.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18205164457706984244.correct : P18205164457706984244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P18205164457706984244.a, A080855.P11017831889788592155.a] [A152947, A152947.P16367813442806996368.a]

end A080855

/-! ## A080855.P8196424438493312858

`∑[a(n-1)+9]` with `a(0)=1, a(1)=3`
-/

namespace A080855.P8196424438493312858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080855.P8196424438493312858

namespace A080855

/-- `∑[a(n-1)+9]` -/
def P8196424438493312858.Spec : Prop :=
  ∀ n, (P8196424438493312858.a n : ℤ) = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8196424438493312858.correct : P8196424438493312858.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P8196424438493312858.f1, A080855.P8196424438493312858.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P12139382641363029448

`abs(xor(-1, C(3*n, 2)))`
-/

namespace A080855.P12139382641363029448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (-1) (Nat.choose (3 * n) 2 : ℤ)|

end

end A080855.P12139382641363029448

namespace A080855

/-- `abs(xor(-1, C(3*n, 2)))` -/
def P12139382641363029448.Spec : Prop :=
  ∀ n, P12139382641363029448.a n = A080855 n

end A080855

/-! ## A080855.P5788122530385091845

`-xor(-1, C(3*n, 2))`
-/

namespace A080855.P5788122530385091845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-1) (Nat.choose (3 * n) 2 : ℤ)

end

end A080855.P5788122530385091845

namespace A080855

/-- `-xor(-1, C(3*n, 2))` -/
def P5788122530385091845.Spec : Prop :=
  ∀ n, P5788122530385091845.a n = A080855 n

end A080855

/-! ## A080855.P6107869278497202216

`∑{#}[2, C(n, #)*3^#]`
-/

namespace A080855.P6107869278497202216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * 3 ^ k

end

end A080855.P6107869278497202216

namespace A080855

/-- `∑{#}[2, C(n, #)*3^#]` -/
def P6107869278497202216.Spec : Prop :=
  ∀ n, (P6107869278497202216.a n : ℤ) = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6107869278497202216.correct : P6107869278497202216.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P6107869278497202216.f1, A080855.P6107869278497202216.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P13351278800876629213

`∑[ogf((1+x+7x^2)/(1-2x+x^2))]`
-/

namespace A080855.P13351278800876629213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 7] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080855.P13351278800876629213

namespace A080855

/-- `∑[ogf((1+x+7x^2)/(1-2x+x^2))]` -/
def P13351278800876629213.Spec : Prop :=
  ∀ n, P13351278800876629213.a n = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13351278800876629213.correct : P13351278800876629213.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P13351278800876629213.f1, A080855.P13351278800876629213.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P17375967821659989232

`7-∑[a(n-1)-9]` with `a(0)=6`
-/

namespace A080855.P17375967821659989232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080855.P17375967821659989232

namespace A080855

/-- `7-∑[a(n-1)-9]` -/
def P17375967821659989232.Spec : Prop :=
  ∀ n, P17375967821659989232.a n = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17375967821659989232.correct : P17375967821659989232.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P17375967821659989232.f1, A080855.P17375967821659989232.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P18096491646903810897

`(2*n)²-(n-1-C(n, 2))`
-/

namespace A080855.P18096491646903810897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - ((n : ℤ) - 1 - (Nat.choose n 2 : ℤ))

end

end A080855.P18096491646903810897

namespace A080855

/-- `(2*n)²-(n-1-C(n, 2))` -/
def P18096491646903810897.Spec : Prop :=
  ∀ n, P18096491646903810897.a n = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18096491646903810897.correct : P18096491646903810897.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P18096491646903810897.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P7037097405163653547

`a(n-1)-3*(2-3*n)` with `a(0)=1`
-/

namespace A080855.P7037097405163653547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 3 * (2 - (3 * n : ℤ))

end

end A080855.P7037097405163653547

namespace A080855

/-- `a(n-1)-3*(2-3*n)` -/
def P7037097405163653547.Spec : Prop :=
  ∀ n, P7037097405163653547.a n = A080855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7037097405163653547.correct : P7037097405163653547.Spec := by
  sequence_tactic Tactics.keepers_merged [A080855] [A080855.P7037097405163653547.a, A080855.P11017831889788592155.a] []

end A080855

/-! ## A080855.P6354115188167487956

`abs(abs(1-n)-C(3*n, 2)-n)`
-/

namespace A080855.P6354115188167487956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|1 - (n : ℤ)| - (Nat.choose (3 * n) 2 : ℤ) - (n : ℤ))|

end

end A080855.P6354115188167487956

namespace A080855

/-- `abs(abs(1-n)-C(3*n, 2)-n)` -/
def P6354115188167487956.Spec : Prop :=
  ∀ n, P6354115188167487956.a n = A080855 n

end A080855

/-! ## A080855.P3931765859490849735

`A062741(n)+1`
-/

namespace A080855.P3931765859490849735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 n + 1

end

end A080855.P3931765859490849735

namespace A080855

/-- `A062741(n)+1` -/
def P3931765859490849735.Spec : Prop :=
  ∀ n, P3931765859490849735.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3931765859490849735.correct : P3931765859490849735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P3931765859490849735.a, A080855.P11017831889788592155.a] [A062741, A062741.P8795457046949095258.a]

end A080855

/-! ## A080855.P3371947251821839493

`A140064(n)+n`
-/

namespace A080855.P3371947251821839493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140064 n + (n : ℤ)

end

end A080855.P3371947251821839493

namespace A080855

/-- `A140064(n)+n` -/
def P3371947251821839493.Spec : Prop :=
  ∀ n, P3371947251821839493.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3371947251821839493.correct : P3371947251821839493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P3371947251821839493.a, A080855.P11017831889788592155.a] [A140064, A140064.P7353964558817087415.a]

end A080855

/-! ## A080855.P13139495140201154349

`A276819(n)-n`
-/

namespace A080855.P13139495140201154349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276819 n - (n : ℤ)

end

end A080855.P13139495140201154349

namespace A080855

/-- `A276819(n)-n` -/
def P13139495140201154349.Spec : Prop :=
  ∀ n, P13139495140201154349.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13139495140201154349.correct : P13139495140201154349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P13139495140201154349.a, A080855.P11017831889788592155.a] [A276819, A276819.P10114342423501417068.a]

end A080855

/-! ## A080855.P10398401985055436858

`A172043(n)-∑[n]`
-/

namespace A080855.P10398401985055436858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172043 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080855.P10398401985055436858

namespace A080855

/-- `A172043(n)-∑[n]` -/
def P10398401985055436858.Spec : Prop :=
  ∀ n, P10398401985055436858.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10398401985055436858.correct : P10398401985055436858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P10398401985055436858.f1, A080855.P10398401985055436858.a, A080855.P11017831889788592155.a] [A172043, A172043.P1662803192776030026.a]

end A080855

/-! ## A080855.P10601820676736333430

`3*A000326(n)+1`
-/

namespace A080855.P10601820676736333430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000326 n + 1

end

end A080855.P10601820676736333430

namespace A080855

/-- `3*A000326(n)+1` -/
def P10601820676736333430.Spec : Prop :=
  ∀ n, P10601820676736333430.a n = A080855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10601820676736333430.correct : P10601820676736333430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080855] [A080855.P10601820676736333430.a, A080855.P11017831889788592155.a] [A000326, A000326.P15785277619453972366.a]

end A080855

/-!
# A080856: a(n) = 8*n^2 - 4*n + 1.

The programs for A080856, the canonical program `A080856.P3251155691184586344` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080856 has offset 0).

The definition of A080856 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*n²-4*n+1` (program `A080856.P3251155691184586344`, by `A080856.P3251155691184586344.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080856.P14672729199287591126

`ogf((1+2x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A080856.P14672729199287591126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 13] [1, -3, 3, -1] n

end

end A080856.P14672729199287591126

namespace A080856

/-- `ogf((1+2x+13x^2)/(1-3x+3x^2-x^3))` -/
def P14672729199287591126.Spec : Prop :=
  ∀ n, P14672729199287591126.a n = A080856 n

/-- Found by the tactic `generating_function`. -/
theorem P14672729199287591126.correct : P14672729199287591126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080856, Nat.add_sub_cancel, A080856.P14672729199287591126.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080856

/-! ## A080856.P3251155691184586344

`8*n²-4*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080856

/-- `8*n²-4*n+1` -/
def P3251155691184586344.Spec : Prop :=
  ∀ n, P3251155691184586344.a n = A080856 n

theorem P3251155691184586344.correct : P3251155691184586344.Spec := by
  intro n
  simp only [A080856]

end A080856

/-! ## A080856.P2135452433628922500

`16*n+a(n-1)-12` with `a(0)=1`
-/

namespace A080856.P2135452433628922500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (16 * n : ℤ) + a (n - 1) - 12

end

end A080856.P2135452433628922500

namespace A080856

/-- `16*n+a(n-1)-12` -/
def P2135452433628922500.Spec : Prop :=
  ∀ n, P2135452433628922500.a n = A080856 n

/-- Found by the tactic `induction_first_order`. -/
theorem P2135452433628922500.correct : P2135452433628922500.Spec := by
  intro n
  induction n with
  | zero => simp [A080856, A080856.P2135452433628922500.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080856, Nat.add_sub_cancel, A080856.P2135452433628922500.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080856

/-! ## A080856.P13170288584779014934

`record[lcm(4, n)]*n+1`
-/

namespace A080856.P13170288584779014934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * n + 1

end

end A080856.P13170288584779014934

namespace A080856

/-- `record[lcm(4, n)]*n+1` -/
def P13170288584779014934.Spec : Prop :=
  ∀ n, (P13170288584779014934.a n : ℤ) = A080856 n

end A080856

/-! ## A080856.P5115878358621111670

`∑{#}[1, (2*n-#)²]`
-/

namespace A080856.P5115878358621111670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((2 * n : ℤ) - (k : ℤ)) ^ 2

end

end A080856.P5115878358621111670

namespace A080856

/-- `∑{#}[1, (2*n-#)²]` -/
def P5115878358621111670.Spec : Prop :=
  ∀ n, P5115878358621111670.a n = A080856 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5115878358621111670.correct : P5115878358621111670.Spec := by
  sequence_tactic Tactics.keepers_merged [A080856] [A080856.P5115878358621111670.f1, A080856.P5115878358621111670.a, A080856.P3251155691184586344.a] []

end A080856

/-! ## A080856.P4784428103162672092

`1+4*C(2*n, 2)`
-/

namespace A080856.P4784428103162672092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 4 * Nat.choose (2 * n) 2

end

end A080856.P4784428103162672092

namespace A080856

/-- `1+4*C(2*n, 2)` -/
def P4784428103162672092.Spec : Prop :=
  ∀ n, (P4784428103162672092.a n : ℤ) = A080856 n

/-- Found by the tactic `unfold_references`. -/
theorem P4784428103162672092.correct : P4784428103162672092.Spec := by
  intro n
  simp only [A080856, Nat.add_sub_cancel, A080856.P4784428103162672092.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080856

/-! ## A080856.P15565417347152896151

`or(1, 4*C(2*n, 2))`
-/

namespace A080856.P15565417347152896151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * Nat.choose (2 * n) 2)

end

end A080856.P15565417347152896151

namespace A080856

/-- `or(1, 4*C(2*n, 2))` -/
def P15565417347152896151.Spec : Prop :=
  ∀ n, (P15565417347152896151.a n : ℤ) = A080856 n

end A080856

/-! ## A080856.P9168876619667034289

`xor(1, 4*C(2*n, 2))`
-/

namespace A080856.P9168876619667034289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * Nat.choose (2 * n) 2)

end

end A080856.P9168876619667034289

namespace A080856

/-- `xor(1, 4*C(2*n, 2))` -/
def P9168876619667034289.Spec : Prop :=
  ∀ n, (P9168876619667034289.a n : ℤ) = A080856 n

end A080856

/-! ## A080856.P8185849689681130087

`∑[a(n-1)+16]` with `a(0)=1, a(1)=4`
-/

namespace A080856.P8185849689681130087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080856.P8185849689681130087

namespace A080856

/-- `∑[a(n-1)+16]` -/
def P8185849689681130087.Spec : Prop :=
  ∀ n, (P8185849689681130087.a n : ℤ) = A080856 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8185849689681130087.correct : P8185849689681130087.Spec := by
  sequence_tactic Tactics.keepers_merged [A080856] [A080856.P8185849689681130087.f1, A080856.P8185849689681130087.a, A080856.P3251155691184586344.a] []

end A080856

/-! ## A080856.P13029971722868540250

`13-∑[a(n-1)-16]` with `a(0)=12`
-/

namespace A080856.P13029971722868540250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [12] fun n f1 =>
  f1 (n - 1) - 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080856.P13029971722868540250

namespace A080856

/-- `13-∑[a(n-1)-16]` -/
def P13029971722868540250.Spec : Prop :=
  ∀ n, P13029971722868540250.a n = A080856 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13029971722868540250.correct : P13029971722868540250.Spec := by
  sequence_tactic Tactics.keepers_merged [A080856] [A080856.P13029971722868540250.f1, A080856.P13029971722868540250.a, A080856.P3251155691184586344.a] []

end A080856

/-! ## A080856.P2088345886627971185

`or(1, 2*((2*n)²-2*n))`
-/

namespace A080856.P2088345886627971185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * (((2 * n) ^ 2 : ℤ) - (2 * n : ℤ)))

end

end A080856.P2088345886627971185

namespace A080856

/-- `or(1, 2*((2*n)²-2*n))` -/
def P2088345886627971185.Spec : Prop :=
  ∀ n, P2088345886627971185.a n = A080856 n

end A080856

/-! ## A080856.P6831166932946808124

`xor(1, 2*((2*n)²-2*n))`
-/

namespace A080856.P6831166932946808124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * (((2 * n) ^ 2 : ℤ) - (2 * n : ℤ)))

end

end A080856.P6831166932946808124

namespace A080856

/-- `xor(1, 2*((2*n)²-2*n))` -/
def P6831166932946808124.Spec : Prop :=
  ∀ n, P6831166932946808124.a n = A080856 n

end A080856

/-! ## A080856.P10170704964597235984

`a(n-1)-4*(3-4*n)` with `a(0)=1`
-/

namespace A080856.P10170704964597235984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 4 * (3 - (4 * n : ℤ))

end

end A080856.P10170704964597235984

namespace A080856

/-- `a(n-1)-4*(3-4*n)` -/
def P10170704964597235984.Spec : Prop :=
  ∀ n, P10170704964597235984.a n = A080856 n

/-- Found by the tactic `induction_first_order`. -/
theorem P10170704964597235984.correct : P10170704964597235984.Spec := by
  intro n
  induction n with
  | zero => simp [A080856, A080856.P10170704964597235984.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080856, Nat.add_sub_cancel, A080856.P10170704964597235984.a, A080856.P3251155691184586344.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080856

/-! ## A080856.P12256670077295413096

`(A081593(n)+3)/4`
-/

namespace A080856.P12256670077295413096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081593 n + 3 : ℚ) / 4

end

end A080856.P12256670077295413096

namespace A080856

/-- `(A081593(n)+3)/4` -/
def P12256670077295413096.Spec : Prop :=
  ∀ n, P12256670077295413096.a n = (A080856 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12256670077295413096.correct : P12256670077295413096.Spec := by
  intro n
  simp only [A080856, Nat.add_sub_cancel, A080856.P12256670077295413096.a, A080856.P3251155691184586344.a, A081593, A081593.P2694235575521233725.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080856

/-! ## A080856.P1845453330783214529

`ceil(A131098(n+1)²/2)`
-/

namespace A080856.P1845453330783214529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131098 (n + 1) ^ 2 : ℚ) / 2⌉

end

end A080856.P1845453330783214529

namespace A080856

/-- `ceil(A131098(n+1)²/2)` -/
def P1845453330783214529.Spec : Prop :=
  ∀ n, P1845453330783214529.a n = A080856 n

end A080856

/-! ## A080856.P16731575623258979765

`∪[A051470(n+1), A060820(n+1)]`
-/

namespace A080856.P16731575623258979765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060820 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A080856.P16731575623258979765

namespace A080856

/-- `∪[A051470(n+1), A060820(n+1)]` -/
def P16731575623258979765.Spec : Prop :=
  ∀ n, (P16731575623258979765.a n : ℤ) = A080856 n

end A080856

/-! ## A080856.P1930034064594161766

`record[n*A066104(n)+1]`
-/

namespace A080856.P1930034064594161766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A066104 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080856.P1930034064594161766

namespace A080856

/-- `record[n*A066104(n)+1]` -/
def P1930034064594161766.Spec : Prop :=
  ∀ n, P1930034064594161766.a n = A080856 n

end A080856

/-! ## A080856.P9003282635290586363

`record[(n+1)*A064680(n)+1]`
-/

namespace A080856.P9003282635290586363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064680 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080856.P9003282635290586363

namespace A080856

/-- `record[(n+1)*A064680(n)+1]` -/
def P9003282635290586363.Spec : Prop :=
  ∀ n, P9003282635290586363.a n = A080856 n

end A080856

/-! ## A080856.P12078152419386596232

`record[n*A065171(n+1)+1]`
-/

namespace A080856.P12078152419386596232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A065171 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080856.P12078152419386596232

namespace A080856

/-- `record[n*A065171(n+1)+1]` -/
def P12078152419386596232.Spec : Prop :=
  ∀ n, P12078152419386596232.a n = A080856 n

end A080856

/-! ## A080856.P5483731439957014690

`record[n*A065260(n+1)+1]`
-/

namespace A080856.P5483731439957014690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A065260 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080856.P5483731439957014690

namespace A080856

/-- `record[n*A065260(n+1)+1]` -/
def P5483731439957014690.Spec : Prop :=
  ∀ n, P5483731439957014690.a n = A080856 n

end A080856

/-!
# A080857: a(n) = (25*n^2 - 15*n + 2)/2.

The programs for A080857, the canonical program `A080857.P17150637537546813711` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080857 has offset 0).

The definition of A080857 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(25*n²-15*n+2)/2` (program `A080857.P4587309287745874291`, by `A080857.P4587309287745874291.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080857.P4502971123842791583

`ogf((1+3x+21x^2)/(1-3x+3x^2-x^3))`
-/

namespace A080857.P4502971123842791583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 21] [1, -3, 3, -1] n

end

end A080857.P4502971123842791583

namespace A080857

/-- `ogf((1+3x+21x^2)/(1-3x+3x^2-x^3))` -/
def P4502971123842791583.Spec : Prop :=
  ∀ n, P4502971123842791583.a n = A080857 n

/-- Found by the tactic `generating_function`. -/
theorem P4502971123842791583.correct : P4502971123842791583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080857, Nat.add_sub_cancel, A080857.P4502971123842791583.a, A080857.P17150637537546813711.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080857

/-! ## A080857.P17150637537546813711

`25*n+a(n-1)-20` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080857

/-- `25*n+a(n-1)-20` -/
def P17150637537546813711.Spec : Prop :=
  ∀ n, P17150637537546813711.a n = A080857 n

theorem P17150637537546813711.correct : P17150637537546813711.Spec := by
  intro n
  simp only [A080857]

end A080857

/-! ## A080857.P4587309287745874291

`(25*n²-15*n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080857.P4587309287745874291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((25 * n ^ 2 : ℤ) - (15 * n : ℤ) + 2 : ℚ) / 2

end

end A080857.P4587309287745874291

namespace A080857

/-- `(25*n²-15*n+2)/2` -/
def P4587309287745874291.Spec : Prop :=
  ∀ n, P4587309287745874291.a n = (A080857 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P4587309287745874291.correct : P4587309287745874291.Spec := by
  intro n
  induction n with
  | zero => simp [A080857, A080857.P4587309287745874291.a, A080857.P17150637537546813711.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080857, Nat.add_sub_cancel, A080857.P4587309287745874291.a, A080857.P17150637537546813711.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080857

/-! ## A080857.P6342500334342433241

`∑[25+a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A080857.P6342500334342433241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  25 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080857.P6342500334342433241

namespace A080857

/-- `∑[25+a(n-1)]` -/
def P6342500334342433241.Spec : Prop :=
  ∀ n, (P6342500334342433241.a n : ℤ) = A080857 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6342500334342433241.correct : P6342500334342433241.Spec := by
  sequence_tactic Tactics.keepers_merged [A080857] [A080857.P6342500334342433241.f1, A080857.P6342500334342433241.a, A080857.P17150637537546813711.a] []

end A080857

/-! ## A080857.P12361700987127264805

`∑{#}[2, 5^#*C(n, #)]`
-/

namespace A080857.P12361700987127264805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 5 ^ k * Nat.choose n k

end

end A080857.P12361700987127264805

namespace A080857

/-- `∑{#}[2, 5^#*C(n, #)]` -/
def P12361700987127264805.Spec : Prop :=
  ∀ n, (P12361700987127264805.a n : ℤ) = A080857 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12361700987127264805.correct : P12361700987127264805.Spec := by
  sequence_tactic Tactics.keepers_merged [A080857] [A080857.P12361700987127264805.f1, A080857.P12361700987127264805.a, A080857.P17150637537546813711.a] []

end A080857

/-! ## A080857.P11707766614659099731

`record[C(n, 2)-(lcm(5, n)-1)]`
-/

namespace A080857.P11707766614659099731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - ((Nat.lcm 5 n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080857.P11707766614659099731

namespace A080857

/-- `record[C(n, 2)-(lcm(5, n)-1)]` -/
def P11707766614659099731.Spec : Prop :=
  ∀ n, P11707766614659099731.a n = A080857 n

end A080857

/-! ## A080857.P2547897551011442079

`5*(5*C(n, 2)+n)+1`
-/

namespace A080857.P2547897551011442079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (5 * Nat.choose n 2 + n) + 1

end

end A080857.P2547897551011442079

namespace A080857

/-- `5*(5*C(n, 2)+n)+1` -/
def P2547897551011442079.Spec : Prop :=
  ∀ n, (P2547897551011442079.a n : ℤ) = A080857 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2547897551011442079.correct : P2547897551011442079.Spec := by
  sequence_tactic Tactics.keepers_merged [A080857] [A080857.P2547897551011442079.a, A080857.P17150637537546813711.a] []

end A080857

/-! ## A080857.P1367925887617672378

`A153785(n)+1`
-/

namespace A080857.P1367925887617672378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153785 n + 1

end

end A080857.P1367925887617672378

namespace A080857

/-- `A153785(n)+1` -/
def P1367925887617672378.Spec : Prop :=
  ∀ n, P1367925887617672378.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1367925887617672378.correct : P1367925887617672378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P1367925887617672378.a, A080857.P17150637537546813711.a] [A153785, A153785.P13366704032253032705.a]

end A080857

/-! ## A080857.P18137241478061967693

`A185212(n)+∑[n]`
-/

namespace A080857.P18137241478061967693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185212 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080857.P18137241478061967693

namespace A080857

/-- `A185212(n)+∑[n]` -/
def P18137241478061967693.Spec : Prop :=
  ∀ n, P18137241478061967693.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18137241478061967693.correct : P18137241478061967693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P18137241478061967693.f1, A080857.P18137241478061967693.a, A080857.P17150637537546813711.a] [A185212, A185212.P9778455479555571894.a]

end A080857

/-! ## A080857.P12659878327344413460

`5*A000566(n)+1`
-/

namespace A080857.P12659878327344413460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000566 n + 1

end

end A080857.P12659878327344413460

namespace A080857

/-- `5*A000566(n)+1` -/
def P12659878327344413460.Spec : Prop :=
  ∀ n, P12659878327344413460.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12659878327344413460.correct : P12659878327344413460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P12659878327344413460.a, A080857.P17150637537546813711.a] [A000566, A000566.P16729495925051193587.a]

end A080857

/-! ## A080857.P1106673376092993002

`5*A192136(n)-4`
-/

namespace A080857.P1106673376092993002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A192136 n - 4

end

end A080857.P1106673376092993002

namespace A080857

/-- `5*A192136(n)-4` -/
def P1106673376092993002.Spec : Prop :=
  ∀ n, P1106673376092993002.a n = A080857 n

end A080857

/-! ## A080857.P9366843218709453407

`A383465(n)-2*n`
-/

namespace A080857.P9366843218709453407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383465 n - (2 * n : ℤ)

end

end A080857.P9366843218709453407

namespace A080857

/-- `A383465(n)-2*n` -/
def P9366843218709453407.Spec : Prop :=
  ∀ n, P9366843218709453407.a n = A080857 n

end A080857

/-! ## A080857.P9843122141836786251

`A081587(n)-5*n`
-/

namespace A080857.P9843122141836786251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081587 n - (5 * n : ℤ)

end

end A080857.P9843122141836786251

namespace A080857

/-- `A081587(n)-5*n` -/
def P9843122141836786251.Spec : Prop :=
  ∀ n, P9843122141836786251.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9843122141836786251.correct : P9843122141836786251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P9843122141836786251.a, A080857.P17150637537546813711.a] [A081587, A081587.P7703468419085696748.a]

end A080857

/-! ## A080857.P10938433457738393553

`A152767(n)+∑[n+1]`
-/

namespace A080857.P10938433457738393553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152767 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A080857.P10938433457738393553

namespace A080857

/-- `A152767(n)+∑[n+1]` -/
def P10938433457738393553.Spec : Prop :=
  ∀ n, P10938433457738393553.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10938433457738393553.correct : P10938433457738393553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P10938433457738393553.f1, A080857.P10938433457738393553.a, A080857.P17150637537546813711.a] [A152767, A152767.P6665928962877378068.a]

end A080857

/-! ## A080857.P15486785128491580097

`A051875(n)+A001844(n)`
-/

namespace A080857.P15486785128491580097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051875 n + A001844 n

end

end A080857.P15486785128491580097

namespace A080857

/-- `A051875(n)+A001844(n)` -/
def P15486785128491580097.Spec : Prop :=
  ∀ n, P15486785128491580097.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15486785128491580097.correct : P15486785128491580097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P15486785128491580097.a, A080857.P17150637537546813711.a] [A001844, A001844.P5037395199076350534.a, A051875, A051875.P4877701948217654249.a]

end A080857

/-! ## A080857.P13499180203760701928

`A062741(n)+A033567(n)`
-/

namespace A080857.P13499180203760701928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 n + A033567 n

end

end A080857.P13499180203760701928

namespace A080857

/-- `A062741(n)+A033567(n)` -/
def P13499180203760701928.Spec : Prop :=
  ∀ n, P13499180203760701928.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13499180203760701928.correct : P13499180203760701928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P13499180203760701928.a, A080857.P17150637537546813711.a] [A033567, A033567.P4876348831150855649.a, A062741, A062741.P8795457046949095258.a]

end A080857

/-! ## A080857.P14819009437938294936

`A053755(n)+A051871(n)`
-/

namespace A080857.P14819009437938294936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 n + A051871 n

end

end A080857.P14819009437938294936

namespace A080857

/-- `A053755(n)+A051871(n)` -/
def P14819009437938294936.Spec : Prop :=
  ∀ n, P14819009437938294936.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14819009437938294936.correct : P14819009437938294936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P14819009437938294936.a, A080857.P17150637537546813711.a] [A051871, A051871.P17734771156437103142.a, A053755, A053755.P11748163540145338459.a]

end A080857

/-! ## A080857.P5497521725847948100

`A056108(n)+A051873(n)`
-/

namespace A080857.P5497521725847948100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056108 n + A051873 n

end

end A080857.P5497521725847948100

namespace A080857

/-- `A056108(n)+A051873(n)` -/
def P5497521725847948100.Spec : Prop :=
  ∀ n, P5497521725847948100.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5497521725847948100.correct : P5497521725847948100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P5497521725847948100.a, A080857.P17150637537546813711.a] [A051873, A051873.P12199030438265474004.a, A056108, A056108.P17425937018567532737.a]

end A080857

/-! ## A080857.P7141895504597057128

`A080856(n)+A051682(n)`
-/

namespace A080857.P7141895504597057128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080856 n + A051682 n

end

end A080857.P7141895504597057128

namespace A080857

/-- `A080856(n)+A051682(n)` -/
def P7141895504597057128.Spec : Prop :=
  ∀ n, P7141895504597057128.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7141895504597057128.correct : P7141895504597057128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P7141895504597057128.a, A080857.P17150637537546813711.a] [A051682, A051682.P17765818912879362649.a, A080856, A080856.P3251155691184586344.a]

end A080857

/-! ## A080857.P7141937861858187344

`A125201(n)+A022266(n)`
-/

namespace A080857.P7141937861858187344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125201 n + A022266 n

end

end A080857.P7141937861858187344

namespace A080857

/-- `A125201(n)+A022266(n)` -/
def P7141937861858187344.Spec : Prop :=
  ∀ n, P7141937861858187344.a n = A080857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7141937861858187344.correct : P7141937861858187344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080857] [A080857.P7141937861858187344.a, A080857.P17150637537546813711.a] [A022266, A022266.P7379945511447748601.a, A125201, A125201.P9072291273738928373.a]

end A080857

/-!
# A080858: Triangle read by rows: T(n,k), n >=1, 0 <= k <= C(n,k), = number of n X n symmetric positive definite matrices with 2's on the main diagonal and 1's and 0's elsewhere and with k 1's above the diagonal.

The programs for A080858, there is no canonical definition to state claims against.
-/

/-! ## A080858.P16574769000194768150

`A084546(n+1)-A357704(A084546(n))`
-/

namespace A080858.P16574769000194768150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084546 (n + 1) - A357704 (A084546 n).toNat

end

end A080858.P16574769000194768150

/-!
# A080859: a(n) = 6*n^2 + 4*n + 1.

The programs for A080859, the canonical program `A080859.P14823795919072812333` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080859 has offset 0).

The definition of A080859 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*n²+4*n+1` (program `A080859.P14823795919072812333`, by `A080859.P14823795919072812333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080859.P14823795919072812333

`6*n²+4*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080859

/-- `6*n²+4*n+1` -/
def P14823795919072812333.Spec : Prop :=
  ∀ n, (P14823795919072812333.a n : ℤ) = A080859 n

theorem P14823795919072812333.correct : P14823795919072812333.Spec := by
  intro n
  simp only [A080859]

end A080859

/-! ## A080859.P11348575455664271145

`12*n+a(n-1)-2` with `a(0)=1`
-/

namespace A080859.P11348575455664271145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (12 * n : ℤ) + a (n - 1) - 2

end

end A080859.P11348575455664271145

namespace A080859

/-- `12*n+a(n-1)-2` -/
def P11348575455664271145.Spec : Prop :=
  ∀ n, P11348575455664271145.a n = A080859 n

/-- Found by the tactic `induction_first_order`. -/
theorem P11348575455664271145.correct : P11348575455664271145.Spec := by
  intro n
  induction n with
  | zero => simp [A080859, A080859.P11348575455664271145.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080859, Nat.add_sub_cancel, A080859.P11348575455664271145.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080859

/-! ## A080859.P6467463395753833596

`A186424(2*n)`
-/

namespace A080859.P6467463395753833596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186424 (2 * n)

end

end A080859.P6467463395753833596

namespace A080859

/-- `A186424(2*n)` -/
def P6467463395753833596.Spec : Prop :=
  ∀ n, P6467463395753833596.a n = A080859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6467463395753833596.correct : P6467463395753833596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080859] [A080859.P6467463395753833596.a, A080859.P14823795919072812333.a] [A186424, A186424.P2436616549515763155.a]

end A080859

/-! ## A080859.P16838664117255992750

`Δ[C(2*n, 2)*n]`
-/

namespace A080859.P16838664117255992750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080859.P16838664117255992750

namespace A080859

/-- `Δ[C(2*n, 2)*n]` -/
def P16838664117255992750.Spec : Prop :=
  ∀ n, P16838664117255992750.a n = A080859 n

/-- Found by the tactic `unfold_references`. -/
theorem P16838664117255992750.correct : P16838664117255992750.Spec := by
  intro n
  simp only [A080859, Nat.add_sub_cancel, A080859.P16838664117255992750.f1, A080859.P16838664117255992750.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080859

/-! ## A080859.P956728944147884590

`∑[12+a(n-1)]` with `a(0)=1, a(1)=10`
-/

namespace A080859.P956728944147884590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  12 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080859.P956728944147884590

namespace A080859

/-- `∑[12+a(n-1)]` -/
def P956728944147884590.Spec : Prop :=
  ∀ n, (P956728944147884590.a n : ℤ) = A080859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P956728944147884590.correct : P956728944147884590.Spec := by
  sequence_tactic Tactics.keepers_merged [A080859] [A080859.P956728944147884590.f1, A080859.P956728944147884590.a, A080859.P14823795919072812333.a] []

end A080859

/-! ## A080859.P2055952695613796626

`or(1, (4+6*n)*n)`
-/

namespace A080859.P2055952695613796626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((4 + 6 * n) * n)

end

end A080859.P2055952695613796626

namespace A080859

/-- `or(1, (4+6*n)*n)` -/
def P2055952695613796626.Spec : Prop :=
  ∀ n, (P2055952695613796626.a n : ℤ) = A080859 n

end A080859

/-! ## A080859.P14924623809663876788

`xor(1, n*(6*n+4))`
-/

namespace A080859.P14924623809663876788
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n * (6 * n + 4))

end

end A080859.P14924623809663876788

namespace A080859

/-- `xor(1, n*(6*n+4))` -/
def P14924623809663876788.Spec : Prop :=
  ∀ n, (P14924623809663876788.a n : ℤ) = A080859 n

end A080859

/-! ## A080859.P8005977662697676364

`∑[ogf((1+8x+3x^2)/(1-2x+x^2))]`
-/

namespace A080859.P8005977662697676364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080859.P8005977662697676364

namespace A080859

/-- `∑[ogf((1+8x+3x^2)/(1-2x+x^2))]` -/
def P8005977662697676364.Spec : Prop :=
  ∀ n, P8005977662697676364.a n = A080859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8005977662697676364.correct : P8005977662697676364.Spec := by
  sequence_tactic Tactics.keepers_merged [A080859] [A080859.P8005977662697676364.f1, A080859.P8005977662697676364.a, A080859.P14823795919072812333.a] []

end A080859

/-! ## A080859.P13427904131373748979

`ogf((1+8x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A080859.P13427904131373748979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 3] [1, -3, 3, -1] n

end

end A080859.P13427904131373748979

namespace A080859

/-- `ogf((1+8x+3x^2)/(1-3x+3x^2-x^3))` -/
def P13427904131373748979.Spec : Prop :=
  ∀ n, P13427904131373748979.a n = A080859 n

/-- Found by the tactic `generating_function`. -/
theorem P13427904131373748979.correct : P13427904131373748979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080859, Nat.add_sub_cancel, A080859.P13427904131373748979.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080859

/-! ## A080859.P2797825291697892619

`3-∑[a(n-1)-12]` with `a(0)=2`
-/

namespace A080859.P2797825291697892619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080859.P2797825291697892619

namespace A080859

/-- `3-∑[a(n-1)-12]` -/
def P2797825291697892619.Spec : Prop :=
  ∀ n, P2797825291697892619.a n = A080859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2797825291697892619.correct : P2797825291697892619.Spec := by
  sequence_tactic Tactics.keepers_merged [A080859] [A080859.P2797825291697892619.f1, A080859.P2797825291697892619.a, A080859.P14823795919072812333.a] []

end A080859

/-! ## A080859.P5429581037343439558

`floor(12*n-(2-a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A080859.P5429581037343439558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (12 * n : ℤ) - (2 - a (n - 1))

end

end A080859.P5429581037343439558

namespace A080859

/-- `floor(12*n-(2-a(n-1)))` -/
def P5429581037343439558.Spec : Prop :=
  ∀ n, P5429581037343439558.a n = A080859 n

/-- Found by the tactic `induction_first_order`. -/
theorem P5429581037343439558.correct : P5429581037343439558.Spec := by
  intro n
  induction n with
  | zero => simp [A080859, A080859.P5429581037343439558.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080859, Nat.add_sub_cancel, A080859.P5429581037343439558.a, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080859

/-! ## A080859.P12198051567856911643

`round((2*n+n+2)/acot(2*n))`
-/

namespace A080859.P12198051567856911643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + (n + 2) : ℝ) / SequenceMachineLib.acot (2 * n : ℝ))

end

end A080859.P12198051567856911643

namespace A080859

/-- `round((2*n+n+2)/acot(2*n))` -/
def P12198051567856911643.Spec : Prop :=
  ∀ n, P12198051567856911643.a n = A080859 n

end A080859

/-! ## A080859.P9078631751196784820

`abs(n-lcm(2*n+n+1, 2*n+1))`
-/

namespace A080859.P9078631751196784820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - (Nat.lcm (2 * n + (n + 1)) (2 * n + 1) : ℤ)|

end

end A080859.P9078631751196784820

namespace A080859

/-- `abs(n-lcm(2*n+n+1, 2*n+1))` -/
def P9078631751196784820.Spec : Prop :=
  ∀ n, P9078631751196784820.a n = A080859 n

end A080859

/-! ## A080859.P2798647572062309170

`Δ[n*A000384(n)]`
-/

namespace A080859.P2798647572062309170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080859.P2798647572062309170

namespace A080859

/-- `Δ[n*A000384(n)]` -/
def P2798647572062309170.Spec : Prop :=
  ∀ n, P2798647572062309170.a n = A080859 n

/-- Found by the tactic `unfold_references`. -/
theorem P2798647572062309170.correct : P2798647572062309170.Spec := by
  intro n
  simp only [A080859, Nat.add_sub_cancel, A080859.P2798647572062309170.f1, A080859.P2798647572062309170.a, A080859.P14823795919072812333.a, A000384, A000384.P5392390561999168282.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080859

/-! ## A080859.P13780559451939685080

`(A014641(n)+1)/2`
-/

namespace A080859.P13780559451939685080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014641 n + 1 : ℚ) / 2

end

end A080859.P13780559451939685080

namespace A080859

/-- `(A014641(n)+1)/2` -/
def P13780559451939685080.Spec : Prop :=
  ∀ n, P13780559451939685080.a n = (A080859 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13780559451939685080.correct : P13780559451939685080.Spec := by
  intro n
  simp only [A080859, Nat.add_sub_cancel, A080859.P13780559451939685080.a, A080859.P14823795919072812333.a, A014641, A014641.P17401664217162026339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080859

/-! ## A080859.P2572300036800595010

`(A081275(n)+2)/3`
-/

namespace A080859.P2572300036800595010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081275 n + 2 : ℚ) / 3

end

end A080859.P2572300036800595010

namespace A080859

/-- `(A081275(n)+2)/3` -/
def P2572300036800595010.Spec : Prop :=
  ∀ n, P2572300036800595010.a n = (A080859 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2572300036800595010.correct : P2572300036800595010.Spec := by
  intro n
  simp only [A080859, Nat.add_sub_cancel, A080859.P2572300036800595010.a, A080859.P14823795919072812333.a, A081275, A081275.P11714172675934927490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080859

/-! ## A080859.P1944122403206615251

`ceil(sqrt(A027628(n))+n)`
-/

namespace A080859.P1944122403206615251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A027628 n : ℝ) + (n : ℝ)⌉

end

end A080859.P1944122403206615251

namespace A080859

/-- `ceil(sqrt(A027628(n))+n)` -/
def P1944122403206615251.Spec : Prop :=
  ∀ n, P1944122403206615251.a n = A080859 n

end A080859

/-! ## A080859.P4388220867245357263

`Δ[A033431(n)-n²]`
-/

namespace A080859.P4388220867245357263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080859.P4388220867245357263

namespace A080859

/-- `Δ[A033431(n)-n²]` -/
def P4388220867245357263.Spec : Prop :=
  ∀ n, P4388220867245357263.a n = A080859 n

/-- Found by the tactic `unfold_references`. -/
theorem P4388220867245357263.correct : P4388220867245357263.Spec := by
  intro n
  simp only [A080859, Nat.add_sub_cancel, A080859.P4388220867245357263.f1, A080859.P4388220867245357263.a, A080859.P14823795919072812333.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080859

/-! ## A080859.P18216174819044573872

`Δ[n²*A004273(n)]`
-/

namespace A080859.P18216174819044573872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080859.P18216174819044573872

namespace A080859

/-- `Δ[n²*A004273(n)]` -/
def P18216174819044573872.Spec : Prop :=
  ∀ n, P18216174819044573872.a n = A080859 n

end A080859

/-! ## A080859.P2673545728124340285

`(sqrt(A014793(n))+1)/2`
-/

namespace A080859.P2673545728124340285
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sqrt (A014793 n : ℝ) + 1) / 2

end

end A080859.P2673545728124340285

namespace A080859

/-- `(sqrt(A014793(n))+1)/2` -/
def P2673545728124340285.Spec : Prop :=
  ∀ n, P2673545728124340285.a n = (A080859 n : ℝ)

end A080859

/-!
# A080860: a(n) = 10*n^2 + 5*n + 1.

The programs for A080860, the canonical program `A080860.P16619193845645420021` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080860 has offset 0).

The definition of A080860 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*n²+5*n+1` (program `A080860.P16619193845645420021`, by `A080860.P16619193845645420021.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080860.P16619193845645420021

`10*n²+5*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080860

/-- `10*n²+5*n+1` -/
def P16619193845645420021.Spec : Prop :=
  ∀ n, (P16619193845645420021.a n : ℤ) = A080860 n

theorem P16619193845645420021.correct : P16619193845645420021.Spec := by
  intro n
  simp only [A080860]

end A080860

/-! ## A080860.P4455106211743637977

`20*n+a(n-1)-5` with `a(0)=1`
-/

namespace A080860.P4455106211743637977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (20 * n : ℤ) + a (n - 1) - 5

end

end A080860.P4455106211743637977

namespace A080860

/-- `20*n+a(n-1)-5` -/
def P4455106211743637977.Spec : Prop :=
  ∀ n, P4455106211743637977.a n = A080860 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4455106211743637977.correct : P4455106211743637977.Spec := by
  intro n
  induction n with
  | zero => simp [A080860, A080860.P4455106211743637977.a, A080860.P16619193845645420021.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080860, Nat.add_sub_cancel, A080860.P4455106211743637977.a, A080860.P16619193845645420021.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080860

/-! ## A080860.P6445617842368918065

`∑[20+a(n-1)]` with `a(0)=1, a(1)=15`
-/

namespace A080860.P6445617842368918065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 15] fun n f1 =>
  20 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080860.P6445617842368918065

namespace A080860

/-- `∑[20+a(n-1)]` -/
def P6445617842368918065.Spec : Prop :=
  ∀ n, (P6445617842368918065.a n : ℤ) = A080860 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6445617842368918065.correct : P6445617842368918065.Spec := by
  sequence_tactic Tactics.keepers_merged [A080860] [A080860.P6445617842368918065.f1, A080860.P6445617842368918065.a, A080860.P16619193845645420021.a] []

end A080860

/-! ## A080860.P10466237433156663419

`1+5*C(Δ[n²], 2)`
-/

namespace A080860.P10466237433156663419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 5 * Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2

end

end A080860.P10466237433156663419

namespace A080860

/-- `1+5*C(Δ[n²], 2)` -/
def P10466237433156663419.Spec : Prop :=
  ∀ n, (P10466237433156663419.a n : ℤ) = A080860 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10466237433156663419.correct : P10466237433156663419.Spec := by
  sequence_tactic Tactics.keepers_merged [A080860] [A080860.P10466237433156663419.f1, A080860.P10466237433156663419.a, A080860.P16619193845645420021.a] []

end A080860

/-! ## A080860.P116342936581682469

`5*lcm(n, Δ[n²])+1`
-/

namespace A080860.P116342936581682469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 1

end

end A080860.P116342936581682469

namespace A080860

/-- `5*lcm(n, Δ[n²])+1` -/
def P116342936581682469.Spec : Prop :=
  ∀ n, (P116342936581682469.a n : ℤ) = A080860 n

end A080860

/-! ## A080860.P15776172770049619340

`∑[ogf((1+13x+6x^2)/(1-2x+x^2))]`
-/

namespace A080860.P15776172770049619340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 13, 6] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080860.P15776172770049619340

namespace A080860

/-- `∑[ogf((1+13x+6x^2)/(1-2x+x^2))]` -/
def P15776172770049619340.Spec : Prop :=
  ∀ n, P15776172770049619340.a n = A080860 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15776172770049619340.correct : P15776172770049619340.Spec := by
  sequence_tactic Tactics.keepers_merged [A080860] [A080860.P15776172770049619340.f1, A080860.P15776172770049619340.a, A080860.P16619193845645420021.a] []

end A080860

/-! ## A080860.P17711024934294996016

`6-∑[a(n-1)-20]` with `a(0)=5`
-/

namespace A080860.P17711024934294996016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080860.P17711024934294996016

namespace A080860

/-- `6-∑[a(n-1)-20]` -/
def P17711024934294996016.Spec : Prop :=
  ∀ n, P17711024934294996016.a n = A080860 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17711024934294996016.correct : P17711024934294996016.Spec := by
  sequence_tactic Tactics.keepers_merged [A080860] [A080860.P17711024934294996016.f1, A080860.P17711024934294996016.a, A080860.P16619193845645420021.a] []

end A080860

/-! ## A080860.P14996884717588490409

`a(n-1)-5*(1-4*n)` with `a(0)=1`
-/

namespace A080860.P14996884717588490409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 5 * (1 - (4 * n : ℤ))

end

end A080860.P14996884717588490409

namespace A080860

/-- `a(n-1)-5*(1-4*n)` -/
def P14996884717588490409.Spec : Prop :=
  ∀ n, P14996884717588490409.a n = A080860 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14996884717588490409.correct : P14996884717588490409.Spec := by
  intro n
  induction n with
  | zero => simp [A080860, A080860.P14996884717588490409.a, A080860.P16619193845645420021.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A080860, Nat.add_sub_cancel, A080860.P14996884717588490409.a, A080860.P16619193845645420021.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A080860

/-! ## A080860.P2280455108012328358

`abs(4-5*A084849(n))`
-/

namespace A080860.P2280455108012328358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - 5 * A084849 n|

end

end A080860.P2280455108012328358

namespace A080860

/-- `abs(4-5*A084849(n))` -/
def P2280455108012328358.Spec : Prop :=
  ∀ n, P2280455108012328358.a n = A080860 n

end A080860

/-! ## A080860.P2208942428149417223

`ceil(A033574(n)/2-n)`
-/

namespace A080860.P2208942428149417223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A033574 n : ℚ) / 2 - (n : ℚ)⌉

end

end A080860.P2208942428149417223

namespace A080860

/-- `ceil(A033574(n)/2-n)` -/
def P2208942428149417223.Spec : Prop :=
  ∀ n, P2208942428149417223.a n = A080860 n

end A080860

/-! ## A080860.P922498683907596443

`∑[A158558(n)]/(n+1)`
-/

namespace A080860.P922498683907596443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158558 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A080860.P922498683907596443

namespace A080860

/-- `∑[A158558(n)]/(n+1)` -/
def P922498683907596443.Spec : Prop :=
  ∀ n, P922498683907596443.a n = (A080860 n : ℚ)

end A080860

/-! ## A080860.P13297643113406949742

`(A005904(n)-n)/(n+1)`
-/

namespace A080860.P13297643113406949742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005904 n - (n : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A080860.P13297643113406949742

namespace A080860

/-- `(A005904(n)-n)/(n+1)` -/
def P13297643113406949742.Spec : Prop :=
  ∀ n, P13297643113406949742.a n = (A080860 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13297643113406949742.correct : P13297643113406949742.Spec := by
  intro n
  simp only [A080860, Nat.add_sub_cancel, A080860.P13297643113406949742.a, A080860.P16619193845645420021.a, A005904, A005904.P6150330656000877991.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080860

/-! ## A080860.P6900935106651912005

`(C(A008592(n)+3, 2)+2)/5`
-/

namespace A080860.P6900935106651912005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A008592 n + 3).toNat 2 + 2 : ℚ) / 5

end

end A080860.P6900935106651912005

namespace A080860

/-- `(C(A008592(n)+3, 2)+2)/5` -/
def P6900935106651912005.Spec : Prop :=
  ∀ n, P6900935106651912005.a n = (A080860 n : ℚ)

end A080860

/-! ## A080860.P3167401412067763856

`A005891(2*n)`
-/

namespace A080860.P3167401412067763856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 (2 * n)

end

end A080860.P3167401412067763856

namespace A080860

/-- `A005891(2*n)` -/
def P3167401412067763856.Spec : Prop :=
  ∀ n, P3167401412067763856.a n = A080860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3167401412067763856.correct : P3167401412067763856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080860] [A080860.P3167401412067763856.a, A080860.P16619193845645420021.a] [A005891, A005891.P7384459603047225477.a]

end A080860

/-! ## A080860.P3074158034433371624

`A164015(2*n)/5`
-/

namespace A080860.P3074158034433371624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164015 (2 * n) : ℚ) / 5

end

end A080860.P3074158034433371624

namespace A080860

/-- `A164015(2*n)/5` -/
def P3074158034433371624.Spec : Prop :=
  ∀ n, P3074158034433371624.a n = (A080860 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3074158034433371624.correct : P3074158034433371624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080860] [A080860.P3074158034433371624.a, A080860.P16619193845645420021.a] [A164015, A164015.P3019782422880646431.a]

end A080860

/-! ## A080860.P5447996546990909195

`A386485(Δ[n²])/2`
-/

namespace A080860.P5447996546990909195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A386485 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A080860.P5447996546990909195

namespace A080860

/-- `A386485(Δ[n²])/2` -/
def P5447996546990909195.Spec : Prop :=
  ∀ n, P5447996546990909195.a n = (A080860 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5447996546990909195.correct : P5447996546990909195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080860] [A080860.P5447996546990909195.f1, A080860.P5447996546990909195.a, A080860.P16619193845645420021.a] [A386485, A386485.P16576466191177690074.a]

end A080860

/-! ## A080860.P14571501048565541510

`ceil(A062786(2*n+1)/2)`
-/

namespace A080860.P14571501048565541510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A062786 (2 * n + 1) : ℚ) / 2⌉

end

end A080860.P14571501048565541510

namespace A080860

/-- `ceil(A062786(2*n+1)/2)` -/
def P14571501048565541510.Spec : Prop :=
  ∀ n, P14571501048565541510.a n = A080860 n

end A080860

/-! ## A080860.P3061994494467721423

`A006564(2*n+1)/(2*n+1)`
-/

namespace A080860.P3061994494467721423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006564 (2 * n + 1) : ℚ) / (2 * n + 1 : ℚ)

end

end A080860.P3061994494467721423

namespace A080860

/-- `A006564(2*n+1)/(2*n+1)` -/
def P3061994494467721423.Spec : Prop :=
  ∀ n, P3061994494467721423.a n = (A080860 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3061994494467721423.correct : P3061994494467721423.Spec := by
  intro n
  simp only [A080860, Nat.add_sub_cancel, A080860.P3061994494467721423.a, A080860.P16619193845645420021.a, A006564, A006564.P15430177408506957222.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080860

/-! ## A080860.P8289067711647493100

`∑[A008706(A004273(2*n))]`
-/

namespace A080860.P8289067711647493100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A004273 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080860.P8289067711647493100

namespace A080860

/-- `∑[A008706(A004273(2*n))]` -/
def P8289067711647493100.Spec : Prop :=
  ∀ n, P8289067711647493100.a n = A080860 n

end A080860

/-! ## A080860.P2830462685058216569

`∑[A135042(4*n)]`
-/

namespace A080860.P2830462685058216569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135042 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080860.P2830462685058216569

namespace A080860

/-- `∑[A135042(4*n)]` -/
def P2830462685058216569.Spec : Prop :=
  ∀ n, P2830462685058216569.a n = A080860 n

end A080860

/-!
# A080861: a(n) = 15*n^2 + 6*n + 1.

The programs for A080861, the canonical program `A080861.P7317652164599099843` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080861 has offset 0).

The definition of A080861 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*n²+6*n+1` (program `A080861.P7317652164599099843`, by `A080861.P7317652164599099843.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080861.P7317652164599099843

`15*n²+6*n+1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080861

/-- `15*n²+6*n+1` -/
def P7317652164599099843.Spec : Prop :=
  ∀ n, (P7317652164599099843.a n : ℤ) = A080861 n

theorem P7317652164599099843.correct : P7317652164599099843.Spec := by
  intro n
  simp only [A080861]

end A080861

/-! ## A080861.P15849334962862164875

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=22, a(2)=73`
-/

namespace A080861.P15849334962862164875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22, 73] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A080861.P15849334962862164875

namespace A080861

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15849334962862164875.Spec : Prop :=
  ∀ n, P15849334962862164875.a n = A080861 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15849334962862164875.correct : P15849334962862164875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A080861, Nat.add_sub_cancel, A080861.P15849334962862164875.a, A080861.P7317652164599099843.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A080861, Nat.add_sub_cancel, A080861.P15849334962862164875.a, A080861.P7317652164599099843.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A080861

/-! ## A080861.P16667964557657114279

`∑[30+a(n-1)]` with `a(0)=1, a(1)=21`
-/

namespace A080861.P16667964557657114279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 21] fun n f1 =>
  30 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080861.P16667964557657114279

namespace A080861

/-- `∑[30+a(n-1)]` -/
def P16667964557657114279.Spec : Prop :=
  ∀ n, (P16667964557657114279.a n : ℤ) = A080861 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16667964557657114279.correct : P16667964557657114279.Spec := by
  sequence_tactic Tactics.keepers_merged [A080861] [A080861.P16667964557657114279.f1, A080861.P16667964557657114279.a, A080861.P7317652164599099843.a] []

end A080861

/-! ## A080861.P4678863878277284811

`Δ[(10*n+1)*C(n, 2)+n]`
-/

namespace A080861.P4678863878277284811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (10 * n + 1) * Nat.choose n 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A080861.P4678863878277284811

namespace A080861

/-- `Δ[(10*n+1)*C(n, 2)+n]` -/
def P4678863878277284811.Spec : Prop :=
  ∀ n, P4678863878277284811.a n = A080861 n

/-- Found by the tactic `unfold_references`. -/
theorem P4678863878277284811.correct : P4678863878277284811.Spec := by
  intro n
  simp only [A080861, Nat.add_sub_cancel, A080861.P4678863878277284811.f1, A080861.P4678863878277284811.a, A080861.P7317652164599099843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A080861

/-! ## A080861.P9268422529999654716

`∑[record[(3*(5*n+2))^and(1, n)]]`
-/

namespace A080861.P9268422529999654716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * (5 * n + 2)) ^ Nat.land 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080861.P9268422529999654716

namespace A080861

/-- `∑[record[(3*(5*n+2))^and(1, n)]]` -/
def P9268422529999654716.Spec : Prop :=
  ∀ n, (P9268422529999654716.a n : ℤ) = A080861 n

end A080861

/-! ## A080861.P17239263471645320615

`abs(2*n-A144459(n))`
-/

namespace A080861.P17239263471645320615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A144459 n|

end

end A080861.P17239263471645320615

namespace A080861

/-- `abs(2*n-A144459(n))` -/
def P17239263471645320615.Spec : Prop :=
  ∀ n, P17239263471645320615.a n = A080861 n

end A080861

/-! ## A080861.P9351516424668021449

`abs(3*n-A134153(n))`
-/

namespace A080861.P9351516424668021449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) - A134153 n|

end

end A080861.P9351516424668021449

namespace A080861

/-- `abs(3*n-A134153(n))` -/
def P9351516424668021449.Spec : Prop :=
  ∀ n, P9351516424668021449.a n = A080861 n

end A080861

/-! ## A080861.P5533043672460252611

`abs((n-2*A016777(n))*3*n-1)`
-/

namespace A080861.P5533043672460252611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) - 2 * A016777 n) * (3 * n : ℤ) - 1|

end

end A080861.P5533043672460252611

namespace A080861

/-- `abs((n-2*A016777(n))*3*n-1)` -/
def P5533043672460252611.Spec : Prop :=
  ∀ n, P5533043672460252611.a n = A080861 n

end A080861

/-! ## A080861.P4611958016564087037

`Δ[A135503(n)+A006566(n)]`
-/

namespace A080861.P4611958016564087037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135503 n + A006566 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080861.P4611958016564087037

namespace A080861

/-- `Δ[A135503(n)+A006566(n)]` -/
def P4611958016564087037.Spec : Prop :=
  ∀ n, P4611958016564087037.a n = A080861 n

end A080861

/-! ## A080861.P2811438930854985539

`∑[A008592(comp[A032766(n+1)])+1]`
-/

namespace A080861.P2811438930854985539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080861.P2811438930854985539

namespace A080861

/-- `∑[A008592(comp[A032766(n+1)])+1]` -/
def P2811438930854985539.Spec : Prop :=
  ∀ n, P2811438930854985539.a n = A080861 n

end A080861

/-! ## A080861.P16209797198494866571

`∑[A087446(A131055(or(1, 5*n)-n))]`
-/

namespace A080861.P16209797198494866571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087446 (A131055 (Nat.lor 1 (5 * n) - n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080861.P16209797198494866571

namespace A080861

/-- `∑[A087446(A131055(or(1, 5*n)-n))]` -/
def P16209797198494866571.Spec : Prop :=
  ∀ n, P16209797198494866571.a n = A080861 n

end A080861

/-! ## A080861.P5553366906220094392

`A158138(A008458(n))`
-/

namespace A080861.P5553366906220094392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158138 (A008458 n).toNat

end

end A080861.P5553366906220094392

namespace A080861

/-- `A158138(A008458(n))` -/
def P5553366906220094392.Spec : Prop :=
  ∀ n, P5553366906220094392.a n = A080861 n

end A080861

/-! ## A080861.P5419501874929792114

`A025776(30*n)`
-/

namespace A080861.P5419501874929792114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025776 (30 * n)

end

end A080861.P5419501874929792114

namespace A080861

/-- `A025776(30*n)` -/
def P5419501874929792114.Spec : Prop :=
  ∀ n, P5419501874929792114.a n = A080861 n

end A080861

/-! ## A080861.P3619040041400116345

`A025812(4*3*5*n)`
-/

namespace A080861.P3619040041400116345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025812 (4 * (3 * (5 * n)))

end

end A080861.P3619040041400116345

namespace A080861

/-- `A025812(4*3*5*n)` -/
def P3619040041400116345.Spec : Prop :=
  ∀ n, P3619040041400116345.a n = A080861 n

end A080861

/-!
# A080862: Numbers which can be expressed as the sum of two distinct primes in exactly six ways.

The programs for A080862, there is no canonical definition to state claims against.
-/

/-! ## A080862.P13398150695799599818

`eq[6, A347550(n)]`
-/

namespace A080862.P13398150695799599818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347550 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080862.P13398150695799599818

/-! ## A080862.P2234658766405937880

`eq[6, A117929(n+1)]+1`
-/

namespace A080862.P2234658766405937880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117929 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080862.P2234658766405937880

/-! ## A080862.P4969975438037635751

`2*(eq[6, A061357(n+1)]+1)`
-/

namespace A080862.P4969975438037635751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061357 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A080862.P4969975438037635751

/-! ## A080862.P4796957428204510875

`eq[2, A307968(A002126(n))]`
-/

namespace A080862.P4796957428204510875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307968 (A002126 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080862.P4796957428204510875

/-! ## A080862.P11024579080559698189

`eq[6, A117929(A028310(n))]`
-/

namespace A080862.P11024579080559698189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117929 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A080862.P11024579080559698189

/-!
# A080863: Numbers k such that lpf(k)-2 = lpf(k+2), where lpf=A020639 (least prime factor).

The programs for A080863, there is no canonical definition to state claims against.
-/

/-! ## A080863.P2993354358457521935

`A080864(n+1)-2`
-/

namespace A080863.P2993354358457521935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080864 (n + 1) - 2

end

end A080863.P2993354358457521935

/-! ## A080863.P10619169735018728386

`A023444(A080864(n+1))`
-/

namespace A080863.P10619169735018728386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A080864 (n + 1)).toNat

end

end A080863.P10619169735018728386

/-! ## A080863.P17799870806010037291

`A023446(A080864(n+1)+2)`
-/

namespace A080863.P17799870806010037291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A080864 (n + 1) + 2).toNat

end

end A080863.P17799870806010037291

/-! ## A080863.P11408887606802920922

`A023443(xor(1, A080864(n+1)))`
-/

namespace A080863.P11408887606802920922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (Int.xor 1 (A080864 (n + 1))).toNat

end

end A080863.P11408887606802920922

/-! ## A080863.P13968747412466268404

`A063278(1+A080864(1+n))+1`
-/

namespace A080863.P13968747412466268404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063278 (1 + A080864 (1 + n)).toNat + 1

end

end A080863.P13968747412466268404

/-!
# A080864: Numbers k such that lpf(k)+2 = lpf(k-2), where lpf=A020639 (least prime factor).

The programs for A080864, there is no canonical definition to state claims against.
-/

/-! ## A080864.P820039032158526926

`A080863(n+1)+2`
-/

namespace A080864.P820039032158526926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080863 (n + 1) + 2

end

end A080864.P820039032158526926

/-! ## A080864.P11547187701445788242

`A009056(A080863(1+n))`
-/

namespace A080864.P11547187701445788242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A080863 (1 + n)).toNat

end

end A080864.P11547187701445788242

/-! ## A080864.P5939161675566748867

`eq[A020639(n+2)+2, A020639(A233583(n+1))]+2`
-/

namespace A080864.P5939161675566748867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A080864.P5939161675566748867

/-!
# A080869: a(n+1) = floor( (a(n) + 1)^(1 + 1/n) ), with a(1) = 1.

The programs for A080869, the canonical program `A080869.P3618680052607912243` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080869 has offset 1).

The definition of A080869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080869.P3618680052607912243

`floor((a(n-1)+1)^((n+1)/n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080869

/-- `floor((a(n-1)+1)^((n+1)/n))` -/
def P3618680052607912243.Spec : Prop :=
  ∀ n, P3618680052607912243.a n = A080869 (n + 1)

theorem P3618680052607912243.correct : P3618680052607912243.Spec := by
  intro n
  simp only [A080869, Nat.add_sub_cancel]

end A080869

/-! ## A080869.P4341164096584057690

`∑[A065475(A084798(n))]`
-/

namespace A080869.P4341164096584057690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A084798 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080869.P4341164096584057690

namespace A080869

/-- `∑[A065475(A084798(n))]` -/
def P4341164096584057690.Spec : Prop :=
  ∀ n, P4341164096584057690.a n = A080869 (n + 1)

end A080869

/-! ## A080869.P12253186554076393159

`A018914(n)-A011655(A146641(n+1))`
-/

namespace A080869.P12253186554076393159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018914 n - A011655 (A146641 (n + 1)).toNat

end

end A080869.P12253186554076393159

namespace A080869

/-- `A018914(n)-A011655(A146641(n+1))` -/
def P12253186554076393159.Spec : Prop :=
  ∀ n, P12253186554076393159.a n = A080869 (n + 1)

end A080869

/-!
# A080870: a(n+1) is smallest number with a(n+1)^n > (a(n)+1)^(n+1), with a(1)=1.

The programs for A080870, the canonical program `A080870.P16649772531557653049` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080870 has offset 1).

The definition of A080870 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080870.P16649772531557653049

`floor((a(n-1)+1)^((n+1)/n))+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080870

/-- `floor((a(n-1)+1)^((n+1)/n))+1` -/
def P16649772531557653049.Spec : Prop :=
  ∀ n, P16649772531557653049.a n = A080870 (n + 1)

theorem P16649772531557653049.correct : P16649772531557653049.Spec := by
  intro n
  simp only [A080870, Nat.add_sub_cancel]

end A080870

/-! ## A080870.P193356900840987988

`A065475(floor((a(n-1)+1)^((n+1)/n)))` with `a(0)=1`
-/

namespace A080870.P193356900840987988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A065475 ⌊(a (n - 1) + 1 : ℝ) ^ ((n + 1 : ℚ) / (n : ℚ) : ℝ)⌋.toNat

end

end A080870.P193356900840987988

namespace A080870

/-- `A065475(floor((a(n-1)+1)^((n+1)/n)))` -/
def P193356900840987988.Spec : Prop :=
  ∀ n, P193356900840987988.a n = A080870 (n + 1)

end A080870

/-! ## A080870.P13432090921144715334

`A094768(2*n+3)-A276625(A178963(n))`
-/

namespace A080870.P13432090921144715334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094768 (2 * n + 3) - A276625 (A178963 n).toNat

end

end A080870.P13432090921144715334

namespace A080870

/-- `A094768(2*n+3)-A276625(A178963(n))` -/
def P13432090921144715334.Spec : Prop :=
  ∀ n, P13432090921144715334.a n = A080870 (n + 1)

end A080870

/-!
# A080871: a(n)*a(n+3) - a(n+1)*a(n+2) = 3, given a(0)=a(1)=1, a(2)=4.

The programs for A080871, the canonical program `A080871.P4980298124148541550` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080871 has offset 0).

The definition of A080871 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080871.P2814340490993185571

`ogf((1+x-4x^2-x^3)/(1-8x^2+x^4))`
-/

namespace A080871.P2814340490993185571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -4, -1] [1, 0, -8, 0, 1] n

end

end A080871.P2814340490993185571

namespace A080871

/-- `ogf((1+x-4x^2-x^3)/(1-8x^2+x^4))` -/
def P2814340490993185571.Spec : Prop :=
  ∀ n, P2814340490993185571.a n = A080871 n

end A080871

/-! ## A080871.P4980298124148541550

`(3+a(n-1)*a(n-2))/a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080871

/-- `(3+a(n-1)*a(n-2))/a(n-3)` -/
def P4980298124148541550.Spec : Prop :=
  ∀ n, P4980298124148541550.a n = (A080871 n : ℚ)

end A080871

/-! ## A080871.P5351954291107781830

`8*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=7`
-/

namespace A080871.P5351954291107781830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 7] fun n a =>
  8 * a (n - 2) - a (n - 4)

end

end A080871.P5351954291107781830

namespace A080871

/-- `8*a(n-2)-a(n-4)` -/
def P5351954291107781830.Spec : Prop :=
  ∀ n, P5351954291107781830.a n = A080871 n

end A080871

/-! ## A080871.P6742024529543838368

`A237262(n+1)-A041023(n)%A199336(n+1)`
-/

namespace A080871.P6742024529543838368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (n + 1) - Int.tmod (A041023 n) (A199336 (n + 1))

end

end A080871.P6742024529543838368

namespace A080871

/-- `A237262(n+1)-A041023(n)%A199336(n+1)` -/
def P6742024529543838368.Spec : Prop :=
  ∀ n, P6742024529543838368.a n = A080871 n

end A080871

/-! ## A080871.P7855822227821554873

`gcd(A001090(n), A105045(2*n+1))`
-/

namespace A080871.P7855822227821554873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001090 n) (A105045 (2 * n + 1))

end

end A080871.P7855822227821554873

namespace A080871

/-- `gcd(A001090(n), A105045(2*n+1))` -/
def P7855822227821554873.Spec : Prop :=
  ∀ n, (P7855822227821554873.a n : ℤ) = A080871 n

end A080871

/-! ## A080871.P5705277682354556227

`gcd(A105045(2*n), A105045(A005408(n)))`
-/

namespace A080871.P5705277682354556227
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A105045 (2 * n)) (A105045 (A005408 n).toNat)

end

end A080871.P5705277682354556227

namespace A080871

/-- `gcd(A105045(2*n), A105045(A005408(n)))` -/
def P5705277682354556227.Spec : Prop :=
  ∀ n, (P5705277682354556227.a n : ℤ) = A080871 n

end A080871

/-! ## A080871.P2262089142667833427

`gcd(A001090(n), A182432(n))`
-/

namespace A080871.P2262089142667833427
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001090 n) (A182432 n)

end

end A080871.P2262089142667833427

namespace A080871

/-- `gcd(A001090(n), A182432(n))` -/
def P2262089142667833427.Spec : Prop :=
  ∀ n, (P2262089142667833427.a n : ℤ) = A080871 n

end A080871

/-!
# A080872: a(n)*a(n+3) - a(n+1)*a(n+2) = 4, given a(0)=a(1)=1, a(2)=5.

The programs for A080872, the canonical program `A080872.P4709834132088589509` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080872 has offset 0).

The definition of A080872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080872.P4709834132088589509

`ogf((1+x-5x^2-x^3)/(1-10x^2+x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080872

/-- `ogf((1+x-5x^2-x^3)/(1-10x^2+x^4))` -/
def P4709834132088589509.Spec : Prop :=
  ∀ n, P4709834132088589509.a n = A080872 n

theorem P4709834132088589509.correct : P4709834132088589509.Spec := by
  intro n
  simp only [A080872]

end A080872

/-! ## A080872.P6967931245012140735

`10*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=5, a(3)=9`
-/

namespace A080872.P6967931245012140735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5, 9] fun n a =>
  10 * a (n - 2) - a (n - 4)

end

end A080872.P6967931245012140735

namespace A080872

/-- `10*a(n-2)-a(n-4)` -/
def P6967931245012140735.Spec : Prop :=
  ∀ n, P6967931245012140735.a n = A080872 n

/-- Found by the tactic `generating_function`. -/
theorem P6967931245012140735.correct : P6967931245012140735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080872, Nat.add_sub_cancel, A080872.P6967931245012140735.a, A080872.P4709834132088589509.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080872

/-! ## A080872.P16340030361718562812

`Δ[A129444(n+1)]`
-/

namespace A080872.P16340030361718562812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080872.P16340030361718562812

namespace A080872

/-- `Δ[A129444(n+1)]` -/
def P16340030361718562812.Spec : Prop :=
  ∀ n, P16340030361718562812.a n = A080872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16340030361718562812.correct : P16340030361718562812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P16340030361718562812.f1, A080872.P16340030361718562812.a, A080872.P4709834132088589509.a] [A129444, A129444.P9566826332152955817.a]

end A080872

/-! ## A080872.P4101978064122722508

`A129444(n+2)-A129444(n+1)`
-/

namespace A080872.P4101978064122722508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129444 (n + 2) - A129444 (n + 1)

end

end A080872.P4101978064122722508

namespace A080872

/-- `A129444(n+2)-A129444(n+1)` -/
def P4101978064122722508.Spec : Prop :=
  ∀ n, P4101978064122722508.a n = A080872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4101978064122722508.correct : P4101978064122722508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P4101978064122722508.a, A080872.P4709834132088589509.a] [A129444, A129444.P9566826332152955817.a]

end A080872

/-! ## A080872.P17613959575223411902

`Δ[A136331(n)/3]`
-/

namespace A080872.P17613959575223411902
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136331 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080872.P17613959575223411902

namespace A080872

/-- `Δ[A136331(n)/3]` -/
def P17613959575223411902.Spec : Prop :=
  ∀ n, P17613959575223411902.a n = (A080872 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17613959575223411902.correct : P17613959575223411902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P17613959575223411902.f1, A080872.P17613959575223411902.a, A080872.P4709834132088589509.a] [A136331, A136331.P14148735285691192047.a]

end A080872

/-! ## A080872.P18083258565490898165

`2*A080806(n+1)-Δ[A233450(n+1)]`
-/

namespace A080872.P18083258565490898165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080806 (n + 1) - (f1 (n + 1) - f1 n)

end

end A080872.P18083258565490898165

namespace A080872

/-- `2*A080806(n+1)-Δ[A233450(n+1)]` -/
def P18083258565490898165.Spec : Prop :=
  ∀ n, P18083258565490898165.a n = A080872 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18083258565490898165.correct : P18083258565490898165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080872, Nat.add_sub_cancel, A080872.P18083258565490898165.f1, A080872.P18083258565490898165.a, A080872.P4709834132088589509.a, A080806, A080806.P3674201817425840537.a, A233450, A233450.P5186238525161446861.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, -5, -1] [1, 0, -10, 0, 1] [1, -1, -10, 10, 1, -1] [1, -1, -20, 20, 102, -102, -20, 20, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A080872

/-! ## A080872.P12292285066538577934

`A233450(n+1)-(A077291(n)-2*A077288(n)-1)`
-/

namespace A080872.P12292285066538577934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 1) - (A077291 n - 2 * A077288 n - 1)

end

end A080872.P12292285066538577934

namespace A080872

/-- `A233450(n+1)-(A077291(n)-2*A077288(n)-1)` -/
def P12292285066538577934.Spec : Prop :=
  ∀ n, P12292285066538577934.a n = A080872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12292285066538577934.correct : P12292285066538577934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P12292285066538577934.a, A080872.P4709834132088589509.a] [A077288, A077288.P17818442123973628716.a, A077291, A077291.P18405443492975437405.a, A233450, A233450.P5186238525161446861.a]

end A080872

/-! ## A080872.P14773904830865002251

`A233450(n+1)-((A180483(n)-1)%A181442(n)-1)`
-/

namespace A080872.P14773904830865002251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 1) - (Int.tmod (A180483 n - 1) (A181442 n) - 1)

end

end A080872.P14773904830865002251

namespace A080872

/-- `A233450(n+1)-((A180483(n)-1)%A181442(n)-1)` -/
def P14773904830865002251.Spec : Prop :=
  ∀ n, P14773904830865002251.a n = A080872 n

end A080872

/-! ## A080872.P8826797492026090635

`Δ[A077291(n)-A080806(n+1)]`
-/

namespace A080872.P8826797492026090635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077291 n - A080806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080872.P8826797492026090635

namespace A080872

/-- `Δ[A077291(n)-A080806(n+1)]` -/
def P8826797492026090635.Spec : Prop :=
  ∀ n, P8826797492026090635.a n = A080872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8826797492026090635.correct : P8826797492026090635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P8826797492026090635.f1, A080872.P8826797492026090635.a, A080872.P4709834132088589509.a] [A077291, A077291.P18405443492975437405.a, A080806, A080806.P3674201817425840537.a]

end A080872

/-! ## A080872.P707712902076833209

`Δ[A077291(n)-2*A077288(n)]`
-/

namespace A080872.P707712902076833209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077291 n - 2 * A077288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080872.P707712902076833209

namespace A080872

/-- `Δ[A077291(n)-2*A077288(n)]` -/
def P707712902076833209.Spec : Prop :=
  ∀ n, P707712902076833209.a n = A080872 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P707712902076833209.correct : P707712902076833209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080872] [A080872.P707712902076833209.f1, A080872.P707712902076833209.a, A080872.P4709834132088589509.a] [A077288, A077288.P17818442123973628716.a, A077291, A077291.P18405443492975437405.a]

end A080872

/-! ## A080872.P9907516883828178814

`Δ[A041006(n)]%Δ[A080806(n+1)]`
-/

namespace A080872.P9907516883828178814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (n + 1) - f2 n)

end

end A080872.P9907516883828178814

namespace A080872

/-- `Δ[A041006(n)]%Δ[A080806(n+1)]` -/
def P9907516883828178814.Spec : Prop :=
  ∀ n, P9907516883828178814.a n = A080872 n

end A080872

/-! ## A080872.P18122830147834534707

`Δ[A165517(n+1)]%Δ[A080806(n+1)]`
-/

namespace A080872.P18122830147834534707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (n + 1) - f2 n)

end

end A080872.P18122830147834534707

namespace A080872

/-- `Δ[A165517(n+1)]%Δ[A080806(n+1)]` -/
def P18122830147834534707.Spec : Prop :=
  ∀ n, P18122830147834534707.a n = A080872 n

end A080872

/-! ## A080872.P4130472971325767970

`A054318(n)/a(n-1)` with `a(0)=1`
-/

namespace A080872.P4130472971325767970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A054318 n : ℚ) / a (n - 1)

end

end A080872.P4130472971325767970

namespace A080872

/-- `A054318(n)/a(n-1)` -/
def P4130472971325767970.Spec : Prop :=
  ∀ n, P4130472971325767970.a n = (A080872 n : ℚ)

end A080872

/-! ## A080872.P13115175412373008750

`gcd(A004189(n), A171640(n+1))`
-/

namespace A080872.P13115175412373008750
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004189 n) (A171640 (n + 1))

end

end A080872.P13115175412373008750

namespace A080872

/-- `gcd(A004189(n), A171640(n+1))` -/
def P13115175412373008750.Spec : Prop :=
  ∀ n, (P13115175412373008750.a n : ℤ) = A080872 n

end A080872

/-! ## A080872.P13454854958760970746

`gcd(A004189(n), A181442(A004273(n)))`
-/

namespace A080872.P13454854958760970746
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004189 n) (A181442 (A004273 n).toNat)

end

end A080872.P13454854958760970746

namespace A080872

/-- `gcd(A004189(n), A181442(A004273(n)))` -/
def P13454854958760970746.Spec : Prop :=
  ∀ n, (P13454854958760970746.a n : ℤ) = A080872 n

end A080872

/-! ## A080872.P12203126480590324143

`gcd(A054318(n+1), A122652(n))`
-/

namespace A080872.P12203126480590324143
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A054318 (n + 1)) (A122652 n)

end

end A080872.P12203126480590324143

namespace A080872

/-- `gcd(A054318(n+1), A122652(n))` -/
def P12203126480590324143.Spec : Prop :=
  ∀ n, (P12203126480590324143.a n : ℤ) = A080872 n

end A080872

/-! ## A080872.P2701099505002503384

`gcd(A181442(2*n+1)-A004189(n+1), A181442(2*n))`
-/

namespace A080872.P2701099505002503384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A181442 (2 * n + 1) - A004189 (n + 1)) (A181442 (2 * n))

end

end A080872.P2701099505002503384

namespace A080872

/-- `gcd(A181442(2*n+1)-A004189(n+1), A181442(2*n))` -/
def P2701099505002503384.Spec : Prop :=
  ∀ n, (P2701099505002503384.a n : ℤ) = A080872 n

end A080872

/-!
# A080873: a(n)*a(n+3) - a(n+1)*a(n+2) = 5, given a(0)=a(1)=1, a(2)=2.

The programs for A080873, the canonical program `A080873.P4260100937000409475` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080873 has offset 0).

The definition of A080873 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080873.P4260100937000409475

`ogf((1+x-8x^2-3x^3)/(1-10x^2+x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080873

/-- `ogf((1+x-8x^2-3x^3)/(1-10x^2+x^4))` -/
def P4260100937000409475.Spec : Prop :=
  ∀ n, P4260100937000409475.a n = A080873 n

theorem P4260100937000409475.correct : P4260100937000409475.Spec := by
  intro n
  simp only [A080873]

end A080873

/-! ## A080873.P13654955056398525867

`10*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=7`
-/

namespace A080873.P13654955056398525867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 7] fun n a =>
  10 * a (n - 2) - a (n - 4)

end

end A080873.P13654955056398525867

namespace A080873

/-- `10*a(n-2)-a(n-4)` -/
def P13654955056398525867.Spec : Prop :=
  ∀ n, P13654955056398525867.a n = A080873 n

/-- Found by the tactic `generating_function`. -/
theorem P13654955056398525867.correct : P13654955056398525867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080873, Nat.add_sub_cancel, A080873.P13654955056398525867.a, A080873.P4260100937000409475.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080873

/-! ## A080873.P11486783998551040271

`a(n-1)*A010702(n)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A080873.P11486783998551040271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * A010702 n - a (n - 2)

end

end A080873.P11486783998551040271

namespace A080873

/-- `a(n-1)*A010702(n)-a(n-2)` -/
def P11486783998551040271.Spec : Prop :=
  ∀ n, P11486783998551040271.a n = A080873 n

end A080873

/-! ## A080873.P10728089391535481455

`A080874(n)-A004189(A004526(n))`
-/

namespace A080873.P10728089391535481455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080874 n - A004189 (A004526 n).toNat

end

end A080873.P10728089391535481455

namespace A080873

/-- `A080874(n)-A004189(A004526(n))` -/
def P10728089391535481455.Spec : Prop :=
  ∀ n, P10728089391535481455.a n = A080873 n

end A080873

/-! ## A080873.P4667546405927889853

`A152450(n)-A001078(A142150(n))`
-/

namespace A080873.P4667546405927889853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152450 n - A001078 (A142150 n).toNat

end

end A080873.P4667546405927889853

namespace A080873

/-- `A152450(n)-A001078(A142150(n))` -/
def P4667546405927889853.Spec : Prop :=
  ∀ n, P4667546405927889853.a n = A080873 n

end A080873

/-! ## A080873.P17005471356927255556

`2*A080872(n)-A152448(n)-A001078(A142150(n))`
-/

namespace A080873.P17005471356927255556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080872 n - A152448 n - A001078 (A142150 n).toNat

end

end A080873.P17005471356927255556

namespace A080873

/-- `2*A080872(n)-A152448(n)-A001078(A142150(n))` -/
def P17005471356927255556.Spec : Prop :=
  ∀ n, P17005471356927255556.a n = A080873 n

end A080873

/-! ## A080873.P13872377613709602872

`∑[A140781(n)]/A085376(n+1)`
-/

namespace A080873.P13872377613709602872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140781 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A085376 (n + 1) : ℚ)

end

end A080873.P13872377613709602872

namespace A080873

/-- `∑[A140781(n)]/A085376(n+1)` -/
def P13872377613709602872.Spec : Prop :=
  ∀ n, P13872377613709602872.a n = (A080873 n : ℚ)

end A080873

/-!
# A080874: a(n)*a(n+3) - a(n+1)*a(n+2) = 5, given a(0)=a(1)=1, a(2)=3.

The programs for A080874, the canonical program `A080874.P2681462505490945935` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080874 has offset 0).

The definition of A080874 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080874.P17420085743559688115

`ogf((1+x-7x^2-2x^3)/(1-10x^2+x^4))`
-/

namespace A080874.P17420085743559688115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -7, -2] [1, 0, -10, 0, 1] n

end

end A080874.P17420085743559688115

namespace A080874

/-- `ogf((1+x-7x^2-2x^3)/(1-10x^2+x^4))` -/
def P17420085743559688115.Spec : Prop :=
  ∀ n, P17420085743559688115.a n = A080874 n

/-- Found by the tactic `generating_function`. -/
theorem P17420085743559688115.correct : P17420085743559688115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080874, Nat.add_sub_cancel, A080874.P17420085743559688115.a, A080874.P2681462505490945935.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080874

/-! ## A080874.P2681462505490945935

`10*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=8`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080874

/-- `10*a(n-2)-a(n-4)` -/
def P2681462505490945935.Spec : Prop :=
  ∀ n, P2681462505490945935.a n = A080874 n

theorem P2681462505490945935.correct : P2681462505490945935.Spec := by
  intro n
  simp only [A080874]

end A080874

/-! ## A080874.P2601550276781758782

`A080873(n)+A004189(A004526(n))`
-/

namespace A080874.P2601550276781758782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 n + A004189 (A004526 n).toNat

end

end A080874.P2601550276781758782

namespace A080874

/-- `A080873(n)+A004189(A004526(n))` -/
def P2601550276781758782.Spec : Prop :=
  ∀ n, P2601550276781758782.a n = A080874 n

end A080874

/-! ## A080874.P8452444771243054739

`A041007(n)+A080873(n)-A129445(n+1)`
-/

namespace A080874.P8452444771243054739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041007 n + (A080873 n - A129445 (n + 1))

end

end A080874.P8452444771243054739

namespace A080874

/-- `A041007(n)+A080873(n)-A129445(n+1)` -/
def P8452444771243054739.Spec : Prop :=
  ∀ n, P8452444771243054739.a n = A080874 n

end A080874

/-! ## A080874.P3335619102147174465

`A259595(n)%A077410(A028310(n))`
-/

namespace A080874.P3335619102147174465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259595 n) (A077410 (A028310 n).toNat)

end

end A080874.P3335619102147174465

namespace A080874

/-- `A259595(n)%A077410(A028310(n))` -/
def P3335619102147174465.Spec : Prop :=
  ∀ n, P3335619102147174465.a n = A080874 n

end A080874

/-! ## A080874.P14414158776974002730

`A080873(n+1)+A080873(n+1)-A085376(n+1)`
-/

namespace A080874.P14414158776974002730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 1) + (A080873 (n + 1) - A085376 (n + 1))

end

end A080874.P14414158776974002730

namespace A080874

/-- `A080873(n+1)+A080873(n+1)-A085376(n+1)` -/
def P14414158776974002730.Spec : Prop :=
  ∀ n, P14414158776974002730.a n = A080874 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14414158776974002730.correct : P14414158776974002730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080874] [A080874.P14414158776974002730.a, A080874.P2681462505490945935.a] [A080873, A080873.P4260100937000409475.a, A085376, A085376.P7463115759885819397.a]

end A080874

/-! ## A080874.P1543066360064069761

`A080873(n+3)%Δ[A074061(n)]`
-/

namespace A080874.P1543066360064069761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080873 (n + 3)) (f1 (n + 1) - f1 n)

end

end A080874.P1543066360064069761

namespace A080874

/-- `A080873(n+3)%Δ[A074061(n)]` -/
def P1543066360064069761.Spec : Prop :=
  ∀ n, P1543066360064069761.a n = A080874 n

end A080874

/-!
# A080875: a(n)*a(n+3) - a(n+1)*a(n+2) = 5, given a(0)=a(1)=1, a(2)=6.

The programs for A080875, the canonical program `A080875.P8987844099769242732` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080875 has offset 0).

The definition of A080875 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080875.P8987844099769242732

`ogf((1+x-6x^2-x^3)/(1-12x^2+x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080875

/-- `ogf((1+x-6x^2-x^3)/(1-12x^2+x^4))` -/
def P8987844099769242732.Spec : Prop :=
  ∀ n, P8987844099769242732.a n = A080875 n

theorem P8987844099769242732.correct : P8987844099769242732.Spec := by
  intro n
  simp only [A080875]

end A080875

/-! ## A080875.P3188672804834285152

`(a(n-1)*a(n-2)+5)/a(n-3)` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A080875.P3188672804834285152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  (a (n - 1) * a (n - 2) + 5) / a (n - 3)

end

end A080875.P3188672804834285152

namespace A080875

/-- `(a(n-1)*a(n-2)+5)/a(n-3)` -/
def P3188672804834285152.Spec : Prop :=
  ∀ n, P3188672804834285152.a n = (A080875 n : ℚ)

end A080875

/-! ## A080875.P9046009107032951495

`A253621(n)/a(n-1)` with `a(0)=1`
-/

namespace A080875.P9046009107032951495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A253621 n : ℚ) / a (n - 1)

end

end A080875.P9046009107032951495

namespace A080875

/-- `A253621(n)/a(n-1)` -/
def P9046009107032951495.Spec : Prop :=
  ∀ n, P9046009107032951495.a n = (A080875 n : ℚ)

end A080875

/-! ## A080875.P14844853089121755925

`gcd(∑[A023038(n)], A253621(n+1))`
-/

namespace A080875.P14844853089121755925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A253621 (n + 1))

end

end A080875.P14844853089121755925

namespace A080875

/-- `gcd(∑[A023038(n)], A253621(n+1))` -/
def P14844853089121755925.Spec : Prop :=
  ∀ n, (P14844853089121755925.a n : ℤ) = A080875 n

end A080875

/-! ## A080875.P1522989813184142260

`gcd(A041059(A004273(n)), A133272(n+1))`
-/

namespace A080875.P1522989813184142260
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041059 (A004273 n).toNat) (A133272 (n + 1))

end

end A080875.P1522989813184142260

namespace A080875

/-- `gcd(A041059(A004273(n)), A133272(n+1))` -/
def P1522989813184142260.Spec : Prop :=
  ∀ n, (P1522989813184142260.a n : ℤ) = A080875 n

end A080875

/-! ## A080875.P6404415174282628254

`gcd(A023038(n)+1, ceil(A041059(2*n)/2))`
-/

namespace A080875.P6404415174282628254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A023038 n + 1) ⌈(A041059 (2 * n) : ℚ) / 2⌉

end

end A080875.P6404415174282628254

namespace A080875

/-- `gcd(A023038(n)+1, ceil(A041059(2*n)/2))` -/
def P6404415174282628254.Spec : Prop :=
  ∀ n, (P6404415174282628254.a n : ℤ) = A080875 n

end A080875

/-!
# A080876: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0) = 1, a(1) = 1, and a(2) = 1.

The programs for A080876, the canonical program `A080876.P14458215917925527806` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080876 has offset 0).

The definition of A080876 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080876.P14458215917925527806

`ogf((1+x-7x^2-6x^3)/(1-8x^2+4x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080876

/-- `ogf((1+x-7x^2-6x^3)/(1-8x^2+4x^4))` -/
def P14458215917925527806.Spec : Prop :=
  ∀ n, P14458215917925527806.a n = A080876 n

theorem P14458215917925527806.correct : P14458215917925527806.Spec := by
  intro n
  simp only [A080876]

end A080876

/-! ## A080876.P2438473256737132746

`4*(2*a(n-2)-a(n-4))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A080876.P2438473256737132746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  4 * (2 * a (n - 2) - a (n - 4))

end

end A080876.P2438473256737132746

namespace A080876

/-- `4*(2*a(n-2)-a(n-4))` -/
def P2438473256737132746.Spec : Prop :=
  ∀ n, P2438473256737132746.a n = A080876 n

/-- Found by the tactic `generating_function`. -/
theorem P2438473256737132746.correct : P2438473256737132746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080876, Nat.add_sub_cancel, A080876.P2438473256737132746.a, A080876.P14458215917925527806.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080876

/-! ## A080876.P12646489625662600992

`abs(A080040(n)-A080882(n))`
-/

namespace A080876.P12646489625662600992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A080040 n - A080882 n|

end

end A080876.P12646489625662600992

namespace A080876

/-- `abs(A080040(n)-A080882(n))` -/
def P12646489625662600992.Spec : Prop :=
  ∀ n, P12646489625662600992.a n = A080876 n

end A080876

/-! ## A080876.P5749726248111178156

`(A080040(n)-A080882(n))*A033999(n)`
-/

namespace A080876.P5749726248111178156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080040 n - A080882 n) * A033999 n

end

end A080876.P5749726248111178156

namespace A080876

/-- `(A080040(n)-A080882(n))*A033999(n)` -/
def P5749726248111178156.Spec : Prop :=
  ∀ n, P5749726248111178156.a n = A080876 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5749726248111178156.correct : P5749726248111178156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080876] [A080876.P5749726248111178156.a, A080876.P14458215917925527806.a] [A033999, A033999.P17703899380244199787.a, A080040, A080040.P13554563392356567984.a, A080882, A080882.P8678678925857784112.a]

end A080876

/-! ## A080876.P6734254790141202225

`(A080040(n)-A080882(n))*A057077(2*n)`
-/

namespace A080876.P6734254790141202225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080040 n - A080882 n) * A057077 (2 * n)

end

end A080876.P6734254790141202225

namespace A080876

/-- `(A080040(n)-A080882(n))*A057077(2*n)` -/
def P6734254790141202225.Spec : Prop :=
  ∀ n, P6734254790141202225.a n = A080876 n

end A080876

/-! ## A080876.P6412770766917707699

`(A080040(n)-A080882(n))*(A109499(n)-A015521(n))`
-/

namespace A080876.P6412770766917707699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A080040 n - A080882 n) * (A109499 n - A015521 n)

end

end A080876.P6412770766917707699

namespace A080876

/-- `(A080040(n)-A080882(n))*(A109499(n)-A015521(n))` -/
def P6412770766917707699.Spec : Prop :=
  ∀ n, P6412770766917707699.a n = A080876 n

end A080876

/-! ## A080876.P5290042438496688636

`A094433(n)/A182522(n)`
-/

namespace A080876.P5290042438496688636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094433 n : ℚ) / (A182522 n : ℚ)

end

end A080876.P5290042438496688636

namespace A080876

/-- `A094433(n)/A182522(n)` -/
def P5290042438496688636.Spec : Prop :=
  ∀ n, P5290042438496688636.a n = (A080876 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5290042438496688636.correct : P5290042438496688636.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080876] [A080876.P5290042438496688636.a, A080876.P14458215917925527806.a] [A094433, A094433.P2116513725100723882.a, A182522, A182522.P14682687547002529594.a]

end A080876

/-!
# A080877: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=1, a(2)=2.

The programs for A080877, the canonical program `A080877.P12211683478253648043` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080877 has offset 0).

The definition of A080877 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080877.P12211683478253648043

`ogf((1+x-4x^2-3x^3)/(1-6x^2+4x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080877

/-- `ogf((1+x-4x^2-3x^3)/(1-6x^2+4x^4))` -/
def P12211683478253648043.Spec : Prop :=
  ∀ n, P12211683478253648043.a n = A080877 n

theorem P12211683478253648043.correct : P12211683478253648043.Spec := by
  intro n
  simp only [A080877]

end A080877

/-! ## A080877.P8771896507845911148

`6*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A080877.P8771896507845911148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3] fun n a =>
  6 * a (n - 2) - 4 * a (n - 4)

end

end A080877.P8771896507845911148

namespace A080877

/-- `6*a(n-2)-4*a(n-4)` -/
def P8771896507845911148.Spec : Prop :=
  ∀ n, P8771896507845911148.a n = A080877 n

/-- Found by the tactic `generating_function`. -/
theorem P8771896507845911148.correct : P8771896507845911148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080877, Nat.add_sub_cancel, A080877.P8771896507845911148.a, A080877.P12211683478253648043.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080877

/-! ## A080877.P8815462984702831171

`A080878(n)-A084326(A004526(n))`
-/

namespace A080877.P8815462984702831171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080878 n - A084326 (A004526 n).toNat

end

end A080877.P8815462984702831171

namespace A080877

/-- `A080878(n)-A084326(A004526(n))` -/
def P8815462984702831171.Spec : Prop :=
  ∀ n, P8815462984702831171.a n = A080877 n

end A080877

/-! ## A080877.P17982595340420743186

`A016116(n+1)/2*A005247(n)-A084326(A004526(n))`
-/

namespace A080877.P17982595340420743186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016116 (n + 1) : ℚ) / 2 * (A005247 n : ℚ) - (A084326 (A004526 n).toNat : ℚ)

end

end A080877.P17982595340420743186

namespace A080877

/-- `A016116(n+1)/2*A005247(n)-A084326(A004526(n))` -/
def P17982595340420743186.Spec : Prop :=
  ∀ n, P17982595340420743186.a n = (A080877 n : ℚ)

end A080877

/-!
# A080878: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=1, a(2)=3.

The programs for A080878, the canonical program `A080878.P2200094174464789267` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080878 has offset 0).

The definition of A080878 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080878.P8008777226175527778

`ogf((1+x-3x^2-2x^3)/(1-6x^2+4x^4))`
-/

namespace A080878.P8008777226175527778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, -2] [1, 0, -6, 0, 4] n

end

end A080878.P8008777226175527778

namespace A080878

/-- `ogf((1+x-3x^2-2x^3)/(1-6x^2+4x^4))` -/
def P8008777226175527778.Spec : Prop :=
  ∀ n, P8008777226175527778.a n = A080878 n

/-- Found by the tactic `generating_function`. -/
theorem P8008777226175527778.correct : P8008777226175527778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080878, Nat.add_sub_cancel, A080878.P8008777226175527778.a, A080878.P2200094174464789267.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080878

/-! ## A080878.P2200094174464789267

`6*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080878

/-- `6*a(n-2)-4*a(n-4)` -/
def P2200094174464789267.Spec : Prop :=
  ∀ n, P2200094174464789267.a n = A080878 n

theorem P2200094174464789267.correct : P2200094174464789267.Spec := by
  intro n
  simp only [A080878]

end A080878

/-! ## A080878.P17574208089240816606

`2*floor(ϕ²*a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A080878.P17574208089240816606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * ⌊Real.goldenRatio ^ 2 * (a (n - 2) : ℝ)⌋

end

end A080878.P17574208089240816606

namespace A080878

/-- `2*floor(ϕ²*a(n-2))` -/
def P17574208089240816606.Spec : Prop :=
  ∀ n, P17574208089240816606.a n = A080878 n

end A080878

/-! ## A080878.P6773298257745054849

`A016116(n+1)/2*A005247(n)`
-/

namespace A080878.P6773298257745054849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016116 (n + 1) : ℚ) / 2 * (A005247 n : ℚ)

end

end A080878.P6773298257745054849

namespace A080878

/-- `A016116(n+1)/2*A005247(n)` -/
def P6773298257745054849.Spec : Prop :=
  ∀ n, P6773298257745054849.a n = (A080878 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6773298257745054849.correct : P6773298257745054849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080878] [A080878.P6773298257745054849.a, A080878.P2200094174464789267.a] [A005247, A005247.P3125104772990869429.a, A016116, A016116.P661627231399665482.a]

end A080878

/-! ## A080878.P7871141957824960967

`A080877(n+1)/A000034(n)`
-/

namespace A080878.P7871141957824960967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080877 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A080878.P7871141957824960967

namespace A080878

/-- `A080877(n+1)/A000034(n)` -/
def P7871141957824960967.Spec : Prop :=
  ∀ n, P7871141957824960967.a n = (A080878 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7871141957824960967.correct : P7871141957824960967.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080878] [A080878.P7871141957824960967.a, A080878.P2200094174464789267.a] [A000034, A000034.P10773112074177680709.a, A080877, A080877.P12211683478253648043.a]

end A080878

/-! ## A080878.P11332352072291898374

`A080877(n+1)/A080879(n+1)*A080882(n)`
-/

namespace A080878.P11332352072291898374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080877 (n + 1) : ℚ) / (A080879 (n + 1) : ℚ) * (A080882 n : ℚ)

end

end A080878.P11332352072291898374

namespace A080878

/-- `A080877(n+1)/A080879(n+1)*A080882(n)` -/
def P11332352072291898374.Spec : Prop :=
  ∀ n, P11332352072291898374.a n = (A080878 n : ℚ)

end A080878

/-!
# A080879: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=1, a(2)=6.

The programs for A080879, the canonical program `A080879.P7427097367024312752` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080879 has offset 0).

The definition of A080879 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080879.P7427097367024312752

`ogf((1+x-2x^2-x^3)/(1-8x^2+4x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080879

/-- `ogf((1+x-2x^2-x^3)/(1-8x^2+4x^4))` -/
def P7427097367024312752.Spec : Prop :=
  ∀ n, P7427097367024312752.a n = A080879 n

theorem P7427097367024312752.correct : P7427097367024312752.Spec := by
  intro n
  simp only [A080879]

end A080879

/-! ## A080879.P11083065937678121648

`floor(2*(sqrt(3)+2)*a(n-2))` with `a(0)=1, a(1)=1, a(2)=6`
-/

namespace A080879.P11083065937678121648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 6] fun n a =>
  ⌊2 * ((Real.sqrt (3 : ℝ) + 2) * (a (n - 2) : ℝ))⌋

end

end A080879.P11083065937678121648

namespace A080879

/-- `floor(2*(sqrt(3)+2)*a(n-2))` -/
def P11083065937678121648.Spec : Prop :=
  ∀ n, P11083065937678121648.a n = A080879 n

end A080879

/-! ## A080879.P18052697967345856671

`A080876(n+3)/A010694(n)`
-/

namespace A080879.P18052697967345856671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080876 (n + 3) : ℚ) / (A010694 n : ℚ)

end

end A080879.P18052697967345856671

namespace A080879

/-- `A080876(n+3)/A010694(n)` -/
def P18052697967345856671.Spec : Prop :=
  ∀ n, P18052697967345856671.a n = (A080879 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P18052697967345856671.correct : P18052697967345856671.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A080879] [A080879.P18052697967345856671.a, A080879.P7427097367024312752.a] [A010694, A010694.P1435749305303613702.a, A080876, A080876.P14458215917925527806.a]

end A080879

/-! ## A080879.P1379035257005774939

`A086405(n)/A074324(n+1)`
-/

namespace A080879.P1379035257005774939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086405 n : ℚ) / (A074324 (n + 1) : ℚ)

end

end A080879.P1379035257005774939

namespace A080879

/-- `A086405(n)/A074324(n+1)` -/
def P1379035257005774939.Spec : Prop :=
  ∀ n, P1379035257005774939.a n = (A080879 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1379035257005774939.correct : P1379035257005774939.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080879] [A080879.P1379035257005774939.a, A080879.P7427097367024312752.a] [A074324, A074324.P13461627503322986304.a, A086405, A086405.P4485142873803144911.a]

end A080879

/-! ## A080879.P1865278277894461273

`A086405(n)/A166552(n+1)`
-/

namespace A080879.P1865278277894461273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086405 n : ℚ) / (A166552 (n + 1) : ℚ)

end

end A080879.P1865278277894461273

namespace A080879

/-- `A086405(n)/A166552(n+1)` -/
def P1865278277894461273.Spec : Prop :=
  ∀ n, P1865278277894461273.a n = (A080879 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1865278277894461273.correct : P1865278277894461273.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080879] [A080879.P1865278277894461273.a, A080879.P7427097367024312752.a] [A086405, A086405.P4485142873803144911.a, A166552, A166552.P11253070480868410150.a]

end A080879

/-! ## A080879.P1594050119305090649

`A086405(n)/A211221(A065190(n+1))`
-/

namespace A080879.P1594050119305090649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086405 n : ℚ) / (A211221 (A065190 (n + 1)).toNat : ℚ)

end

end A080879.P1594050119305090649

namespace A080879

/-- `A086405(n)/A211221(A065190(n+1))` -/
def P1594050119305090649.Spec : Prop :=
  ∀ n, P1594050119305090649.a n = (A080879 n : ℚ)

end A080879

/-! ## A080879.P15663920447859311099

`(A094434(n+1)+A094433(n+1))/A074324(n+1)`
-/

namespace A080879.P15663920447859311099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094434 (n + 1) + A094433 (n + 1) : ℚ) / (A074324 (n + 1) : ℚ)

end

end A080879.P15663920447859311099

namespace A080879

/-- `(A094434(n+1)+A094433(n+1))/A074324(n+1)` -/
def P15663920447859311099.Spec : Prop :=
  ∀ n, P15663920447859311099.a n = (A080879 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15663920447859311099.correct : P15663920447859311099.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A080879] [A080879.P15663920447859311099.a, A080879.P7427097367024312752.a] [A074324, A074324.P13461627503322986304.a, A094433, A094433.P2116513725100723882.a, A094434, A094434.P16660625150671131354.a]

end A080879

/-! ## A080879.P8720938905895318953

`(A206948(n+1)+A012781(n+1))/A074324(n+1)`
-/

namespace A080879.P8720938905895318953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206948 (n + 1) + A012781 (n + 1) : ℚ) / (A074324 (n + 1) : ℚ)

end

end A080879.P8720938905895318953

namespace A080879

/-- `(A206948(n+1)+A012781(n+1))/A074324(n+1)` -/
def P8720938905895318953.Spec : Prop :=
  ∀ n, P8720938905895318953.a n = (A080879 n : ℚ)

end A080879

/-! ## A080879.P10579814008847616626

`∑[A287807(n)/A040000(n)]/A074324(n+1)`
-/

namespace A080879.P10579814008847616626
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A287807 n : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / (A074324 (n + 1) : ℚ)

end

end A080879.P10579814008847616626

namespace A080879

/-- `∑[A287807(n)/A040000(n)]/A074324(n+1)` -/
def P10579814008847616626.Spec : Prop :=
  ∀ n, P10579814008847616626.a n = (A080879 n : ℚ)

end A080879

/-!
# A080880: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=2, a(2)=2.

The programs for A080880, the canonical program `A080880.P9509500817306383661` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080880 has offset 0).

The definition of A080880 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080880.P9509500817306383661

`ogf((1+2x-3x^2-5x^3)/(1-5x^2+4x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080880

/-- `ogf((1+2x-3x^2-5x^3)/(1-5x^2+4x^4))` -/
def P9509500817306383661.Spec : Prop :=
  ∀ n, P9509500817306383661.a n = A080880 n

theorem P9509500817306383661.correct : P9509500817306383661.Spec := by
  intro n
  simp only [A080880]

end A080880

/-! ## A080880.P16308829520346420590

`5/6+5/12*2^n-1/6*(-1)^n-1/12*(-2)^n`
-/

namespace A080880.P16308829520346420590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 6 + (5 : ℚ) / 12 * (2 ^ n : ℚ) - (1 : ℚ) / 6 * ((-1) ^ n : ℚ) - (1 : ℚ) / 12 * ((-2) ^ n : ℚ)

end

end A080880.P16308829520346420590

namespace A080880

/-- `5/6+5/12*2^n-1/6*(-1)^n-1/12*(-2)^n` -/
def P16308829520346420590.Spec : Prop :=
  ∀ n, P16308829520346420590.a n = (A080880 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16308829520346420590.correct : P16308829520346420590.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080880, Nat.add_sub_cancel, A080880.P16308829520346420590.a, A080880.P9509500817306383661.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080880

/-! ## A080880.P3591932084647429931

`gcd(2, n)+4*(a(n-2)-1)` with `a(0)=1, a(1)=2`
-/

namespace A080880.P3591932084647429931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Nat.gcd 2 n : ℤ) + 4 * (a (n - 2) - 1)

end

end A080880.P3591932084647429931

namespace A080880

/-- `gcd(2, n)+4*(a(n-2)-1)` -/
def P3591932084647429931.Spec : Prop :=
  ∀ n, P3591932084647429931.a n = A080880 n

end A080880

/-! ## A080880.P8954270813689031306

`4*a(n-2)-(n%2+2)` with `a(0)=1, a(1)=2`
-/

namespace A080880.P8954270813689031306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 2) - ((n % 2 + 2 : ℕ) : ℤ)

end

end A080880.P8954270813689031306

namespace A080880

/-- `4*a(n-2)-(n%2+2)` -/
def P8954270813689031306.Spec : Prop :=
  ∀ n, P8954270813689031306.a n = A080880 n

/-- Found by the tactic `generating_function`. -/
theorem P8954270813689031306.correct : P8954270813689031306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080880, Nat.add_sub_cancel, A080880.P8954270813689031306.a, A080880.P9509500817306383661.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080880

/-! ## A080880.P233933962113408391

`∑[A001045(abs(A057077(2*n)+1-n))]`
-/

namespace A080880.P233933962113408391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 |A057077 (2 * n) + 1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080880.P233933962113408391

namespace A080880

/-- `∑[A001045(abs(A057077(2*n)+1-n))]` -/
def P233933962113408391.Spec : Prop :=
  ∀ n, P233933962113408391.a n = A080880 n

end A080880

/-! ## A080880.P580943890278005034

`∑[A001045(abs(A057077(2*n)-(n-1)))]`
-/

namespace A080880.P580943890278005034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 |A057077 (2 * n) - ((n : ℤ) - 1)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080880.P580943890278005034

namespace A080880

/-- `∑[A001045(abs(A057077(2*n)-(n-1)))]` -/
def P580943890278005034.Spec : Prop :=
  ∀ n, P580943890278005034.a n = A080880 n

end A080880

/-! ## A080880.P8459611895327336295

`(2^n+2)/(gcd(2, n)+1)`
-/

namespace A080880.P8459611895327336295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (Nat.gcd 2 n + 1 : ℚ)

end

end A080880.P8459611895327336295

namespace A080880

/-- `(2^n+2)/(gcd(2, n)+1)` -/
def P8459611895327336295.Spec : Prop :=
  ∀ n, P8459611895327336295.a n = (A080880 n : ℚ)

end A080880

/-! ## A080880.P11351402605902137847

`(2^n+2)/(3-n%2)`
-/

namespace A080880.P11351402605902137847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (3 - ((n % 2 : ℕ) : ℤ) : ℚ)

end

end A080880.P11351402605902137847

namespace A080880

/-- `(2^n+2)/(3-n%2)` -/
def P11351402605902137847.Spec : Prop :=
  ∀ n, P11351402605902137847.a n = (A080880 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11351402605902137847.correct : P11351402605902137847.Spec := by
  sequence_tactic Tactics.offset_window_closers [A080880] [A080880.P11351402605902137847.a, A080880.P9509500817306383661.a] []

end A080880

/-! ## A080880.P334713585077333064

`(2^n+2)/(3-and(1, n))`
-/

namespace A080880.P334713585077333064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (3 - (Nat.land 1 n : ℤ) : ℚ)

end

end A080880.P334713585077333064

namespace A080880

/-- `(2^n+2)/(3-and(1, n))` -/
def P334713585077333064.Spec : Prop :=
  ∀ n, P334713585077333064.a n = (A080880 n : ℚ)

end A080880

/-! ## A080880.P8695614535743527444

`(2^n+2)/xor(3, and(1, n))`
-/

namespace A080880.P8695614535743527444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (Nat.xor 3 (Nat.land 1 n) : ℚ)

end

end A080880.P8695614535743527444

namespace A080880

/-- `(2^n+2)/xor(3, and(1, n))` -/
def P8695614535743527444.Spec : Prop :=
  ∀ n, P8695614535743527444.a n = (A080880 n : ℚ)

end A080880

/-! ## A080880.P106519564895411264

`floor(∑[4*a(n-2)]/3)` with `a(0)=4, a(1)=2, a(2)=1`
-/

namespace A080880.P106519564895411264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 2, 1] fun n f1 =>
  4 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A080880.P106519564895411264

namespace A080880

/-- `floor(∑[4*a(n-2)]/3)` -/
def P106519564895411264.Spec : Prop :=
  ∀ n, P106519564895411264.a n = A080880 n

end A080880

/-! ## A080880.P12671866914233447943

`(2^n+2)/A010693(n+1)`
-/

namespace A080880.P12671866914233447943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (A010693 (n + 1) : ℚ)

end

end A080880.P12671866914233447943

namespace A080880

/-- `(2^n+2)/A010693(n+1)` -/
def P12671866914233447943.Spec : Prop :=
  ∀ n, P12671866914233447943.a n = (A080880 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12671866914233447943.correct : P12671866914233447943.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080880] [A080880.P12671866914233447943.a, A080880.P9509500817306383661.a] [A010693, A010693.P9719559114122647880.a]

end A080880

/-! ## A080880.P1788613353695372945

`(2^n+2)/(4-A176895(2*n))`
-/

namespace A080880.P1788613353695372945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 2 : ℚ) / (4 - A176895 (2 * n) : ℚ)

end

end A080880.P1788613353695372945

namespace A080880

/-- `(2^n+2)/(4-A176895(2*n))` -/
def P1788613353695372945.Spec : Prop :=
  ∀ n, P1788613353695372945.a n = (A080880 n : ℚ)

end A080880

/-! ## A080880.P5872691706882281804

`A052548(n)/A176059(n)`
-/

namespace A080880.P5872691706882281804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052548 n : ℚ) / (A176059 n : ℚ)

end

end A080880.P5872691706882281804

namespace A080880

/-- `A052548(n)/A176059(n)` -/
def P5872691706882281804.Spec : Prop :=
  ∀ n, P5872691706882281804.a n = (A080880 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5872691706882281804.correct : P5872691706882281804.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080880] [A080880.P5872691706882281804.a, A080880.P9509500817306383661.a] [A052548, A052548.P18180923888402085992.a, A176059, A176059.P3242393250982034900.a]

end A080880

/-! ## A080880.P13424792927863570415

`A052548(n)/(A059841(n)+2)`
-/

namespace A080880.P13424792927863570415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052548 n : ℚ) / (A059841 n + 2 : ℚ)

end

end A080880.P13424792927863570415

namespace A080880

/-- `A052548(n)/(A059841(n)+2)` -/
def P13424792927863570415.Spec : Prop :=
  ∀ n, P13424792927863570415.a n = (A080880 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13424792927863570415.correct : P13424792927863570415.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080880] [A080880.P13424792927863570415.a, A080880.P9509500817306383661.a] [A052548, A052548.P18180923888402085992.a, A059841, A059841.P7264174615531153985.a]

end A080880

/-! ## A080880.P5025504671565518045

`A140590(n)%A048573(n)`
-/

namespace A080880.P5025504671565518045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A140590 n) (A048573 n)

end

end A080880.P5025504671565518045

namespace A080880

/-- `A140590(n)%A048573(n)` -/
def P5025504671565518045.Spec : Prop :=
  ∀ n, P5025504671565518045.a n = A080880 n

end A080880

/-! ## A080880.P16290540653531218194

`A274232(n)/a(n-1)` with `a(0)=1`
-/

namespace A080880.P16290540653531218194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A274232 n : ℚ) / a (n - 1)

end

end A080880.P16290540653531218194

namespace A080880

/-- `A274232(n)/a(n-1)` -/
def P16290540653531218194.Spec : Prop :=
  ∀ n, P16290540653531218194.a n = (A080880 n : ℚ)

end A080880

/-! ## A080880.P8903663827351155761

`A266180(n)%A103204(n+1)`
-/

namespace A080880.P8903663827351155761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A266180 n) (A103204 (n + 1))

end

end A080880.P8903663827351155761

namespace A080880

/-- `A266180(n)%A103204(n+1)` -/
def P8903663827351155761.Spec : Prop :=
  ∀ n, P8903663827351155761.a n = A080880 n

end A080880

/-! ## A080880.P14436245873611513519

`(A000302(n)+A000079(n+1))/A084221(n+1)`
-/

namespace A080880.P14436245873611513519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000302 n + A000079 (n + 1) : ℚ) / (A084221 (n + 1) : ℚ)

end

end A080880.P14436245873611513519

namespace A080880

/-- `(A000302(n)+A000079(n+1))/A084221(n+1)` -/
def P14436245873611513519.Spec : Prop :=
  ∀ n, P14436245873611513519.a n = (A080880 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14436245873611513519.correct : P14436245873611513519.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080880] [A080880.P14436245873611513519.a, A080880.P9509500817306383661.a] [A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a, A084221, A084221.P15507329157837771757.a]

end A080880

/-! ## A080880.P4564589188116621347

`A094359(n+1)*A094360(n)/A084184(n+1)`
-/

namespace A080880.P4564589188116621347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094359 (n + 1) * A094360 n : ℚ) / (A084184 (n + 1) : ℚ)

end

end A080880.P4564589188116621347

namespace A080880

/-- `A094359(n+1)*A094360(n)/A084184(n+1)` -/
def P4564589188116621347.Spec : Prop :=
  ∀ n, P4564589188116621347.a n = (A080880 n : ℚ)

end A080880

/-!
# A080881: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=2, a(2)=10.

The programs for A080881, the canonical program `A080881.P7548754766842359764` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080881 has offset 0).

The definition of A080881 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080881.P7548754766842359764

`ogf((1+2x-x^2-x^3)/(1-11x^2+4x^4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080881

/-- `ogf((1+2x-x^2-x^3)/(1-11x^2+4x^4))` -/
def P7548754766842359764.Spec : Prop :=
  ∀ n, P7548754766842359764.a n = A080881 n

theorem P7548754766842359764.correct : P7548754766842359764.Spec := by
  intro n
  simp only [A080881]

end A080881

/-! ## A080881.P12131527768098692346

`A153800(A324697(n+1))-A342096(n+3)`
-/

namespace A080881.P12131527768098692346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153800 (A324697 (n + 1)).toNat - A342096 (n + 3)

end

end A080881.P12131527768098692346

namespace A080881

/-- `A153800(A324697(n+1))-A342096(n+3)` -/
def P12131527768098692346.Spec : Prop :=
  ∀ n, P12131527768098692346.a n = A080881 n

end A080881

/-!
# A080882: a(n)*a(n+3) - a(n+1)*a(n+2) = 2^n, given a(0)=1, a(1)=3, a(2)=7.

The programs for A080882, the canonical program `A080882.P8678678925857784112` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080882 has offset 0).

The definition of A080882 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080882.P6112594371146521139

`ogf((1+3x-x^2-2x^3)/(1-8x^2+4x^4))`
-/

namespace A080882.P6112594371146521139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1, -2] [1, 0, -8, 0, 4] n

end

end A080882.P6112594371146521139

namespace A080882

/-- `ogf((1+3x-x^2-2x^3)/(1-8x^2+4x^4))` -/
def P6112594371146521139.Spec : Prop :=
  ∀ n, P6112594371146521139.a n = A080882 n

/-- Found by the tactic `generating_function`. -/
theorem P6112594371146521139.correct : P6112594371146521139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080882, Nat.add_sub_cancel, A080882.P6112594371146521139.a, A080882.P8678678925857784112.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080882

/-! ## A080882.P8678678925857784112

`8*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=22`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080882

/-- `8*a(n-2)-4*a(n-4)` -/
def P8678678925857784112.Spec : Prop :=
  ∀ n, P8678678925857784112.a n = A080882 n

theorem P8678678925857784112.correct : P8678678925857784112.Spec := by
  intro n
  simp only [A080882]

end A080882

/-! ## A080882.P1821552736990766958

`floor(2*(sqrt(3)+2)*a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A080882.P1821552736990766958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ⌊2 * ((Real.sqrt (3 : ℝ) + 2) * (a (n - 2) : ℝ))⌋

end

end A080882.P1821552736990766958

namespace A080882

/-- `floor(2*(sqrt(3)+2)*a(n-2))` -/
def P1821552736990766958.Spec : Prop :=
  ∀ n, P1821552736990766958.a n = A080882 n

end A080882

/-! ## A080882.P9835530934418337252

`A080879(n+1)/A000034(n)`
-/

namespace A080882.P9835530934418337252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080879 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A080882.P9835530934418337252

namespace A080882

/-- `A080879(n+1)/A000034(n)` -/
def P9835530934418337252.Spec : Prop :=
  ∀ n, P9835530934418337252.a n = (A080882 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9835530934418337252.correct : P9835530934418337252.Spec := by
  sequence_tactic Tactics.window7_closers_references [A080882] [A080882.P9835530934418337252.a, A080882.P8678678925857784112.a] [A000034, A000034.P10773112074177680709.a, A080879, A080879.P7427097367024312752.a]

end A080882

/-! ## A080882.P5643665218759385355

`A080879(n+1)/Δ[A032766(n)]`
-/

namespace A080882.P5643665218759385355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080879 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A080882.P5643665218759385355

namespace A080882

/-- `A080879(n+1)/Δ[A032766(n)]` -/
def P5643665218759385355.Spec : Prop :=
  ∀ n, P5643665218759385355.a n = (A080882 n : ℚ)

end A080882

/-! ## A080882.P18107704767060537832

`A080879(n+1)/A329903(A000040(n+1))`
-/

namespace A080882.P18107704767060537832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080879 (n + 1) : ℚ) / (A329903 (A000040 (n + 1)).toNat : ℚ)

end

end A080882.P18107704767060537832

namespace A080882

/-- `A080879(n+1)/A329903(A000040(n+1))` -/
def P18107704767060537832.Spec : Prop :=
  ∀ n, P18107704767060537832.a n = (A080882 n : ℚ)

end A080882

/-! ## A080882.P1423510485309473652

`A080879(n+1)/A080877(n+1)*A080878(n)`
-/

namespace A080882.P1423510485309473652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080879 (n + 1) : ℚ) / (A080877 (n + 1) : ℚ) * (A080878 n : ℚ)

end

end A080882.P1423510485309473652

namespace A080882

/-- `A080879(n+1)/A080877(n+1)*A080878(n)` -/
def P1423510485309473652.Spec : Prop :=
  ∀ n, P1423510485309473652.a n = (A080882 n : ℚ)

end A080882

/-! ## A080882.P8864420653485322389

`A080876(n+4)/4`
-/

namespace A080882.P8864420653485322389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080876 (n + 4) : ℚ) / 4

end

end A080882.P8864420653485322389

namespace A080882

/-- `A080876(n+4)/4` -/
def P8864420653485322389.Spec : Prop :=
  ∀ n, P8864420653485322389.a n = (A080882 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8864420653485322389.correct : P8864420653485322389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080882] [A080882.P8864420653485322389.a, A080882.P8678678925857784112.a] [A080876, A080876.P14458215917925527806.a]

end A080882

/-!
# A080883: Distance of n to next square.

The programs for A080883, the canonical program `A080883.P16671210354402063406` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080883 has offset 0).

The definition of A080883 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080883.P16671210354402063406

`(A000196(n)+1)²-n`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080883

/-- `(A000196(n)+1)²-n` -/
def P16671210354402063406.Spec : Prop :=
  ∀ n, P16671210354402063406.a n = A080883 n

theorem P16671210354402063406.correct : P16671210354402063406.Spec := by
  intro n
  simp only [A080883]

end A080883

/-! ## A080883.P17621103863689244333

`fp[n²]²-n`
-/

namespace A080883.P17621103863689244333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 : ℤ) - (n : ℤ)

end

end A080883.P17621103863689244333

namespace A080883

/-- `fp[n²]²-n` -/
def P17621103863689244333.Spec : Prop :=
  ∀ n, P17621103863689244333.a n = A080883 n

end A080883

/-! ## A080883.P13977308134595163170

`∑[char[n²]]²-n`
-/

namespace A080883.P13977308134595163170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

end

end A080883.P13977308134595163170

namespace A080883

/-- `∑[char[n²]]²-n` -/
def P13977308134595163170.Spec : Prop :=
  ∀ n, P13977308134595163170.a n = A080883 n

end A080883

/-! ## A080883.P5844912724603303573

`(ceil(sqrt(n+1))²-n)%(n+4)`
-/

namespace A080883.P5844912724603303573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈Real.sqrt (n + 1 : ℝ)⌉ ^ 2 - (n : ℤ)) (n + 4 : ℤ)

end

end A080883.P5844912724603303573

namespace A080883

/-- `(ceil(sqrt(n+1))²-n)%(n+4)` -/
def P5844912724603303573.Spec : Prop :=
  ∀ n, P5844912724603303573.a n = A080883 n

end A080883

/-! ## A080883.P18227709668962084622

`abs(2*n-A165776(n))`
-/

namespace A080883.P18227709668962084622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A165776 n|

end

end A080883.P18227709668962084622

namespace A080883

/-- `abs(2*n-A165776(n))` -/
def P18227709668962084622.Spec : Prop :=
  ∀ n, P18227709668962084622.a n = A080883 n

end A080883

/-! ## A080883.P8300827448273922207

`A071797(A020703(n+1))`
-/

namespace A080883.P8300827448273922207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071797 (A020703 (n + 1)).toNat

end

end A080883.P8300827448273922207

namespace A080883

/-- `A071797(A020703(n+1))` -/
def P8300827448273922207.Spec : Prop :=
  ∀ n, P8300827448273922207.a n = A080883 n

end A080883

/-! ## A080883.P38850790964249936

`gcd(Δ[A048761(n)], A068527(n))`
-/

namespace A080883.P38850790964249936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048761 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A068527 n)

end

end A080883.P38850790964249936

namespace A080883

/-- `gcd(Δ[A048761(n)], A068527(n))` -/
def P38850790964249936.Spec : Prop :=
  ∀ n, (P38850790964249936.a n : ℤ) = A080883 n

end A080883

/-! ## A080883.P13001576708254683365

`Δ[n+∑[A068527(n)]]`
-/

namespace A080883.P13001576708254683365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080883.P13001576708254683365

namespace A080883

/-- `Δ[n+∑[A068527(n)]]` -/
def P13001576708254683365.Spec : Prop :=
  ∀ n, P13001576708254683365.a n = A080883 n

end A080883

/-! ## A080883.P10634984185693137198

`A179753(A078358(n+1))`
-/

namespace A080883.P10634984185693137198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179753 (A078358 (n + 1)).toNat

end

end A080883.P10634984185693137198

namespace A080883

/-- `A179753(A078358(n+1))` -/
def P10634984185693137198.Spec : Prop :=
  ∀ n, P10634984185693137198.a n = A080883 n

end A080883

/-! ## A080883.P4768432330581777273

`A256243(A071797(n+1)+n+1)`
-/

namespace A080883.P4768432330581777273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256243 (A071797 (n + 1) + (n + 1 : ℤ)).toNat

end

end A080883.P4768432330581777273

namespace A080883

/-- `A256243(A071797(n+1)+n+1)` -/
def P4768432330581777273.Spec : Prop :=
  ∀ n, P4768432330581777273.a n = A080883 n

end A080883

/-! ## A080883.P781297032244291308

`A068527(A267654(A048760(n))+n+1)`
-/

namespace A080883.P781297032244291308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068527 (A267654 (A048760 n).toNat + (n + 1 : ℤ)).toNat

end

end A080883.P781297032244291308

namespace A080883

/-- `A068527(A267654(A048760(n))+n+1)` -/
def P781297032244291308.Spec : Prop :=
  ∀ n, P781297032244291308.a n = A080883 n

end A080883

/-! ## A080883.P2497199729547317550

`A004736(A007606(n+1))`
-/

namespace A080883.P2497199729547317550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A007606 (n + 1)).toNat

end

end A080883.P2497199729547317550

namespace A080883

/-- `A004736(A007606(n+1))` -/
def P2497199729547317550.Spec : Prop :=
  ∀ n, P2497199729547317550.a n = A080883 n

end A080883

/-! ## A080883.P17766776132857148439

`A135034(A002522(A068527(n+1)))`
-/

namespace A080883.P17766776132857148439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135034 (A002522 (A068527 (n + 1)).toNat).toNat

end

end A080883.P17766776132857148439

namespace A080883

/-- `A135034(A002522(A068527(n+1)))` -/
def P17766776132857148439.Spec : Prop :=
  ∀ n, P17766776132857148439.a n = A080883 n

end A080883

/-! ## A080883.P14712582807865395892

`A171176(A135668(n+1))`
-/

namespace A080883.P14712582807865395892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171176 (A135668 (n + 1)).toNat

end

end A080883.P14712582807865395892

namespace A080883

/-- `A171176(A135668(n+1))` -/
def P14712582807865395892.Spec : Prop :=
  ∀ n, P14712582807865395892.a n = A080883 n

end A080883

/-! ## A080883.P16322477329826557277

`A080818(A000217(A048761(n+1))-n)`
-/

namespace A080883.P16322477329826557277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080818 (A000217 (A048761 (n + 1)).toNat - (n : ℤ)).toNat

end

end A080883.P16322477329826557277

namespace A080883

/-- `A080818(A000217(A048761(n+1))-n)` -/
def P16322477329826557277.Spec : Prop :=
  ∀ n, P16322477329826557277.a n = A080883 n

end A080883

/-!
# A080884: Sum of (0,1) versions of Thue-Morse word (A010060) and Fibonacci word (A003849).

The programs for A080884, the canonical program `A080884.P7272597157666030189` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080884 has offset 1).

The definition of A080884 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080884.P7384648177249380040

`2-char[xor(n, 2*n)]-Δ[floor((n+1)/ϕ)]`
-/

namespace A080884.P7384648177249380040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - (f2 (n + 1) - f2 n)

end

end A080884.P7384648177249380040

namespace A080884

/-- `2-char[xor(n, 2*n)]-Δ[floor((n+1)/ϕ)]` -/
def P7384648177249380040.Spec : Prop :=
  ∀ n, P7384648177249380040.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P10948635815471177432

`C(2-char[xor(n, 2*n)], Δ[floor(ϕ*(n+1))])`
-/

namespace A080884.P10948635815471177432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat (f2 (n + 1) - f2 n).toNat

end

end A080884.P10948635815471177432

namespace A080884

/-- `C(2-char[xor(n, 2*n)], Δ[floor(ϕ*(n+1))])` -/
def P10948635815471177432.Spec : Prop :=
  ∀ n, (P10948635815471177432.a n : ℤ) = A080884 (n + 1)

end A080884

/-! ## A080884.P16646520893677715109

`Δ[ceil((n+1)/ϕ²)]+1-char[xor(n, 2*n)]`
-/

namespace A080884.P16646520893677715109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio ^ 2⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A080884.P16646520893677715109

namespace A080884

/-- `Δ[ceil((n+1)/ϕ²)]+1-char[xor(n, 2*n)]` -/
def P16646520893677715109.Spec : Prop :=
  ∀ n, P16646520893677715109.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P12321724379839891206

`(2-char[xor(n, 2*n)])!-Δ[ceil((n+1)/ϕ)]`
-/

namespace A080884.P12321724379839891206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat : ℤ) - (f2 (n + 1) - f2 n)

end

end A080884.P12321724379839891206

namespace A080884

/-- `(2-char[xor(n, 2*n)])!-Δ[ceil((n+1)/ϕ)]` -/
def P12321724379839891206.Spec : Prop :=
  ∀ n, P12321724379839891206.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P6143463029090990337

`comp[xor(n, 2*n+1)]%2+1-Δ[floor((n+1)/ϕ)]`
-/

namespace A080884.P6143463029090990337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2 : ℕ) : ℤ) + (1 - (f2 (n + 1) - f2 n))

end

end A080884.P6143463029090990337

namespace A080884

/-- `comp[xor(n, 2*n+1)]%2+1-Δ[floor((n+1)/ϕ)]` -/
def P6143463029090990337.Spec : Prop :=
  ∀ n, P6143463029090990337.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P2860029724654264497

`char[xor(n+1, n+1+n)+1]+1-Δ[floor((n+1)/ϕ)]`
-/

namespace A080884.P2860029724654264497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (n + 1 + n) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (1 - (f2 (n + 1) - f2 n))

end

end A080884.P2860029724654264497

namespace A080884

/-- `char[xor(n+1, n+1+n)+1]+1-Δ[floor((n+1)/ϕ)]` -/
def P2860029724654264497.Spec : Prop :=
  ∀ n, P2860029724654264497.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P7144521245715597063

`comp[xor(n, 2*n+1)]+2-Δ[floor((ϕ-2+n)*(n+1))]`
-/

namespace A080884.P7144521245715597063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.goldenRatio - 2 + (n : ℝ)) * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + (2 - (f2 (n + 1) - f2 n))

end

end A080884.P7144521245715597063

namespace A080884

/-- `comp[xor(n, 2*n+1)]+2-Δ[floor((ϕ-2+n)*(n+1))]` -/
def P7144521245715597063.Spec : Prop :=
  ∀ n, P7144521245715597063.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P7272597157666030189

`A010060(n)+A003849(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080884

/-- `A010060(n)+A003849(n)` -/
def P7272597157666030189.Spec : Prop :=
  ∀ n, P7272597157666030189.a n = A080884 (n + 1)

theorem P7272597157666030189.correct : P7272597157666030189.Spec := by
  intro n
  simp only [A080884, Nat.add_sub_cancel]

end A080884

/-! ## A080884.P15759443657702513905

`A001285(n)-A005614(n)`
-/

namespace A080884.P15759443657702513905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n - A005614 n

end

end A080884.P15759443657702513905

namespace A080884

/-- `A001285(n)-A005614(n)` -/
def P15759443657702513905.Spec : Prop :=
  ∀ n, P15759443657702513905.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P16499291750251813780

`A003842(n)-A010059(n)`
-/

namespace A080884.P16499291750251813780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n - A010059 n

end

end A080884.P16499291750251813780

namespace A080884

/-- `A003842(n)-A010059(n)` -/
def P16499291750251813780.Spec : Prop :=
  ∀ n, P16499291750251813780.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P8701598338578763035

`A380960(n)-A161560(n+1)`
-/

namespace A080884.P8701598338578763035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380960 n - A161560 (n + 1)

end

end A080884.P8701598338578763035

namespace A080884

/-- `A380960(n)-A161560(n+1)` -/
def P8701598338578763035.Spec : Prop :=
  ∀ n, P8701598338578763035.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P4379918493556022312

`A254379(2*n)+A003849(n)`
-/

namespace A080884.P4379918493556022312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (2 * n) + A003849 n

end

end A080884.P4379918493556022312

namespace A080884

/-- `A254379(2*n)+A003849(n)` -/
def P4379918493556022312.Spec : Prop :=
  ∀ n, P4379918493556022312.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P5415895716316761744

`A316828(2*n)+A003849(n)`
-/

namespace A080884.P5415895716316761744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (2 * n) + A003849 n

end

end A080884.P5415895716316761744

namespace A080884

/-- `A316828(2*n)+A003849(n)` -/
def P5415895716316761744.Spec : Prop :=
  ∀ n, P5415895716316761744.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P14962222823966686976

`A080886(n+1)+A080885(n+1)`
-/

namespace A080884.P14962222823966686976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080886 (n + 1) + A080885 (n + 1)

end

end A080884.P14962222823966686976

namespace A080884

/-- `A080886(n+1)+A080885(n+1)` -/
def P14962222823966686976.Spec : Prop :=
  ∀ n, P14962222823966686976.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P12538940067424306270

`A287658(n+1)-A000069(n+1)`
-/

namespace A080884.P12538940067424306270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287658 (n + 1) - A000069 (n + 1)

end

end A080884.P12538940067424306270

namespace A080884

/-- `A287658(n+1)-A000069(n+1)` -/
def P12538940067424306270.Spec : Prop :=
  ∀ n, P12538940067424306270.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P17179246301037177287

`A140592(n+1)-A287659(n+1)`
-/

namespace A080884.P17179246301037177287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140592 (n + 1) - A287659 (n + 1)

end

end A080884.P17179246301037177287

namespace A080884

/-- `A140592(n+1)-A287659(n+1)` -/
def P17179246301037177287.Spec : Prop :=
  ∀ n, P17179246301037177287.a n = A080884 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17179246301037177287.correct : P17179246301037177287.Spec := by
  intro n
  simp only [A080884, Nat.add_sub_cancel, A080884.P17179246301037177287.a, A080884.P7272597157666030189.a, A003849, A003849.P15070805603138295355.a, A010060, A010060.P3080921269106500717.a, A140592, A140592.P9802847602468291615.a, A287659, A287659.P10046964900207517982.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A001969, A001969.P9139304774861292784.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A080884

/-! ## A080884.P10740230727245173645

`A188432(n+2)+A010060(n)`
-/

namespace A080884.P10740230727245173645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188432 (n + 2) + A010060 n

end

end A080884.P10740230727245173645

namespace A080884

/-- `A188432(n+2)+A010060(n)` -/
def P10740230727245173645.Spec : Prop :=
  ∀ n, P10740230727245173645.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P3551986466677561934

`A285954(n+2)-(A285954(n+1)+A005614(n))`
-/

namespace A080884.P3551986466677561934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285954 (n + 2) - (A285954 (n + 1) + A005614 n)

end

end A080884.P3551986466677561934

namespace A080884

/-- `A285954(n+2)-(A285954(n+1)+A005614(n))` -/
def P3551986466677561934.Spec : Prop :=
  ∀ n, P3551986466677561934.a n = A080884 (n + 1)

end A080884

/-! ## A080884.P2895235130849820909

`(A080886(n+1)+A010060(n))/A001468(n+1)`
-/

namespace A080884.P2895235130849820909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080886 (n + 1) + A010060 n : ℚ) / (A001468 (n + 1) : ℚ)

end

end A080884.P2895235130849820909

namespace A080884

/-- `(A080886(n+1)+A010060(n))/A001468(n+1)` -/
def P2895235130849820909.Spec : Prop :=
  ∀ n, P2895235130849820909.a n = (A080884 (n + 1) : ℚ)

end A080884

/-! ## A080884.P14174624995229445941

`char[comp[floor(ϕ*n)-1]]+char[xor(n, Δ[n²])]`
-/

namespace A080884.P14174624995229445941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋ - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f4 (n + 1) : ℤ) - (f4 n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f3 j = (n : ℤ) then 1 else 0)

end

end A080884.P14174624995229445941

namespace A080884

/-- `char[comp[floor(ϕ*n)-1]]+char[xor(n, Δ[n²])]` -/
def P14174624995229445941.Spec : Prop :=
  ∀ n, (P14174624995229445941.a n : ℤ) = A080884 (n + 1)

end A080884

/-!
# A080885: Boolean AND of (0,1) versions of Thue-Morse word (A010060) and Fibonacci word (A003849).

The programs for A080885, the canonical program `A080885.P16563174699111181845` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080885 has offset 1).

The definition of A080885 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080885.P11492064901703332255

`and(Δ[floor(ϕ*(n+1))], char[comp[xor(n, 2*n)]])`
-/

namespace A080885.P11492064901703332255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A080885.P11492064901703332255

namespace A080885

/-- `and(Δ[floor(ϕ*(n+1))], char[comp[xor(n, 2*n)]])` -/
def P11492064901703332255.Spec : Prop :=
  ∀ n, P11492064901703332255.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P12249506988805114859

`Δ[floor(ϕ*(n+1))]%(2-char[xor(n, 2*n)])`
-/

namespace A080885.P12249506988805114859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (2 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A080885.P12249506988805114859

namespace A080885

/-- `Δ[floor(ϕ*(n+1))]%(2-char[xor(n, 2*n)])` -/
def P12249506988805114859.Spec : Prop :=
  ∀ n, P12249506988805114859.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P15662838511052668272

`char[xor(n, 2*n+1)]*char[floor(n*ϕ²)-1]`
-/

namespace A080885.P15662838511052668272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A080885.P15662838511052668272

namespace A080885

/-- `char[xor(n, 2*n+1)]*char[floor(n*ϕ²)-1]` -/
def P15662838511052668272.Spec : Prop :=
  ∀ n, (P15662838511052668272.a n : ℤ) = A080885 (n + 1)

end A080885

/-! ## A080885.P9915155052912189798

`(1-char[xor(n, 2*n)])*char[floor(n*ϕ²)-1]`
-/

namespace A080885.P9915155052912189798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A080885.P9915155052912189798

namespace A080885

/-- `(1-char[xor(n, 2*n)])*char[floor(n*ϕ²)-1]` -/
def P9915155052912189798.Spec : Prop :=
  ∀ n, P9915155052912189798.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P3228298152368922896

`(1-Δ[floor((n+1)/ϕ)])*(1-char[xor(n, 2*n)])`
-/

namespace A080885.P3228298152368922896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (f1 (n + 1) - f1 n)) * (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A080885.P3228298152368922896

namespace A080885

/-- `(1-Δ[floor((n+1)/ϕ)])*(1-char[xor(n, 2*n)])` -/
def P3228298152368922896.Spec : Prop :=
  ∀ n, P3228298152368922896.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P1576886504575065905

`comp[xor(n, 2*n+1)]%(2-Δ[floor((n+1)/ϕ)])`
-/

namespace A080885.P1576886504575065905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (2 - (f2 (n + 1) - f2 n))

end

end A080885.P1576886504575065905

namespace A080885

/-- `comp[xor(n, 2*n+1)]%(2-Δ[floor((n+1)/ϕ)])` -/
def P1576886504575065905.Spec : Prop :=
  ∀ n, P1576886504575065905.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P16563174699111181845

`C(A080884(n+1), 2)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A080885

/-- `C(A080884(n+1), 2)` -/
def P16563174699111181845.Spec : Prop :=
  ∀ n, (P16563174699111181845.a n : ℤ) = A080885 (n + 1)

theorem P16563174699111181845.correct : P16563174699111181845.Spec := by
  intro n
  simp only [A080885, Nat.add_sub_cancel]

end A080885

/-! ## A080885.P10213596392907259176

`A003849(A102392(n))`
-/

namespace A080885.P10213596392907259176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A102392 n).toNat

end

end A080885.P10213596392907259176

namespace A080885

/-- `A003849(A102392(n))` -/
def P10213596392907259176.Spec : Prop :=
  ∀ n, P10213596392907259176.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P13140819922351361381

`A010060(n*A003849(n))`
-/

namespace A080885.P13140819922351361381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 ((n : ℤ) * A003849 n).toNat

end

end A080885.P13140819922351361381

namespace A080885

/-- `A010060(n*A003849(n))` -/
def P13140819922351361381.Spec : Prop :=
  ∀ n, P13140819922351361381.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P8291823502653055597

`A010060(n)*A316825(n)`
-/

namespace A080885.P8291823502653055597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n * A316825 n

end

end A080885.P8291823502653055597

namespace A080885

/-- `A010060(n)*A316825(n)` -/
def P8291823502653055597.Spec : Prop :=
  ∀ n, P8291823502653055597.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P11909429936086638060

`A000120(n)%A003842(n)`
-/

namespace A080885.P11909429936086638060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) (A003842 n)

end

end A080885.P11909429936086638060

namespace A080885

/-- `A000120(n)%A003842(n)` -/
def P11909429936086638060.Spec : Prop :=
  ∀ n, P11909429936086638060.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P13047432058341031962

`A003714(n)%A001285(n)`
-/

namespace A080885.P13047432058341031962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003714 n) (A001285 n)

end

end A080885.P13047432058341031962

namespace A080885

/-- `A003714(n)%A001285(n)` -/
def P13047432058341031962.Spec : Prop :=
  ∀ n, P13047432058341031962.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P11823553882061072452

`A005187(n)%A003842(n)`
-/

namespace A080885.P11823553882061072452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005187 n) (A003842 n)

end

end A080885.P11823553882061072452

namespace A080885

/-- `A005187(n)%A003842(n)` -/
def P11823553882061072452.Spec : Prop :=
  ∀ n, P11823553882061072452.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P13855028773465803428

`A006068(n)%A003842(n)`
-/

namespace A080885.P13855028773465803428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006068 n) (A003842 n)

end

end A080885.P13855028773465803428

namespace A080885

/-- `A006068(n)%A003842(n)` -/
def P13855028773465803428.Spec : Prop :=
  ∀ n, P13855028773465803428.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P14673758676027286148

`A014417(n)%A001285(n)`
-/

namespace A080885.P14673758676027286148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014417 n) (A001285 n)

end

end A080885.P14673758676027286148

namespace A080885

/-- `A014417(n)%A001285(n)` -/
def P14673758676027286148.Spec : Prop :=
  ∀ n, P14673758676027286148.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P14914926007640080884

`A014675(n)%A001285(n)`
-/

namespace A080885.P14914926007640080884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014675 n) (A001285 n)

end

end A080885.P14914926007640080884

namespace A080885

/-- `A014675(n)%A001285(n)` -/
def P14914926007640080884.Spec : Prop :=
  ∀ n, P14914926007640080884.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P6907219140138970598

`A033042(n)%A003842(n)`
-/

namespace A080885.P6907219140138970598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033042 n) (A003842 n)

end

end A080885.P6907219140138970598

namespace A080885

/-- `A033042(n)%A003842(n)` -/
def P6907219140138970598.Spec : Prop :=
  ∀ n, P6907219140138970598.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P7568878359038474488

`A033046(n)%A003842(n)`
-/

namespace A080885.P7568878359038474488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033046 n) (A003842 n)

end

end A080885.P7568878359038474488

namespace A080885

/-- `A033046(n)%A003842(n)` -/
def P7568878359038474488.Spec : Prop :=
  ∀ n, P7568878359038474488.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P5971811090013582119

`A033047(n)%A003842(n)`
-/

namespace A080885.P5971811090013582119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033047 n) (A003842 n)

end

end A080885.P5971811090013582119

namespace A080885

/-- `A033047(n)%A003842(n)` -/
def P5971811090013582119.Spec : Prop :=
  ∀ n, P5971811090013582119.a n = A080885 (n + 1)

end A080885

/-! ## A080885.P7459322326393626608

`A033049(n)%A003842(n)`
-/

namespace A080885.P7459322326393626608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033049 n) (A003842 n)

end

end A080885.P7459322326393626608

namespace A080885

/-- `A033049(n)%A003842(n)` -/
def P7459322326393626608.Spec : Prop :=
  ∀ n, P7459322326393626608.a n = A080885 (n + 1)

end A080885

/-!
# A080886: Boolean OR of (0,1) versions of Thue-Morse word (A010060) and Fibonacci word (A003849).

The programs for A080886, the canonical program `A080886.P17709455679324199152` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080886 has offset 1).

The definition of A080886 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080886.P4880041249204559872

`C(1-char[xor(n, 2*n)], Δ[floor((n+1)/ϕ)])`
-/

namespace A080886.P4880041249204559872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat (f2 (n + 1) - f2 n).toNat

end

end A080886.P4880041249204559872

namespace A080886

/-- `C(1-char[xor(n, 2*n)], Δ[floor((n+1)/ϕ)])` -/
def P4880041249204559872.Spec : Prop :=
  ∀ n, (P4880041249204559872.a n : ℤ) = A080886 (n + 1)

end A080886

/-! ## A080886.P17548080598644590083

`(1-char[xor(n, 2*n)])^(Δ[floor(ϕ*(n+1))]-1)`
-/

namespace A080886.P17548080598644590083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℚ) ^ (f2 (n + 1) - f2 n - 1 : ℤ)

end

end A080886.P17548080598644590083

namespace A080886

/-- `(1-char[xor(n, 2*n)])^(Δ[floor(ϕ*(n+1))]-1)` -/
def P17548080598644590083.Spec : Prop :=
  ∀ n, P17548080598644590083.a n = (A080886 (n + 1) : ℚ)

end A080886

/-! ## A080886.P8565726582010534980

`(2-Δ[floor((n+1)/ϕ)]-char[xor(n, 2*n)])²%3`
-/

namespace A080886.P8565726582010534980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((2 - (f1 (n + 1) - f1 n) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2) 3

end

end A080886.P8565726582010534980

namespace A080886

/-- `(2-Δ[floor((n+1)/ϕ)]-char[xor(n, 2*n)])²%3` -/
def P8565726582010534980.Spec : Prop :=
  ∀ n, P8565726582010534980.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P499360347735988469

`log2(lcm(2-Δ[floor((n+1)/ϕ)], 2-char[xor(n, 2*n)]))`
-/

namespace A080886.P499360347735988469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.lcm (2 - (f1 (n + 1) - f1 n)) (2 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)) : ℝ)

end

end A080886.P499360347735988469

namespace A080886

/-- `log2(lcm(2-Δ[floor((n+1)/ϕ)], 2-char[xor(n, 2*n)]))` -/
def P499360347735988469.Spec : Prop :=
  ∀ n, P499360347735988469.a n = (A080886 (n + 1) : ℝ)

end A080886

/-! ## A080886.P14156991605985152103

`C(1-char[xor(n, 2*n)], 3%Δ[floor(ϕ*(n+1))])²`
-/

namespace A080886.P14156991605985152103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat (Int.tmod 3 (f2 (n + 1) - f2 n)).toNat ^ 2

end

end A080886.P14156991605985152103

namespace A080886

/-- `C(1-char[xor(n, 2*n)], 3%Δ[floor(ϕ*(n+1))])²` -/
def P14156991605985152103.Spec : Prop :=
  ∀ n, (P14156991605985152103.a n : ℤ) = A080886 (n + 1)

end A080886

/-! ## A080886.P17709455679324199152

`floor(sqrt(A080884(n+1)))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A080886

/-- `floor(sqrt(A080884(n+1)))` -/
def P17709455679324199152.Spec : Prop :=
  ∀ n, P17709455679324199152.a n = A080886 (n + 1)

theorem P17709455679324199152.correct : P17709455679324199152.Spec := by
  intro n
  simp only [A080886, Nat.add_sub_cancel]

end A080886

/-! ## A080886.P241598544143269333

`A254377(A287658(n+1))`
-/

namespace A080886.P241598544143269333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A287658 (n + 1)).toNat

end

end A080886.P241598544143269333

namespace A080886

/-- `A254377(A287658(n+1))` -/
def P241598544143269333.Spec : Prop :=
  ∀ n, P241598544143269333.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P5894869259888562942

`max(A003849(n), A010060(n))`
-/

namespace A080886.P5894869259888562942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A003849 n) (A010060 n)

end

end A080886.P5894869259888562942

namespace A080886

/-- `max(A003849(n), A010060(n))` -/
def P5894869259888562942.Spec : Prop :=
  ∀ n, P5894869259888562942.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P15726370799649585671

`1-A005614(n)*A010059(n)`
-/

namespace A080886.P15726370799649585671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A005614 n * A010059 n

end

end A080886.P15726370799649585671

namespace A080886

/-- `1-A005614(n)*A010059(n)` -/
def P15726370799649585671.Spec : Prop :=
  ∀ n, P15726370799649585671.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P3246505671742303738

`A000045(a(A080884(n+1)))` with `a(0)=0, a(1)=1`
-/

namespace A080886.P3246505671742303738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000045 (a (A080884 (n + 1)).toNat).toNat

end

end A080886.P3246505671742303738

namespace A080886

/-- `A000045(a(A080884(n+1)))` -/
def P3246505671742303738.Spec : Prop :=
  ∀ n, P3246505671742303738.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P11569757172916724468

`A080887(n+1)+A080885(n+1)`
-/

namespace A080886.P11569757172916724468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080887 (n + 1) + A080885 (n + 1)

end

end A080886.P11569757172916724468

namespace A080886

/-- `A080887(n+1)+A080885(n+1)` -/
def P11569757172916724468.Spec : Prop :=
  ∀ n, P11569757172916724468.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P4140885967203085111

`A080884(n+1)-A080885(n+1)`
-/

namespace A080886.P4140885967203085111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080884 (n + 1) - A080885 (n + 1)

end

end A080886.P4140885967203085111

namespace A080886

/-- `A080884(n+1)-A080885(n+1)` -/
def P4140885967203085111.Spec : Prop :=
  ∀ n, P4140885967203085111.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P4243500811886453692

`A003849(n)+A010060(n)-A080885(n+1)`
-/

namespace A080886.P4243500811886453692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 n + (A010060 n - A080885 (n + 1))

end

end A080886.P4243500811886453692

namespace A080886

/-- `A003849(n)+A010060(n)-A080885(n+1)` -/
def P4243500811886453692.Spec : Prop :=
  ∀ n, P4243500811886453692.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P6174473900413027634

`A080887(n+1)+A010060(n*A003849(n))`
-/

namespace A080886.P6174473900413027634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080887 (n + 1) + A010060 ((n : ℤ) * A003849 n).toNat

end

end A080886.P6174473900413027634

namespace A080886

/-- `A080887(n+1)+A010060(n*A003849(n))` -/
def P6174473900413027634.Spec : Prop :=
  ∀ n, P6174473900413027634.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P5484851846422576859

`A010060(n)+A080887(n+1)*A316342(n)`
-/

namespace A080886.P5484851846422576859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n + A080887 (n + 1) * A316342 n

end

end A080886.P5484851846422576859

namespace A080886

/-- `A010060(n)+A080887(n+1)*A316342(n)` -/
def P5484851846422576859.Spec : Prop :=
  ∀ n, P5484851846422576859.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P6457964776978886375

`A080884(n+1)-A010060(n*A003849(n))`
-/

namespace A080886.P6457964776978886375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080884 (n + 1) - A010060 ((n : ℤ) * A003849 n).toNat

end

end A080886.P6457964776978886375

namespace A080886

/-- `A080884(n+1)-A010060(n*A003849(n))` -/
def P6457964776978886375.Spec : Prop :=
  ∀ n, P6457964776978886375.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P17965905541226476618

`A001468(n+1)*A080884(n+1)-A010060(n)`
-/

namespace A080886.P17965905541226476618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (n + 1) * A080884 (n + 1) - A010060 n

end

end A080886.P17965905541226476618

namespace A080886

/-- `A001468(n+1)*A080884(n+1)-A010060(n)` -/
def P17965905541226476618.Spec : Prop :=
  ∀ n, P17965905541226476618.a n = A080886 (n + 1)

end A080886

/-! ## A080886.P9035601809561458719

`(A080887(n+1)+A010060(n))/A001468(n+1)`
-/

namespace A080886.P9035601809561458719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080887 (n + 1) + A010060 n : ℚ) / (A001468 (n + 1) : ℚ)

end

end A080886.P9035601809561458719

namespace A080886

/-- `(A080887(n+1)+A010060(n))/A001468(n+1)` -/
def P9035601809561458719.Spec : Prop :=
  ∀ n, P9035601809561458719.a n = (A080886 (n + 1) : ℚ)

end A080886

/-! ## A080886.P8782863609669882764

`or(char[comp[floor(ϕ*n)-1]], char[xor(n, Δ[n²])])`
-/

namespace A080886.P8782863609669882764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋ - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f4 (n + 1) : ℤ) - (f4 n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = n then 1 else 0) (if ∃ j, f3 j = (n : ℤ) then 1 else 0)

end

end A080886.P8782863609669882764

namespace A080886

/-- `or(char[comp[floor(ϕ*n)-1]], char[xor(n, Δ[n²])])` -/
def P8782863609669882764.Spec : Prop :=
  ∀ n, (P8782863609669882764.a n : ℤ) = A080886 (n + 1)

end A080886

/-! ## A080886.P6160282642854454519

`1-A285949(A287802(2*n+1))`
-/

namespace A080886.P6160282642854454519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A285949 (A287802 (2 * n + 1)).toNat

end

end A080886.P6160282642854454519

namespace A080886

/-- `1-A285949(A287802(2*n+1))` -/
def P6160282642854454519.Spec : Prop :=
  ∀ n, P6160282642854454519.a n = A080886 (n + 1)

end A080886

/-!
# A080887: Boolean XOR of (0,1) versions of Thue-Morse word (A010060) and Fibonacci word (A003849).

The programs for A080887, the canonical program `A080887.P5959729836914886980` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080887 has offset 1).

The definition of A080887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080887.P7902775747671480986

`xor(Δ[floor((n+1)/ϕ)], char[xor(n, 2*n)])`
-/

namespace A080887.P7902775747671480986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A080887.P7902775747671480986

namespace A080887

/-- `xor(Δ[floor((n+1)/ϕ)], char[xor(n, 2*n)])` -/
def P7902775747671480986.Spec : Prop :=
  ∀ n, P7902775747671480986.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P11948427328579238864

`(Δ[ceil((n+1)/ϕ)]-char[xor(n, 2*n)])²`
-/

namespace A080887.P11948427328579238864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A080887.P11948427328579238864

namespace A080887

/-- `(Δ[ceil((n+1)/ϕ)]-char[xor(n, 2*n)])²` -/
def P11948427328579238864.Spec : Prop :=
  ∀ n, P11948427328579238864.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P12570964258882545857

`(comp[xor(n, 2*n+1)]+Δ[floor(ϕ*(n+1))])%2`
-/

namespace A080887.P12570964258882545857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + (f2 (n + 1) - f2 n)) 2

end

end A080887.P12570964258882545857

namespace A080887

/-- `(comp[xor(n, 2*n+1)]+Δ[floor(ϕ*(n+1))])%2` -/
def P12570964258882545857.Spec : Prop :=
  ∀ n, P12570964258882545857.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P6299658996020042339

`(char[xor(n, 2*n+1)]-char[floor(n*ϕ²)-1])²`
-/

namespace A080887.P6299658996020042339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A080887.P6299658996020042339

namespace A080887

/-- `(char[xor(n, 2*n+1)]-char[floor(n*ϕ²)-1])²` -/
def P6299658996020042339.Spec : Prop :=
  ∀ n, P6299658996020042339.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P14659530020903126711

`(1-char[xor(n, 2*n)]-char[floor(n*ϕ²)-1])²`
-/

namespace A080887.P14659530020903126711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋ - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A080887.P14659530020903126711

namespace A080887

/-- `(1-char[xor(n, 2*n)]-char[floor(n*ϕ²)-1])²` -/
def P14659530020903126711.Spec : Prop :=
  ∀ n, P14659530020903126711.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P6831022058117563911

`(char[ceil(n*ϕ²)-2]-(1-char[xor(n, 2*n)]))²`
-/

namespace A080887.P6831022058117563911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * Real.goldenRatio ^ 2⌉ - 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))) ^ 2

end

end A080887.P6831022058117563911

namespace A080887

/-- `(char[ceil(n*ϕ²)-2]-(1-char[xor(n, 2*n)]))²` -/
def P6831022058117563911.Spec : Prop :=
  ∀ n, P6831022058117563911.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P5029233418608226127

`((8*n+1)*(8*n+3)*(8*n+5)*(8*n+7))%(char[xor(n, 2*n)]+Δ[floor(ϕ*(n+1))])`
-/

namespace A080887.P5029233418608226127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((8 * n + 1) * ((8 * n + 3) * ((8 * n + 5) * (8 * n + 7))) : ℤ) (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n))

end

end A080887.P5029233418608226127

namespace A080887

/-- `((8*n+1)*(8*n+3)*(8*n+5)*(8*n+7))%(char[xor(n, 2*n)]+Δ[floor(ϕ*(n+1))])` -/
def P5029233418608226127.Spec : Prop :=
  ∀ n, P5029233418608226127.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P5959729836914886980

`A080884(n+1)%2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A080887

/-- `A080884(n+1)%2` -/
def P5959729836914886980.Spec : Prop :=
  ∀ n, P5959729836914886980.a n = A080887 (n + 1)

theorem P5959729836914886980.correct : P5959729836914886980.Spec := by
  intro n
  simp only [A080887, Nat.add_sub_cancel]

end A080887

/-! ## A080887.P16555554770017863399

`A010060(xor(n, A003849(n)))`
-/

namespace A080887.P16555554770017863399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Int.xor (n : ℤ) (A003849 n)).toNat

end

end A080887.P16555554770017863399

namespace A080887

/-- `A010060(xor(n, A003849(n)))` -/
def P16555554770017863399.Spec : Prop :=
  ∀ n, P16555554770017863399.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P98053407540126748

`A010059(xor(n, A005614(n)))`
-/

namespace A080887.P98053407540126748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (Int.xor (n : ℤ) (A005614 n)).toNat

end

end A080887.P98053407540126748

namespace A080887

/-- `A010059(xor(n, A005614(n)))` -/
def P98053407540126748.Spec : Prop :=
  ∀ n, P98053407540126748.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P2554375437605952270

`and(A000328(n), A080884(n+1))`
-/

namespace A080887.P2554375437605952270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000328 n) (A080884 (n + 1))

end

end A080887.P2554375437605952270

namespace A080887

/-- `and(A000328(n), A080884(n+1))` -/
def P2554375437605952270.Spec : Prop :=
  ∀ n, P2554375437605952270.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P6310484203363423656

`and(A001513(n), A080884(n+1))`
-/

namespace A080887.P6310484203363423656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001513 n) (A080884 (n + 1))

end

end A080887.P6310484203363423656

namespace A080887

/-- `and(A001513(n), A080884(n+1))` -/
def P6310484203363423656.Spec : Prop :=
  ∀ n, P6310484203363423656.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P3390698593392327043

`and(A001535(n), A080884(n+1))`
-/

namespace A080887.P3390698593392327043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A080884 (n + 1))

end

end A080887.P3390698593392327043

namespace A080887

/-- `and(A001535(n), A080884(n+1))` -/
def P3390698593392327043.Spec : Prop :=
  ∀ n, P3390698593392327043.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P10880460488969083643

`and(A001546(n), A080884(n+1))`
-/

namespace A080887.P10880460488969083643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A080884 (n + 1))

end

end A080887.P10880460488969083643

namespace A080887

/-- `and(A001546(n), A080884(n+1))` -/
def P10880460488969083643.Spec : Prop :=
  ∀ n, P10880460488969083643.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P2243074511451535066

`and(A001844(n), A080884(n+1))`
-/

namespace A080887.P2243074511451535066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A080884 (n + 1))

end

end A080887.P2243074511451535066

namespace A080887

/-- `and(A001844(n), A080884(n+1))` -/
def P2243074511451535066.Spec : Prop :=
  ∀ n, P2243074511451535066.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P9480486080203765291

`and(A001846(n), A080884(n+1))`
-/

namespace A080887.P9480486080203765291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001846 n) (A080884 (n + 1))

end

end A080887.P9480486080203765291

namespace A080887

/-- `and(A001846(n), A080884(n+1))` -/
def P9480486080203765291.Spec : Prop :=
  ∀ n, P9480486080203765291.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P14643551381733691103

`and(A001848(n), A080884(n+1))`
-/

namespace A080887.P14643551381733691103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001848 n) (A080884 (n + 1))

end

end A080887.P14643551381733691103

namespace A080887

/-- `and(A001848(n), A080884(n+1))` -/
def P14643551381733691103.Spec : Prop :=
  ∀ n, P14643551381733691103.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P14445358707009357776

`and(A003185(n), A080884(n+1))`
-/

namespace A080887.P14445358707009357776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003185 n) (A080884 (n + 1))

end

end A080887.P14445358707009357776

namespace A080887

/-- `and(A003185(n), A080884(n+1))` -/
def P14445358707009357776.Spec : Prop :=
  ∀ n, P14445358707009357776.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P15697720513919662013

`and(A004768(n), A080884(n+1))`
-/

namespace A080887.P15697720513919662013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004768 n) (A080884 (n + 1))

end

end A080887.P15697720513919662013

namespace A080887

/-- `and(A004768(n), A080884(n+1))` -/
def P15697720513919662013.Spec : Prop :=
  ∀ n, P15697720513919662013.a n = A080887 (n + 1)

end A080887

/-! ## A080887.P10685598372537118815

`and(A007204(n), A080884(n+1))`
-/

namespace A080887.P10685598372537118815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007204 n) (A080884 (n + 1))

end

end A080887.P10685598372537118815

namespace A080887

/-- `and(A007204(n), A080884(n+1))` -/
def P10685598372537118815.Spec : Prop :=
  ∀ n, P10685598372537118815.a n = A080887 (n + 1)

end A080887

/-!
# A080888: Number of compositions into Fibonacci numbers (1 counted as two distinct Fibonacci numbers).

The programs for A080888, there is no canonical definition to state claims against.
-/

/-! ## A080888.P16456809867328285430

`A003153(a(n-1))+a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A080888.P16456809867328285430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  A003153 (a (n - 1)).toNat + a (n - 3)

end

end A080888.P16456809867328285430

/-! ## A080888.P4965630410556816233

`A088462(A290616(n))`
-/

namespace A080888.P4965630410556816233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088462 (A290616 n).toNat

end

end A080888.P4965630410556816233

/-! ## A080888.P11538825469424300950

`A057367(7*a(n-1)+1)` with `a(0)=1`
-/

namespace A080888.P11538825469424300950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057367 (7 * a (n - 1) + 1).toNat

end

end A080888.P11538825469424300950

/-!
# A080889: Expansion of 1/Sum_{k>=0} (-x)^Fibonacci(k).

The programs for A080889, there is no canonical definition to state claims against.
-/

/-! ## A080889.P6954152790215874884

`A005041(A149812(n))`
-/

namespace A080889.P6954152790215874884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A149812 n).toNat

end

end A080889.P6954152790215874884

/-! ## A080889.P2441997001887406645

`∑[A003056(A356698(n))]`
-/

namespace A080889.P2441997001887406645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A356698 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080889.P2441997001887406645

/-! ## A080889.P10594638429531114584

`∑[A003056(A159769(n+1))]`
-/

namespace A080889.P10594638429531114584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A159769 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080889.P10594638429531114584

/-! ## A080889.P15166197779751333416

`∑[A003056(A159770(n+1))]`
-/

namespace A080889.P15166197779751333416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A159770 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080889.P15166197779751333416

/-! ## A080889.P13418255704700404481

`A359536(A017992(n+1))`
-/

namespace A080889.P13418255704700404481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359536 (A017992 (n + 1)).toNat

end

end A080889.P13418255704700404481

/-!
# A080890: Continued-fraction expansion of Komornik-Loreti constant.

The programs for A080890, there is no canonical definition to state claims against.
-/

/-! ## A080890.P189183481539552832

`A208184(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1, a(4)=2, a(5)=3`
-/

namespace A080890.P189183481539552832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 1, 2, 3] fun n a =>
  A208184 (a (n - 1)).toNat

end

end A080890.P189183481539552832

/-! ## A080890.P16237859147109353384

`A071322(6*A213095(n))`
-/

namespace A080890.P16237859147109353384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071322 (6 * A213095 n).toNat

end

end A080890.P16237859147109353384

/-!
# A080891: Period 5: repeat [0, 1, -1, -1, 1].

The programs for A080891, the canonical program `A080891.P13194012659492260228` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080891 has offset 0).

The definition of A080891 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080891.P13194012659492260228

`(n²+1)%5-1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080891

/-- `(n²+1)%5-1` -/
def P13194012659492260228.Spec : Prop :=
  ∀ n, P13194012659492260228.a n = A080891 n

theorem P13194012659492260228.correct : P13194012659492260228.Spec := by
  intro n
  simp only [A080891]

end A080891

/-!
# A080893: Expansion of e.g.f. exp(x*C(x)) = exp((1-sqrt(1-4*x))/2), where C(x) is the g.f. of the Catalan numbers A000108.

The programs for A080893, there is no canonical definition to state claims against.
-/

/-! ## A080893.P14316183130044958273

`A316773(∑[n])`
-/

namespace A080893.P14316183130044958273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316773 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080893.P14316183130044958273

/-! ## A080893.P14183106081747843660

`A001517(row(C(n, 2)))`
-/

namespace A080893.P14183106081747843660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001517 (SequenceMachineLib.triRow (Nat.choose n 2))

end

end A080893.P14183106081747843660

/-! ## A080893.P14715124966227407923

`A113873(A296515(n+1))`
-/

namespace A080893.P14715124966227407923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 (A296515 (n + 1)).toNat

end

end A080893.P14715124966227407923

/-! ## A080893.P5121878452888181678

`A006258(A002061(n))`
-/

namespace A080893.P5121878452888181678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006258 (A002061 n).toNat

end

end A080893.P5121878452888181678

/-! ## A080893.P1122150823445607122

`A143409((n-1)*2*n)`
-/

namespace A080893.P1122150823445607122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143409 (((n : ℤ) - 1) * (2 * n : ℤ)).toNat

end

end A080893.P1122150823445607122

/-!
# A080894: Expansion of the exponential series exp( x M(x) ) = exp( (1-sqrt(1-2x-3x^2))/(2x) ), where M(x) is the ordinary generating series of the Motzkin numbers A001006.

The programs for A080894, there is no canonical definition to state claims against.
-/

/-! ## A080894.P14439758264597783789

`A004273(A304403(n))`
-/

namespace A080894.P14439758264597783789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A304403 n).toNat

end

end A080894.P14439758264597783789

/-! ## A080894.P15924516076980795979

`A004396(A201996(n)+1)`
-/

namespace A080894.P15924516076980795979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A201996 n + 1).toNat

end

end A080894.P15924516076980795979

/-!
# A080895: Expansion of the exponential series exp( x R(x) ) = exp((1 + x - sqrt(1 - 2 x - 3x^2))/(2(1 + x))), where R(x) is the ordinary generating series of the Riordan numbers A005043.

The programs for A080895, there is no canonical definition to state claims against.
-/

/-! ## A080895.P6053678673850740394

`A215907(A036727(n))`
-/

namespace A080895.P6053678673850740394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215907 (A036727 n).toNat

end

end A080895.P6053678673850740394

/-! ## A080895.P10896041625376587650

`A365043(A322630(n!+1))`
-/

namespace A080895.P10896041625376587650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365043 (A322630 (Nat.factorial n + 1)).toNat

end

end A080895.P10896041625376587650

/-!
# A080896: Expansion of the exponential series exp( x * T(x) ) = exp( x / sqrt(1 - 2*x - 3*x^2) ), where T(x) is the ordinary generating series of the central trinomial coefficients (A002426).

The programs for A080896, there is no canonical definition to state claims against.
-/

/-! ## A080896.P8074986297257097781

`n*A194161(A141628(n))+1`
-/

namespace A080896.P8074986297257097781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A194161 (A141628 n).toNat + 1

end

end A080896.P8074986297257097781

/-! ## A080896.P10740105158947976944

`or(A008619(A081474(n)), A103185(n))`
-/

namespace A080896.P10740105158947976944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008619 (A081474 n).toNat) (A103185 n)

end

end A080896.P10740105158947976944

/-!
# A080897: Nonnegative integers written in "base American money" - the places, from the right, are pennies, nickels, dimes, quarters, 50-cent pieces, dollars, 2 dollars, 5 dollars, 10 dollars, 20 dollars, 50 dollars, 100 dollars, ...

The programs for A080897, there is no canonical definition to state claims against.
-/

/-! ## A080897.P2444995602672711302

`A055644(eq[A055643(n), A167831(n)])`
-/

namespace A080897.P2444995602672711302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055643 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167831 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055644 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A080897.P2444995602672711302

/-! ## A080897.P9759676947863829539

`eq[A273005(n), A283365(n)]`
-/

namespace A080897.P9759676947863829539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273005 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283365 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080897.P9759676947863829539

/-!
# A080898: a(1)=2; for n>1, a(n+1) = least prime > a(n) and congruent to a prime modulo prime successor of a(n).

The programs for A080898, there is no canonical definition to state claims against.
-/

/-! ## A080898.P16908029638370842297

`A204894(A003961(a(n-1)))` with `a(0)=2`
-/

namespace A080898.P16908029638370842297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A204894 (A003961 (a (n - 1)).toNat).toNat

end

end A080898.P16908029638370842297

/-! ## A080898.P2031743383725486440

`A020484(A165712(a(n-1)))` with `a(0)=2, a(1)=5`
-/

namespace A080898.P2031743383725486440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  A020484 (A165712 (a (n - 1)).toNat).toNat

end

end A080898.P2031743383725486440

/-!
# A080899: Primes p(k) such that every composite number between p(k) and p(k+1) has exactly three distinct prime factors.

The programs for A080899, there is no canonical definition to state claims against.
-/

/-! ## A080899.P14017455046672111388

`∩[A087693(n), A160556(n+1)]`
-/

namespace A080899.P14017455046672111388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087693 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160556 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080899.P14017455046672111388

/-! ## A080899.P15758009352251120668

`∩[A098392(n+1), A343478(n+1)]`
-/

namespace A080899.P15758009352251120668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080899.P15758009352251120668

/-! ## A080899.P9685884753979782227

`eq[A085308(n+1), A239735(n+1)]`
-/

namespace A080899.P9685884753979782227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239735 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080899.P9685884753979782227

