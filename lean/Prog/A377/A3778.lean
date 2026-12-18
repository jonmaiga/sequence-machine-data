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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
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
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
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
import Seq.Opaque.C009
import Seq.Opaque.C010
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A377802: Triangle read by rows: T(n, k) = (2 * (n+1)^2 + 7 - (-1)^n) / 8 - k.

The programs for A377802, the canonical program `A377802.P5581439124686939120` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377802 has offset 1).

The definition of A377802 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377802.P5581439124686939120

`(2*(row(n)+2)²+7-(-1)^(row(n)+1))/8-(col(n)+1)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377802

/-- `(2*(row(n)+2)²+7-(-1)^(row(n)+1))/8-(col(n)+1)` -/
def P5581439124686939120.Spec : Prop :=
  ∀ n, P5581439124686939120.a n = (A377802 (n + 1) : ℚ)

end A377802

/-! ## A377802.P18366441857844988138

`ceil(3*(∑[char[∑[n]]]/2)²)-n`
-/

namespace A377802.P18366441857844988138
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2) ^ 2⌉ - (n : ℤ)

end

end A377802.P18366441857844988138

namespace A377802

/-- `ceil(3*(∑[char[∑[n]]]/2)²)-n` -/
def P18366441857844988138.Spec : Prop :=
  ∀ n, P18366441857844988138.a n = A377802 (n + 1)

end A377802

/-! ## A377802.P6134649801115424013

`round(A109857(1+n)/2)`
-/

namespace A377802.P6134649801115424013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A109857 (1 + n) : ℚ) / 2)

end

end A377802.P6134649801115424013

namespace A377802

/-- `round(A109857(1+n)/2)` -/
def P6134649801115424013.Spec : Prop :=
  ∀ n, P6134649801115424013.a n = A377802 (n + 1)

end A377802

/-! ## A377802.P3292574471831616471

`ceil((A074147(n+1)+2*A114327(n))/2)`
-/

namespace A377802.P3292574471831616471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A074147 (n + 1) + 2 * A114327 n : ℚ) / 2⌉

end

end A377802.P3292574471831616471

namespace A377802

/-- `ceil((A074147(n+1)+2*A114327(n))/2)` -/
def P3292574471831616471.Spec : Prop :=
  ∀ n, P3292574471831616471.a n = A377802 (n + 1)

end A377802

/-! ## A377802.P13248554905493194677

`A065033(A109857(n+1))`
-/

namespace A377802.P13248554905493194677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A109857 (n + 1)).toNat

end

end A377802.P13248554905493194677

namespace A377802

/-- `A065033(A109857(n+1))` -/
def P13248554905493194677.Spec : Prop :=
  ∀ n, P13248554905493194677.a n = A377802 (n + 1)

end A377802

/-! ## A377802.P4788280790193760056

`A004526(A109857(n+1)+1)`
-/

namespace A377802.P4788280790193760056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A109857 (n + 1) + 1).toNat

end

end A377802.P4788280790193760056

namespace A377802

/-- `A004526(A109857(n+1)+1)` -/
def P4788280790193760056.Spec : Prop :=
  ∀ n, P4788280790193760056.a n = A377802 (n + 1)

end A377802

/-!
# A377803: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - log(1-3*x) / 3) ).

The programs for A377803, there is no canonical definition to state claims against.
-/

/-! ## A377803.P10483764484316409233

`A298863(n!²)`
-/

namespace A377803.P10483764484316409233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298863 (Nat.factorial n ^ 2)

end

end A377803.P10483764484316409233

/-!
# A377809: k*(k+3)/2 appears k times.

The programs for A377809, the canonical program `A377809.P6328072400551004124` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377809 has offset 1).

The definition of A377809 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377809.P14782192589174527344

`A000096(row(n)+1)`
-/

namespace A377809.P14782192589174527344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (SequenceMachineLib.triRow n + 1)

end

end A377809.P14782192589174527344

namespace A377809

/-- `A000096(row(n)+1)` -/
def P14782192589174527344.Spec : Prop :=
  ∀ n, P14782192589174527344.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P6328072400551004124

`A002024(n+1)*(A002024(n+1)+3)/2`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377809

/-- `A002024(n+1)*(A002024(n+1)+3)/2` -/
def P6328072400551004124.Spec : Prop :=
  ∀ n, P6328072400551004124.a n = (A377809 (n + 1) : ℚ)

end A377809

/-! ## A377809.P10737746686675347808

`∑{#}[row(n), #+2]`
-/

namespace A377809.P10737746686675347808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 2)

end

end A377809.P10737746686675347808

namespace A377809

/-- `∑{#}[row(n), #+2]` -/
def P10737746686675347808.Spec : Prop :=
  ∀ n, (P10737746686675347808.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P11250276301923285063

`∑[char[∑[n]]+T(n-1,k)]` with `a(0)=2`
-/

namespace A377809.P11250276301923285063
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  (if ∃ j, f2 j = n then 1 else 0) + SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377809.P11250276301923285063

namespace A377809

/-- `∑[char[∑[n]]+T(n-1,k)]` -/
def P11250276301923285063.Spec : Prop :=
  ∀ n, (P11250276301923285063.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P17733650789183232903

`C(3+row(n), 2)-1`
-/

namespace A377809.P17733650789183232903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 + SequenceMachineLib.triRow n) 2 : ℤ) - 1

end

end A377809.P17733650789183232903

namespace A377809

/-- `C(3+row(n), 2)-1` -/
def P17733650789183232903.Spec : Prop :=
  ∀ n, P17733650789183232903.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P2805747313536929240

`∑[2*T(n-1,k)-T(n-2,k)]` with `a(0)=2, a(1)=3`
-/

namespace A377809.P2805747313536929240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377809.P2805747313536929240

namespace A377809

/-- `∑[2*T(n-1,k)-T(n-2,k)]` -/
def P2805747313536929240.Spec : Prop :=
  ∀ n, P2805747313536929240.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P7669506339908049199

`∑[(row(n)+2)*char[∑[n]]]`
-/

namespace A377809.P7669506339908049199
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 2) * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377809.P7669506339908049199

namespace A377809

/-- `∑[(row(n)+2)*char[∑[n]]]` -/
def P7669506339908049199.Spec : Prop :=
  ∀ n, (P7669506339908049199.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P8868219484429467233

`∑[abs(T(n-1,k))]-col(n)+n` with `a(0)=2`
-/

namespace A377809.P8868219484429467233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (SequenceMachineLib.triCol n : ℤ) + (n : ℤ)

end

end A377809.P8868219484429467233

namespace A377809

/-- `∑[abs(T(n-1,k))]-col(n)+n` -/
def P8868219484429467233.Spec : Prop :=
  ∀ n, P8868219484429467233.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P16909721554572121623

`fp[(col(n)+col(n)²)/2]`
-/

namespace A377809.P16909721554572121623
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + SequenceMachineLib.triCol n ^ 2 : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A377809.P16909721554572121623

namespace A377809

/-- `fp[(col(n)+col(n)²)/2]` -/
def P16909721554572121623.Spec : Prop :=
  ∀ n, (P16909721554572121623.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P543467273595057044

`comp[∑[n]]+row(n)-col(n)`
-/

namespace A377809.P543467273595057044
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A377809.P543467273595057044

namespace A377809

/-- `comp[∑[n]]+row(n)-col(n)` -/
def P543467273595057044.Spec : Prop :=
  ∀ n, P543467273595057044.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P10775202969377543226

`C(∑[char[∑[n]]]+2, 2)-1`
-/

namespace A377809.P10775202969377543226
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 2) 2 : ℤ) - 1

end

end A377809.P10775202969377543226

namespace A377809

/-- `C(∑[char[∑[n]]]+2, 2)-1` -/
def P10775202969377543226.Spec : Prop :=
  ∀ n, P10775202969377543226.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P1846985348603837078

`(row(n)+(row(n)+2)²)/2`
-/

namespace A377809.P1846985348603837078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + (SequenceMachineLib.triRow n + 2) ^ 2 : ℚ) / 2

end

end A377809.P1846985348603837078

namespace A377809

/-- `(row(n)+(row(n)+2)²)/2` -/
def P1846985348603837078.Spec : Prop :=
  ∀ n, P1846985348603837078.a n = (A377809 (n + 1) : ℚ)

end A377809

/-! ## A377809.P1432688440250286429

`(row(n)+1)*(row(n)+4)/2`
-/

namespace A377809.P1432688440250286429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triRow n + 4) : ℚ) / 2

end

end A377809.P1432688440250286429

namespace A377809

/-- `(row(n)+1)*(row(n)+4)/2` -/
def P1432688440250286429.Spec : Prop :=
  ∀ n, P1432688440250286429.a n = (A377809 (n + 1) : ℚ)

end A377809

/-! ## A377809.P17252380029761159767

`row(n)+C(row(n)+2, 2)+1`
-/

namespace A377809.P17252380029761159767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + Nat.choose (SequenceMachineLib.triRow n + 2) 2 + 1

end

end A377809.P17252380029761159767

namespace A377809

/-- `row(n)+C(row(n)+2, 2)+1` -/
def P17252380029761159767.Spec : Prop :=
  ∀ n, (P17252380029761159767.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P6847566825140979591

`lt[n-round(sqrt(n))², 0]-(n+1)`
-/

namespace A377809.P6847566825140979591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - (n + 1 : ℤ)

end

end A377809.P6847566825140979591

namespace A377809

/-- `lt[n-round(sqrt(n))², 0]-(n+1)` -/
def P6847566825140979591.Spec : Prop :=
  ∀ n, P6847566825140979591.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P15432352613832916632

`lt[n-round(sqrt(n))², 0]-1-n`
-/

namespace A377809.P15432352613832916632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1 - (n : ℤ)

end

end A377809.P15432352613832916632

namespace A377809

/-- `lt[n-round(sqrt(n))², 0]-1-n` -/
def P15432352613832916632.Spec : Prop :=
  ∀ n, P15432352613832916632.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P5865142875814573305

`eq[1, floor(2*sqrt(n+1))%2]-n`
-/

namespace A377809.P5865142875814573305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊2 * Real.sqrt (n + 1 : ℝ)⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A377809.P5865142875814573305

namespace A377809

/-- `eq[1, floor(2*sqrt(n+1))%2]-n` -/
def P5865142875814573305.Spec : Prop :=
  ∀ n, P5865142875814573305.a n = A377809 (n + 1)

end A377809

/-! ## A377809.P11098718773891163091

`T(row(n)-1, T(n-1,k+1))+T(n-1,k+1)+row(n)+2` with `a(0)=2`
-/

namespace A377809.P11098718773891163091
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) + SequenceMachineLib.triUpRight a n + SequenceMachineLib.triRow n + 2

end

end A377809.P11098718773891163091

namespace A377809

/-- `T(row(n)-1, T(n-1,k+1))+T(n-1,k+1)+row(n)+2` -/
def P11098718773891163091.Spec : Prop :=
  ∀ n, (P11098718773891163091.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P4749607149296971760

`T(col(n)-1, T(n-1,k))+T(n-1,k)+row(n)+2` with `a(0)=2`
-/

namespace A377809.P4749607149296971760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + 2

end

end A377809.P4749607149296971760

namespace A377809

/-- `T(col(n)-1, T(n-1,k))+T(n-1,k)+row(n)+2` -/
def P4749607149296971760.Spec : Prop :=
  ∀ n, (P4749607149296971760.a n : ℤ) = A377809 (n + 1)

end A377809

/-! ## A377809.P12832226993960252991

`T(row(n)-1, T(n-1,k))+T(n-1,k)+row(n)+2` with `a(0)=2`
-/

namespace A377809.P12832226993960252991
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n + 2

end

end A377809.P12832226993960252991

namespace A377809

/-- `T(row(n)-1, T(n-1,k))+T(n-1,k)+row(n)+2` -/
def P12832226993960252991.Spec : Prop :=
  ∀ n, (P12832226993960252991.a n : ℤ) = A377809 (n + 1)

end A377809

/-!
# A377810: E.g.f. satisfies A(x) = exp(x * A(x)) / (1 - x)^2.

The programs for A377810, the canonical program `A377810.P4748587071349533805` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377810 has offset 0).

The definition of A377810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377810.P4748587071349533805

`n!*∑{#}[n, (#+1)^(#-1)*C(n+#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377810

/-- `n!*∑{#}[n, (#+1)^(#-1)*C(n+#+1, n-#)/#!]` -/
def P4748587071349533805.Spec : Prop :=
  ∀ n, P4748587071349533805.a n = (A377810 n : ℚ)

end A377810

/-! ## A377810.P15109211629255213287

`A377595(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A377810.P15109211629255213287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A377595 n + (n : ℤ) * a (n - 1)

end

end A377810.P15109211629255213287

namespace A377810

/-- `A377595(n)+n*a(n-1)` -/
def P15109211629255213287.Spec : Prop :=
  ∀ n, P15109211629255213287.a n = A377810 n

end A377810

/-!
# A377811: E.g.f. satisfies A(x) = exp(x * A(x)) / (1 - x)^3.

The programs for A377811, the canonical program `A377811.P4249915775027711396` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377811 has offset 0).

The definition of A377811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377811.P4249915775027711396

`n!*∑{#}[n, (#+1)^(#-1)*C(n+2*#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377811

/-- `n!*∑{#}[n, (#+1)^(#-1)*C(n+2*#+2, n-#)/#!]` -/
def P4249915775027711396.Spec : Prop :=
  ∀ n, P4249915775027711396.a n = (A377811 n : ℚ)

end A377811

/-!
# A377812: Number of quadruples of positive integers (x,y,a,b) such that a < b, gcd(a,b) = gcd(x,y) = 1 and a*x + b*y = n.

The programs for A377812, there is no canonical definition to state claims against.
-/

/-! ## A377812.P17690453426381495090

`∑{d}[n+1, A002133(#)*A007427((n+1)/#)]`
-/

namespace A377812.P17690453426381495090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002133 d * A007427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A377812.P17690453426381495090

/-! ## A377812.P3889504450527662055

`∑{d}[n+1, A008683(#)*A274108((n+1)/#)]`
-/

namespace A377812.P3889504450527662055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A274108 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A377812.P3889504450527662055

/-! ## A377812.P2267703663082150741

`A026741(A360264(1+n))-A000010(n+1)`
-/

namespace A377812.P2267703663082150741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A360264 (1 + n)).toNat - A000010 (n + 1)

end

end A377812.P2267703663082150741

/-! ## A377812.P17951870603367687715

`A065423(A360264(n+1))-A109606(n+1)`
-/

namespace A377812.P17951870603367687715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (A360264 (n + 1)).toNat - A109606 (n + 1)

end

end A377812.P17951870603367687715

/-!
# A377816: Numbers that have a single even exponent in their prime factorization.

The programs for A377816, the canonical program `A377816.P4596076651778180258` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377816 has offset 1).

The definition of A377816 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377816.P4596076651778180258

`eq[2, A000005(A336643(n+1))%4]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A377816

/-- `eq[2, A000005(A336643(n+1))%4]+1` -/
def P4596076651778180258.Spec : Prop :=
  ∀ n, (P4596076651778180258.a n : ℤ) = A377816 (n + 1)

theorem P4596076651778180258.correct : P4596076651778180258.Spec := by
  intro n
  simp only [A377816, Nat.add_sub_cancel]

end A377816

/-! ## A377816.P11891928103332927011

`eq[1, A162641(1+n)]+1`
-/

namespace A377816.P11891928103332927011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162641 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377816.P11891928103332927011

namespace A377816

/-- `eq[1, A162641(1+n)]+1` -/
def P11891928103332927011.Spec : Prop :=
  ∀ n, (P11891928103332927011.a n : ℤ) = A377816 (n + 1)

end A377816

/-! ## A377816.P3621918108485897282

`eq[2, A056624(1+n)]+1`
-/

namespace A377816.P3621918108485897282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377816.P3621918108485897282

namespace A377816

/-- `eq[2, A056624(1+n)]+1` -/
def P3621918108485897282.Spec : Prop :=
  ∀ n, (P3621918108485897282.a n : ℤ) = A377816 (n + 1)

end A377816

/-! ## A377816.P1454812951475970792

`eq[1, abs(a(A162641(n)))]` with `a(0)=3, a(1)=-1`
-/

namespace A377816.P1454812951475970792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, -1] fun n f2 =>
  |f2 (A162641 n).toNat|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377816.P1454812951475970792

namespace A377816

/-- `eq[1, abs(a(A162641(n)))]` -/
def P1454812951475970792.Spec : Prop :=
  ∀ n, (P1454812951475970792.a n : ℤ) = A377816 (n + 1)

end A377816

/-! ## A377816.P17068118501276212166

`eq[1, A162641(A028310(n))]`
-/

namespace A377816.P17068118501276212166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162641 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377816.P17068118501276212166

namespace A377816

/-- `eq[1, A162641(A028310(n))]` -/
def P17068118501276212166.Spec : Prop :=
  ∀ n, (P17068118501276212166.a n : ℤ) = A377816 (n + 1)

end A377816

/-! ## A377816.P13217996343610281901

`filter[A089088(n), A162641(#)]`
-/

namespace A377816.P13217996343610281901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162641 (f1 j).toNat = 1) n)

end

end A377816.P13217996343610281901

namespace A377816

/-- `filter[A089088(n), A162641(#)]` -/
def P13217996343610281901.Spec : Prop :=
  ∀ n, P13217996343610281901.a n = A377816 (n + 1)

end A377816

/-! ## A377816.P2282710001145557740

`A020725(eq[1, A162641(n+1)])`
-/

namespace A377816.P2282710001145557740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162641 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A377816.P2282710001145557740

namespace A377816

/-- `A020725(eq[1, A162641(n+1)])` -/
def P2282710001145557740.Spec : Prop :=
  ∀ n, P2282710001145557740.a n = A377816 (n + 1)

end A377816

/-! ## A377816.P14450516322763602884

`A065475(eq[2, A056624(n+1)])`
-/

namespace A377816.P14450516322763602884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A377816.P14450516322763602884

namespace A377816

/-- `A065475(eq[2, A056624(n+1)])` -/
def P14450516322763602884.Spec : Prop :=
  ∀ n, P14450516322763602884.a n = A377816 (n + 1)

end A377816

/-! ## A377816.P13228786536876162603

`filter[A001690(n+1), A162641(#)]`
-/

namespace A377816.P13228786536876162603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162641 (f1 j).toNat = 1) n)

end

end A377816.P13228786536876162603

namespace A377816

/-- `filter[A001690(n+1), A162641(#)]` -/
def P13228786536876162603.Spec : Prop :=
  ∀ n, P13228786536876162603.a n = A377816 (n + 1)

end A377816

/-! ## A377816.P4583970012010623984

`eq[2, A034444(A071974(n+1))]+1`
-/

namespace A377816.P4583970012010623984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A071974 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377816.P4583970012010623984

namespace A377816

/-- `eq[2, A034444(A071974(n+1))]+1` -/
def P4583970012010623984.Spec : Prop :=
  ∀ n, (P4583970012010623984.a n : ℤ) = A377816 (n + 1)

end A377816

/-! ## A377816.P17196061021374562566

`eq[2, A056624(A233583(n+1))]`
-/

namespace A377816.P17196061021374562566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377816.P17196061021374562566

namespace A377816

/-- `eq[2, A056624(A233583(n+1))]` -/
def P17196061021374562566.Spec : Prop :=
  ∀ n, (P17196061021374562566.a n : ℤ) = A377816 (n + 1)

end A377816

/-!
# A377817: Numbers that have more than one even exponent in their prime factorization.

The programs for A377817, the canonical program `A377817.P402920297205935675` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377817 has offset 1).

The definition of A377817 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377817.P402920297205935675

`lt[1, A162641(n+1)]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A377817

/-- `lt[1, A162641(n+1)]+1` -/
def P402920297205935675.Spec : Prop :=
  ∀ n, (P402920297205935675.a n : ℤ) = A377817 (n + 1)

theorem P402920297205935675.correct : P402920297205935675.Spec := by
  intro n
  simp only [A377817, Nat.add_sub_cancel]

end A377817

/-! ## A377817.P14491525722154675241

`lt[2, A056624(n+1)]+1`
-/

namespace A377817.P14491525722154675241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377817.P14491525722154675241

namespace A377817

/-- `lt[2, A056624(n+1)]+1` -/
def P14491525722154675241.Spec : Prop :=
  ∀ n, (P14491525722154675241.a n : ℤ) = A377817 (n + 1)

end A377817

/-! ## A377817.P11792941734415218251

`lt[3, 3*a(A162641(n))]` with `a(0)=1, a(1)=1`
-/

namespace A377817.P11792941734415218251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  3 * f2 (A162641 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A377817.P11792941734415218251

namespace A377817

/-- `lt[3, 3*a(A162641(n))]` -/
def P11792941734415218251.Spec : Prop :=
  ∀ n, (P11792941734415218251.a n : ℤ) = A377817 (n + 1)

end A377817

/-! ## A377817.P13224094395598509231

`lt[2, A056624(A028310(n))]`
-/

namespace A377817.P13224094395598509231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A377817.P13224094395598509231

namespace A377817

/-- `lt[2, A056624(A028310(n))]` -/
def P13224094395598509231.Spec : Prop :=
  ∀ n, (P13224094395598509231.a n : ℤ) = A377817 (n + 1)

end A377817

/-! ## A377817.P13061238174107855260

`A065475(lt[2, A056624(n+1)])`
-/

namespace A377817.P13061238174107855260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A377817.P13061238174107855260

namespace A377817

/-- `A065475(lt[2, A056624(n+1)])` -/
def P13061238174107855260.Spec : Prop :=
  ∀ n, P13061238174107855260.a n = A377817 (n + 1)

end A377817

/-! ## A377817.P8027781557943311375

`A181569(lt[2, A056624(n+1)])`
-/

namespace A377817.P8027781557943311375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056624 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A377817.P8027781557943311375

namespace A377817

/-- `A181569(lt[2, A056624(n+1)])` -/
def P8027781557943311375.Spec : Prop :=
  ∀ n, P8027781557943311375.a n = A377817 (n + 1)

end A377817

/-!
# A377818: Powerful numbers that have a single even exponent in their prime factorization.

The programs for A377818, the canonical program `A377818.P3955144140515496482` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377818 has offset 1).

The definition of A377818 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377818.P7139693235308817212

`filter[A377819(n+1), A295316(#)+1]`
-/

namespace A377818.P7139693235308817212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat + 1 = 1) n)

end

end A377818.P7139693235308817212

namespace A377818

/-- `filter[A377819(n+1), A295316(#)+1]` -/
def P7139693235308817212.Spec : Prop :=
  ∀ n, P7139693235308817212.a n = A377818 (n + 1)

end A377818

/-! ## A377818.P4796830505593055770

`∩[A001694(n+1), A377816(n+1)]`
-/

namespace A377818.P4796830505593055770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377816 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377818.P4796830505593055770

namespace A377818

/-- `∩[A001694(n+1), A377816(n+1)]` -/
def P4796830505593055770.Spec : Prop :=
  ∀ n, (P4796830505593055770.a n : ℤ) = A377818 (n + 1)

end A377818

/-! ## A377818.P3911437001143519581

`∩[A162645(n+1), A377819(n+1)]`
-/

namespace A377818.P3911437001143519581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377818.P3911437001143519581

namespace A377818

/-- `∩[A162645(n+1), A377819(n+1)]` -/
def P3911437001143519581.Spec : Prop :=
  ∀ n, (P3911437001143519581.a n : ℤ) = A377818 (n + 1)

end A377818

/-! ## A377818.P10466756994926584395

`∩[A377816(n+1), A377819(n+1)]`
-/

namespace A377818.P10466756994926584395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377818.P10466756994926584395

namespace A377818

/-- `∩[A377816(n+1), A377819(n+1)]` -/
def P10466756994926584395.Spec : Prop :=
  ∀ n, (P10466756994926584395.a n : ℤ) = A377818 (n + 1)

end A377818

/-! ## A377818.P17762768992409137729

`∩[A072587(n+1), A377819(n+1)]`
-/

namespace A377818.P17762768992409137729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072587 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377818.P17762768992409137729

namespace A377818

/-- `∩[A072587(n+1), A377819(n+1)]` -/
def P17762768992409137729.Spec : Prop :=
  ∀ n, (P17762768992409137729.a n : ℤ) = A377818 (n + 1)

end A377818

/-! ## A377818.P3955144140515496482

`∩[A377816(n+1), A393924(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A377818

/-- `∩[A377816(n+1), A393924(n+1)]` -/
def P3955144140515496482.Spec : Prop :=
  ∀ n, (P3955144140515496482.a n : ℤ) = A377818 (n + 1)

theorem P3955144140515496482.correct : P3955144140515496482.Spec := by
  intro n
  simp only [A377818, Nat.add_sub_cancel]

end A377818

/-! ## A377818.P9823901217781541608

`filter[A377816(n+1), A112526(#)]`
-/

namespace A377818.P9823901217781541608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A377818.P9823901217781541608

namespace A377818

/-- `filter[A377816(n+1), A112526(#)]` -/
def P9823901217781541608.Spec : Prop :=
  ∀ n, P9823901217781541608.a n = A377818 (n + 1)

end A377818

/-!
# A377819: Powerful numbers that have no more than one even exponent in their prime factorization.

The programs for A377819, there is no canonical definition to state claims against.
-/

/-! ## A377819.P18034851716712994714

`∪[A335988(n+1), A377818(n+1)]`
-/

namespace A377819.P18034851716712994714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335988 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377819.P18034851716712994714

/-! ## A377819.P17615561401304729921

`A001694(lt[A385381(n+1), A358259(n+1)])`
-/

namespace A377819.P17615561401304729921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A377819.P17615561401304729921

/-! ## A377819.P2227971926293713665

`record[A057521(A383112(n+1))]`
-/

namespace A377819.P2227971926293713665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A383112 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377819.P2227971926293713665

/-! ## A377819.P2633502755317143186

`filter[A383112(n+1), A112526(#)]`
-/

namespace A377819.P2633502755317143186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A377819.P2633502755317143186

/-! ## A377819.P14159179354662250549

`filter[A383112(n+1), A380440(#)]`
-/

namespace A377819.P14159179354662250549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380440 (f1 j).toNat = 1) n)

end

end A377819.P14159179354662250549

/-!
# A377820: Powerful numbers that have a single odd exponent in their prime factorization.

The programs for A377820, there is no canonical definition to state claims against.
-/

/-! ## A377820.P14547569966909401857

`∩[A102834(n+1), A377821(n+1)]`
-/

namespace A377820.P14547569966909401857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P14547569966909401857

/-! ## A377820.P15786797642038495378

`∩[A069236(n+1), A377821(n+1)]`
-/

namespace A377820.P15786797642038495378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P15786797642038495378

/-! ## A377820.P8196157233646140352

`∩[A377821(n+1), A388306(n+1)]`
-/

namespace A377820.P8196157233646140352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P8196157233646140352

/-! ## A377820.P5113797458151921277

`∩[A377821(n+1), A380168(n+1)]`
-/

namespace A377820.P5113797458151921277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380168 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P5113797458151921277

/-! ## A377820.P4523932644314456907

`∩[A001694(n+1), A228056(n+1)]`
-/

namespace A377820.P4523932644314456907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P4523932644314456907

/-! ## A377820.P4648887337861909106

`∩[A102834(n+1), A228056(n+1)]`
-/

namespace A377820.P4648887337861909106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P4648887337861909106

/-! ## A377820.P13737869934520768223

`∩[A228056(n+1), A320966(n+1)]`
-/

namespace A377820.P13737869934520768223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P13737869934520768223

/-! ## A377820.P4999893055978958169

`∩[A228056(n+1), A377821(n+1)]`
-/

namespace A377820.P4999893055978958169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P4999893055978958169

/-! ## A377820.P14837480307517983813

`∩[A102834(n+1), A376715(n+1)]`
-/

namespace A377820.P14837480307517983813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376715 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P14837480307517983813

/-! ## A377820.P5124548489315143510

`filter[A001694(n+1), A358769(#)]`
-/

namespace A377820.P5124548489315143510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A377820.P5124548489315143510

/-! ## A377820.P5486911455291653282

`filter[A377821(n+1), A066829(#)]`
-/

namespace A377820.P5486911455291653282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A377820.P5486911455291653282

/-! ## A377820.P18097624167536728414

`filter[A102834(n+1), A358769(#)]`
-/

namespace A377820.P18097624167536728414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A377820.P18097624167536728414

/-! ## A377820.P7566767221971336699

`filter[A320966(n+1), A358769(#)]`
-/

namespace A377820.P7566767221971336699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A377820.P7566767221971336699

/-! ## A377820.P7122246920872356709

`filter[A377821(n+1), A358769(#)]`
-/

namespace A377820.P7122246920872356709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A377820.P7122246920872356709

/-! ## A377820.P16849161010917002084

`filter[A377844(n+1), A358769(#)]`
-/

namespace A377820.P16849161010917002084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358769 (f1 j).toNat = 1) n)

end

end A377820.P16849161010917002084

/-! ## A377820.P13444134847421550662

`∩[A001694(n+1), A377844(n+1)]`
-/

namespace A377820.P13444134847421550662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P13444134847421550662

/-! ## A377820.P3749035263646299203

`∩[A102834(n+1), A377844(n+1)]`
-/

namespace A377820.P3749035263646299203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P3749035263646299203

/-! ## A377820.P18084099787254194660

`∩[A228056(n+1), A377844(n+1)]`
-/

namespace A377820.P18084099787254194660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P18084099787254194660

/-! ## A377820.P302316051561744550

`∩[A320966(n+1), A377844(n+1)]`
-/

namespace A377820.P302316051561744550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P302316051561744550

/-! ## A377820.P11426989392093175187

`∩[A376715(n+1), A377844(n+1)]`
-/

namespace A377820.P11426989392093175187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377820.P11426989392093175187

/-!
# A377821: Powerful numbers that have no more than one odd exponent in their prime factorization.

The programs for A377821, there is no canonical definition to state claims against.
-/

/-! ## A377821.P399323120119565786

`∪[(n+1)², A377820(n+1)]`
-/

namespace A377821.P399323120119565786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377820 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377821.P399323120119565786

/-! ## A377821.P322921561326810930

`∩[A001694(n+1), A265640(n+1)]`
-/

namespace A377821.P322921561326810930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377821.P322921561326810930

/-! ## A377821.P8990449601100033594

`∩[A001694(n+1), A344609(n+1)]`
-/

namespace A377821.P8990449601100033594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377821.P8990449601100033594

/-! ## A377821.P15613830598900492725

`filter[A119848(n+1), A112526(#)]`
-/

namespace A377821.P15613830598900492725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A377821.P15613830598900492725

/-! ## A377821.P11691511621801762830

`filter[A265640(n+1), A112526(#)]`
-/

namespace A377821.P11691511621801762830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A377821.P11691511621801762830

/-! ## A377821.P4911305232742579212

`filter[A344609(n+1), A112526(#)]`
-/

namespace A377821.P4911305232742579212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A377821.P4911305232742579212

/-! ## A377821.P11277319298387497883

`∩[A001694(n+1), A119848(n+1)]`
-/

namespace A377821.P11277319298387497883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377821.P11277319298387497883

/-! ## A377821.P17946691734909476626

`∪[A359493(n+1), A370786(n+1)]`
-/

namespace A377821.P17946691734909476626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359493 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377821.P17946691734909476626

/-!
# A377822: a(n) is the least q>0 such that abs(p^2/q^2 - n)<=1/4 for a suitable integer p.

The programs for A377822, there is no canonical definition to state claims against.
-/

/-! ## A377822.P9645815583450088984

`A001223(n+1)-A079978(A003473(n+2))`
-/

namespace A377822.P9645815583450088984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - A079978 (A003473 (n + 2)).toNat

end

end A377822.P9645815583450088984

/-! ## A377822.P1496403327388974563

`Δ[A001749(n+1)/4]-A000035(A392428(n+2))`
-/

namespace A377822.P1496403327388974563
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A000035 (A392428 (n + 2)).toNat : ℚ)

end

end A377822.P1496403327388974563

/-! ## A377822.P11597928997093753452

`A400258(A400244(n)+A257944(n+1))`
-/

namespace A377822.P11597928997093753452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400258 (A400244 n + A257944 (n + 1)).toNat

end

end A377822.P11597928997093753452

/-! ## A377822.P31812326244581338

`A001223(n+1)-A265314(A087173(n+1))`
-/

namespace A377822.P31812326244581338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - A265314 (A087173 (n + 1)).toNat

end

end A377822.P31812326244581338

/-! ## A377822.P3891153277013747708

`A360676(A301716(n+2)+A092364(n+1))`
-/

namespace A377822.P3891153277013747708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360676 (A301716 (n + 2) + A092364 (n + 1)).toNat

end

end A377822.P3891153277013747708

/-!
# A377823: Sum of the positions of maximum parts in all compositions of n.

The programs for A377823, there is no canonical definition to state claims against.
-/

/-! ## A377823.P652314262857710981

`A121536(A261330(n))`
-/

namespace A377823.P652314262857710981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121536 (A261330 n).toNat

end

end A377823.P652314262857710981

/-! ## A377823.P1773455021749966786

`A293741(n+1)-A306383(A052452(n+1))`
-/

namespace A377823.P1773455021749966786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293741 (n + 1) - A306383 (A052452 (n + 1)).toNat

end

end A377823.P1773455021749966786

/-! ## A377823.P11139691361073378083

`A217038(A052990(n))`
-/

namespace A377823.P11139691361073378083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217038 (A052990 n).toNat

end

end A377823.P11139691361073378083

/-!
# A377824: Sum of the positions of minimum parts in all compositions of n.

The programs for A377824, there is no canonical definition to state claims against.
-/

/-! ## A377824.P7506302734752656431

`∑[A090245(n)-A014462(n+1)]`
-/

namespace A377824.P7506302734752656431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090245 n - A014462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377824.P7506302734752656431

/-! ## A377824.P13904588106527083998

`A026597(n)-A342191(A329276(n))`
-/

namespace A377824.P13904588106527083998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n - A342191 (A329276 n).toNat

end

end A377824.P13904588106527083998

/-! ## A377824.P5659191733863665834

`A356065(A135231(n))-A082746(n+1)`
-/

namespace A377824.P5659191733863665834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356065 (A135231 n).toNat - A082746 (n + 1)

end

end A377824.P5659191733863665834

/-!
# A377825: Number of distinct permutations of the terms of the n-th row of Pascal's triangle with alternating signs.

The programs for A377825, the canonical program `A377825.P16518483527249973174` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377825 has offset 0).

The definition of A377825 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377825.P16518483527249973174

`(n+1)!/2^(n*(1+(-1)^n)/4)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377825

/-- `(n+1)!/2^(n*(1+(-1)^n)/4)` -/
def P16518483527249973174.Spec : Prop :=
  ∀ n, P16518483527249973174.a n = (A377825 n : ℝ)

end A377825

/-! ## A377825.P2730568366070896094

`lcm(n+1, ∑[n])*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A377825.P2730568366070896094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 2)

end

end A377825.P2730568366070896094

namespace A377825

/-- `lcm(n+1, ∑[n])*a(n-2)` -/
def P2730568366070896094.Spec : Prop :=
  ∀ n, (P2730568366070896094.a n : ℤ) = A377825 n

end A377825

/-! ## A377825.P8809179457704002216

`(n+1)*A026741(n)*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A377825.P8809179457704002216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1 : ℤ) * A026741 n * a (n - 2)

end

end A377825.P8809179457704002216

namespace A377825

/-- `(n+1)*A026741(n)*a(n-2)` -/
def P8809179457704002216.Spec : Prop :=
  ∀ n, P8809179457704002216.a n = A377825 n

end A377825

/-! ## A377825.P5706569207969528895

`A361651(A266287(n+1))`
-/

namespace A377825.P5706569207969528895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361651 (A266287 (n + 1)).toNat

end

end A377825.P5706569207969528895

namespace A377825

/-- `A361651(A266287(n+1))` -/
def P5706569207969528895.Spec : Prop :=
  ∀ n, P5706569207969528895.a n = A377825 n

end A377825

/-! ## A377825.P16309578965479889882

`A248686(A031878(n+2))`
-/

namespace A377825.P16309578965479889882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248686 (A031878 (n + 2)).toNat

end

end A377825.P16309578965479889882

namespace A377825

/-- `A248686(A031878(n+2))` -/
def P16309578965479889882.Spec : Prop :=
  ∀ n, P16309578965479889882.a n = A377825 n

end A377825

/-! ## A377825.P9040566364057319617

`A000142(n+1)/A016116(A193356(n+1))`
-/

namespace A377825.P9040566364057319617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A016116 (A193356 (n + 1)).toNat : ℚ)

end

end A377825.P9040566364057319617

namespace A377825

/-- `A000142(n+1)/A016116(A193356(n+1))` -/
def P9040566364057319617.Spec : Prop :=
  ∀ n, P9040566364057319617.a n = (A377825 n : ℚ)

end A377825

/-! ## A377825.P963494081680208795

`A072346(n+1)*A072346(n)*A072345(n)`
-/

namespace A377825.P963494081680208795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072346 (n + 1) * A072346 n * A072345 n

end

end A377825.P963494081680208795

namespace A377825

/-- `A072346(n+1)*A072346(n)*A072345(n)` -/
def P963494081680208795.Spec : Prop :=
  ∀ n, P963494081680208795.a n = A377825 n

end A377825

/-!
# A377826: E.g.f. satisfies A(x) = (1 + x) * exp(x * A(x)).

The programs for A377826, the canonical program `A377826.P4259980732927179540` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377826 has offset 0).

The definition of A377826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377826.P4259980732927179540

`n!*∑{#}[n, (#+1)^(#-1)*C(#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377826

/-- `n!*∑{#}[n, (#+1)^(#-1)*C(#+1, n-#)/#!]` -/
def P4259980732927179540.Spec : Prop :=
  ∀ n, P4259980732927179540.a n = (A377826 n : ℚ)

end A377826

/-! ## A377826.P18409412475308597982

`A371245(2*(n+2))+A003622(A367180(n))`
-/

namespace A377826.P18409412475308597982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371245 (2 * (n + 2)) + A003622 (A367180 n).toNat

end

end A377826.P18409412475308597982

namespace A377826

/-- `A371245(2*(n+2))+A003622(A367180(n))` -/
def P18409412475308597982.Spec : Prop :=
  ∀ n, P18409412475308597982.a n = A377826 n

end A377826

/-!
# A377827: E.g.f. satisfies A(x) = (1 + x)^2 * exp(x * A(x)).

The programs for A377827, the canonical program `A377827.P493663563998754439` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377827 has offset 0).

The definition of A377827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377827.P493663563998754439

`n!*∑{#}[n, (#+1)^(#-1)*C(2*#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377827

/-- `n!*∑{#}[n, (#+1)^(#-1)*C(2*#+2, n-#)/#!]` -/
def P493663563998754439.Spec : Prop :=
  ∀ n, P493663563998754439.a n = (A377827 n : ℚ)

end A377827

/-!
# A377828: E.g.f. satisfies A(x) = (1 + x)^3 * exp(x * A(x)).

The programs for A377828, the canonical program `A377828.P4773513150632511560` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377828 has offset 0).

The definition of A377828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377828.P4773513150632511560

`n!*∑{#}[n, (#+1)^(#-1)*C(3*#+3, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377828

/-- `n!*∑{#}[n, (#+1)^(#-1)*C(3*#+3, n-#)/#!]` -/
def P4773513150632511560.Spec : Prop :=
  ∀ n, P4773513150632511560.a n = (A377828 n : ℚ)

end A377828

/-!
# A377829: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x)/(1 + x)^2 ).

The programs for A377829, the canonical program `A377829.P1579188548737311947` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377829 has offset 0).

The definition of A377829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377829.P1579188548737311947

`n!*∑{#}[n, (n+1)^(#-1)*C(2*n+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377829

/-- `n!*∑{#}[n, (n+1)^(#-1)*C(2*n+2, n-#)/#!]` -/
def P1579188548737311947.Spec : Prop :=
  ∀ n, P1579188548737311947.a n = (A377829 n : ℚ)

end A377829

/-!
# A377830: Expansion of e.g.f. (1/x) * Series_Reversion( x * exp(-x)/(1 + x)^3 ).

The programs for A377830, the canonical program `A377830.P8465818515490147144` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377830 has offset 0).

The definition of A377830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377830.P8465818515490147144

`n!*∑{#}[n, (n+1)^(#-1)*C(3*n+3, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377830

/-- `n!*∑{#}[n, (n+1)^(#-1)*C(3*n+3, n-#)/#!]` -/
def P8465818515490147144.Spec : Prop :=
  ∀ n, P8465818515490147144.a n = (A377830 n : ℚ)

end A377830

/-!
# A377831: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x) * exp(-x) ).

The programs for A377831, the canonical program `A377831.P16911362372460415096` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377831 has offset 0).

The definition of A377831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377831.P16911362372460415096

`n!*∑{#}[n, (n+1)^(#-1)*C(2*n-#, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377831

/-- `n!*∑{#}[n, (n+1)^(#-1)*C(2*n-#, n-#)/#!]` -/
def P16911362372460415096.Spec : Prop :=
  ∀ n, P16911362372460415096.a n = (A377831 n : ℚ)

end A377831

/-!
# A377832: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x)^2 * exp(-x) ).

The programs for A377832, the canonical program `A377832.P3406548618674180143` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377832 has offset 0).

The definition of A377832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377832.P3406548618674180143

`n!*∑{#}[n, (n+1)^(#-1)*C(3*n-#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377832

/-- `n!*∑{#}[n, (n+1)^(#-1)*C(3*n-#+1, n-#)/#!]` -/
def P3406548618674180143.Spec : Prop :=
  ∀ n, P3406548618674180143.a n = (A377832 n : ℚ)

end A377832

/-!
# A377833: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x)^3 * exp(-x) ).

The programs for A377833, the canonical program `A377833.P3837913010066683840` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377833 has offset 0).

The definition of A377833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377833.P3837913010066683840

`n!*∑{#}[n, (n+1)^(#-1)*C(4*n-#+2, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377833

/-- `n!*∑{#}[n, (n+1)^(#-1)*C(4*n-#+2, n-#)/#!]` -/
def P3837913010066683840.Spec : Prop :=
  ∀ n, P3837913010066683840.a n = (A377833 n : ℚ)

end A377833

/-!
# A377834: a(1) = 0, and for n > 0, if A055932(n) = 2^r(1) * 3^r(2) * ... * prime(k)^r(k) with r(k) > 0 (where prime(k) denotes the k-th prime number), then the run lengths of the binary expansion of a(n) are (r(1), r(2), ..., r(k)).

The programs for A377834, there is no canonical definition to state claims against.
-/

/-! ## A377834.P8794697066861874249

`A056539(A377836(n+1))`
-/

namespace A377834.P8794697066861874249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056539 (A377836 (n + 1)).toNat

end

end A377834.P8794697066861874249

/-! ## A377834.P18084504785912189789

`fo[A377835(n)-1]`
-/

namespace A377834.P18084504785912189789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377835 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A377834.P18084504785912189789

/-! ## A377834.P8672634222130344946

`A377836(A377835(A377836(A377836(A377837(n+1)))))`
-/

namespace A377834.P8672634222130344946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377836 (A377835 (A377836 (A377836 (A377837 (n + 1)).toNat).toNat).toNat).toNat

end

end A377834.P8672634222130344946

/-! ## A377834.P14800444880628909352

`A285331(A242706(n+1))`
-/

namespace A377834.P14800444880628909352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285331 (A242706 (n + 1)).toNat

end

end A377834.P14800444880628909352

/-!
# A377835: Inverse of bijection A377834.

The programs for A377835, there is no canonical definition to state claims against.
-/

/-! ## A377835.P18270665738028228972

`A377837(A056539(n))`
-/

namespace A377835.P18270665738028228972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377837 (A056539 n).toNat

end

end A377835.P18270665738028228972

/-! ## A377835.P17165000128364744914

`fo[A377834(n+1)]+1`
-/

namespace A377835.P17165000128364744914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377834 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A377835.P17165000128364744914

/-!
# A377836: a(1) = 0, and for n > 0, if A055932(n) = 2^r(1) * 3^r(2) * ... * prime(k)^r(k) with r(k) > 0 (where prime(k) denotes the k-th prime number), then the run lengths of the binary expansion of a(n) are (r(k), r(k-1), ..., r(1)).

The programs for A377836, there is no canonical definition to state claims against.
-/

/-! ## A377836.P6166569295900271209

`A056539(A377834(n+1))`
-/

namespace A377836.P6166569295900271209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056539 (A377834 (n + 1)).toNat

end

end A377836.P6166569295900271209

/-! ## A377836.P3953375148722446723

`fo[A377837(n)-1]`
-/

namespace A377836.P3953375148722446723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377837 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A377836.P3953375148722446723

/-! ## A377836.P14860428368638836761

`A377834(A377837(A377834(A377834(A377835(n+1)))))`
-/

namespace A377836.P14860428368638836761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377834 (A377837 (A377834 (A377834 (A377835 (n + 1)).toNat).toNat).toNat).toNat

end

end A377836.P14860428368638836761

/-! ## A377836.P12881265106963695486

`A166166(A377834(n+1)%A010348(2*(n+2)))`
-/

namespace A377836.P12881265106963695486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166166 (Int.tmod (A377834 (n + 1)) (A010348 (2 * (n + 2)))).toNat

end

end A377836.P12881265106963695486

/-!
# A377837: Inverse of bijection A377836.

The programs for A377837, there is no canonical definition to state claims against.
-/

/-! ## A377837.P6660427811762567925

`A377835(A056539(n))`
-/

namespace A377837.P6660427811762567925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377835 (A056539 n).toNat

end

end A377837.P6660427811762567925

/-! ## A377837.P2484826724945185954

`fo[A377836(n+1)]+1`
-/

namespace A377837.P2484826724945185954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377836 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A377837.P2484826724945185954

/-! ## A377837.P6713841571892625791

`A077462(A163755(n))`
-/

namespace A377837.P6713841571892625791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A163755 n).toNat

end

end A377837.P6713841571892625791

/-!
# A377840: Cogrowth sequence of the 16-element group C8 X C2 = <S,T | S^8, T^2, [S,T]>.

The programs for A377840, the canonical program `A377840.P3554996730685592404` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377840 has offset 0).

The definition of A377840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377840.P13241152760644423698

`ogf((1-7x+21x^2-35x^3+34x^4-42x^5-28x^6-8x^7)/(1-8x+28x^2-56x^3+68x^4-112x^5-112x^6-64x^7))`
-/

namespace A377840.P13241152760644423698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 21, -35, 34, -42, -28, -8] [1, -8, 28, -56, 68, -112, -112, -64] n

end

end A377840.P13241152760644423698

namespace A377840

/-- `ogf((1-7x+21x^2-35x^3+34x^4-42x^5-28x^6-8x^7)/(1-8x+28x^2-56x^3+68x^4-112x^5-112x^6-64x^7))` -/
def P13241152760644423698.Spec : Prop :=
  ∀ n, P13241152760644423698.a n = A377840 n

end A377840

/-! ## A377840.P3554996730685592404

`∑{#}[floor(n/4), C(2*n, 8*#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377840

/-- `∑{#}[floor(n/4), C(2*n, 8*#)]` -/
def P3554996730685592404.Spec : Prop :=
  ∀ n, (P3554996730685592404.a n : ℤ) = A377840 n

theorem P3554996730685592404.correct : P3554996730685592404.Spec := by
  intro n
  simp only [A377840]

end A377840

/-! ## A377840.P4703742310243758202

`A306859(2*n)`
-/

namespace A377840.P4703742310243758202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306859 (2 * n)

end

end A377840.P4703742310243758202

namespace A377840

/-- `A306859(2*n)` -/
def P4703742310243758202.Spec : Prop :=
  ∀ n, P4703742310243758202.a n = A377840 n

/-- Found by the tactic `unfold_references`. -/
theorem P4703742310243758202.correct : P4703742310243758202.Spec := by
  intro n
  simp only [A377840, Nat.add_sub_cancel, A377840.P4703742310243758202.a, A377840.P3554996730685592404.f1, A377840.P3554996730685592404.a, A306859, A306859.P3739696310786235545.f1, A306859.P3739696310786235545.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377840

/-! ## A377840.P12234433083334254867

`A004482(C(2*n, 8))`
-/

namespace A377840.P12234433083334254867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 (Nat.choose (2 * n) 8)

end

end A377840.P12234433083334254867

namespace A377840

/-- `A004482(C(2*n, 8))` -/
def P12234433083334254867.Spec : Prop :=
  ∀ n, P12234433083334254867.a n = A377840 n

end A377840

/-!
# A377842: a(n) = q - 2*p, where q is the greatest prime such that p=2*n - q is also prime.

The programs for A377842, there is no canonical definition to state claims against.
-/

/-! ## A377842.P7063208624826373188

`3*A047949(n+2)-(n+2)`
-/

namespace A377842.P7063208624826373188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A047949 (n + 2) - (n + 2 : ℤ)

end

end A377842.P7063208624826373188

/-! ## A377842.P11495855767884549924

`A081303(A073046(2+n))`
-/

namespace A377842.P11495855767884549924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081303 (A073046 (2 + n)).toNat

end

end A377842.P11495855767884549924

/-! ## A377842.P9016668711735753172

`A303603(n+2)-A020481(n+2)`
-/

namespace A377842.P9016668711735753172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303603 (n + 2) - A020481 (n + 2)

end

end A377842.P9016668711735753172

/-! ## A377842.P14088404399235681950

`A020482(n+2)-2*A020481(n+2)`
-/

namespace A377842.P14088404399235681950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (n + 2) - 2 * A020481 (n + 2)

end

end A377842.P14088404399235681950

/-! ## A377842.P15244458887002612983

`A020482(n+2)-A005843(A020481(n+2))`
-/

namespace A377842.P15244458887002612983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (n + 2) - A005843 (A020481 (n + 2)).toNat

end

end A377842.P15244458887002612983

/-! ## A377842.P13010544335864854323

`A005843(A047949(n+2))-A020481(n+2)`
-/

namespace A377842.P13010544335864854323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A047949 (n + 2)).toNat - A020481 (n + 2)

end

end A377842.P13010544335864854323

/-!
# A377843: Cogrowth sequence of the 16-element group C4 X C2 X C2 = <S,T,U | S^4, T^2, U^2, [S,T], [S,U], [T,U]>.

The programs for A377843, the canonical program `A377843.P8148147780409031984` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377843 has offset 0).

The definition of A377843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377843.P8148147780409031984

`ogf((1-13x+57x^2-127x^3-38x^4)/(1-15x+78x^2-210x^3-79x^4+225x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377843

/-- `ogf((1-13x+57x^2-127x^3-38x^4)/(1-15x+78x^2-210x^3-79x^4+225x^5))` -/
def P8148147780409031984.Spec : Prop :=
  ∀ n, P8148147780409031984.a n = A377843 n

theorem P8148147780409031984.correct : P8148147780409031984.Spec := by
  intro n
  simp only [A377843]

end A377843

/-!
# A377844: Numbers that have a single odd exponent larger than 1 in their prime factorization.

The programs for A377844, the canonical program `A377844.P397277366577125668` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377844 has offset 1).

The definition of A377844 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5748 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377844.P397277366577125668

`eq[1, A295662(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A377844

/-- `eq[1, A295662(n+1)]+1` -/
def P397277366577125668.Spec : Prop :=
  ∀ n, (P397277366577125668.a n : ℤ) = A377844 (n + 1)

theorem P397277366577125668.correct : P397277366577125668.Spec := by
  intro n
  simp only [A377844, Nat.add_sub_cancel]

end A377844

/-! ## A377844.P13903014106229199508

`filter[A033942(n+1), A295662(#)]`
-/

namespace A377844.P13903014106229199508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295662 (f1 j).toNat = 1) n)

end

end A377844.P13903014106229199508

namespace A377844

/-- `filter[A033942(n+1), A295662(#)]` -/
def P13903014106229199508.Spec : Prop :=
  ∀ n, P13903014106229199508.a n = A377844 (n + 1)

end A377844

/-! ## A377844.P5487033132968615586

`eq[2, A368168(n+1)]+1`
-/

namespace A377844.P5487033132968615586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368168 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377844.P5487033132968615586

namespace A377844

/-- `eq[2, A368168(n+1)]+1` -/
def P5487033132968615586.Spec : Prop :=
  ∀ n, (P5487033132968615586.a n : ℤ) = A377844 (n + 1)

end A377844

/-! ## A377844.P11028144946116910103

`A114637(eq[1, A295662(n+1)])`
-/

namespace A377844.P11028144946116910103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295662 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A377844.P11028144946116910103

namespace A377844

/-- `A114637(eq[1, A295662(n+1)])` -/
def P11028144946116910103.Spec : Prop :=
  ∀ n, P11028144946116910103.a n = A377844 (n + 1)

end A377844

/-! ## A377844.P13052490049665375447

`eq[1, A328195(A055229(n+1))]+1`
-/

namespace A377844.P13052490049665375447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328195 (A055229 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377844.P13052490049665375447

namespace A377844

/-- `eq[1, A328195(A055229(n+1))]+1` -/
def P13052490049665375447.Spec : Prop :=
  ∀ n, (P13052490049665375447.a n : ℤ) = A377844 (n + 1)

end A377844

/-! ## A377844.P16624160015241266636

`lt[A347084(A055229(n+1)), A355453(n+1)]+1`
-/

namespace A377844.P16624160015241266636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347084 (A055229 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355453 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A377844.P16624160015241266636

namespace A377844

/-- `lt[A347084(A055229(n+1)), A355453(n+1)]+1` -/
def P16624160015241266636.Spec : Prop :=
  ∀ n, (P16624160015241266636.a n : ℤ) = A377844 (n + 1)

end A377844

/-!
# A377845: Numbers that have more than one odd exponent larger than 1 in their prime factorization.

The programs for A377845, there is no canonical definition to state claims against.
-/

/-! ## A377845.P3230915740478895893

`A391504(A062399(n+1))`
-/

namespace A377845.P3230915740478895893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391504 (A062399 (n + 1)).toNat

end

end A377845.P3230915740478895893

/-! ## A377845.P18416682267413209495

`A250248(A391504(n+1))`
-/

namespace A377845.P18416682267413209495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250248 (A391504 (n + 1)).toNat

end

end A377845.P18416682267413209495

/-! ## A377845.P9847346793985147692

`A391504(n+1)%A384701(n+4)²`
-/

namespace A377845.P9847346793985147692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A391504 (n + 1)) (A384701 (n + 4) ^ 2)

end

end A377845.P9847346793985147692

/-! ## A377845.P12574589363285885771

`A391504(n+1)+A000007(A000108(n))`
-/

namespace A377845.P12574589363285885771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391504 (n + 1) + A000007 (A000108 n).toNat

end

end A377845.P12574589363285885771

/-!
# A377846: Powerful numbers that are not divisible by the cubes of more than one distinct prime.

The programs for A377846, there is no canonical definition to state claims against.
-/

/-! ## A377846.P1225943871833668954

`∪[A062503(n+1), A377847(n+1)]`
-/

namespace A377846.P1225943871833668954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377846.P1225943871833668954

/-! ## A377846.P9770041727377991828

`∪[A005117(n+1)², A377847(n+1)]`
-/

namespace A377846.P9770041727377991828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377846.P9770041727377991828

/-!
# A377847: Powerful numbers that are divisible by the cube of a single prime.

The programs for A377847, there is no canonical definition to state claims against.
-/

/-! ## A377847.P11386770524284939126

`∪[A246549(n+1), A391491(n+1)]`
-/

namespace A377847.P11386770524284939126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391491 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P11386770524284939126

/-! ## A377847.P6840248752254699895

`∩[A320966(n+1), A377846(n+1)]`
-/

namespace A377847.P6840248752254699895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P6840248752254699895

/-! ## A377847.P3941489329073840567

`∩[A059172(1+n), A377846(n+1)]`
-/

namespace A377847.P3941489329073840567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P3941489329073840567

/-! ## A377847.P14262406655609535215

`filter[A377846(n+1), A380439(#)]`
-/

namespace A377847.P14262406655609535215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377846 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A377847.P14262406655609535215

/-! ## A377847.P9687060579642177247

`∩[A001694(n+1), A375145(n+1)]`
-/

namespace A377847.P9687060579642177247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P9687060579642177247

/-! ## A377847.P12408507697168059544

`∩[A320966(n+1), A375145(n+1)]`
-/

namespace A377847.P12408507697168059544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P12408507697168059544

/-! ## A377847.P3959658652141062527

`∩[A375145(n+1), A377821(n+1)]`
-/

namespace A377847.P3959658652141062527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377821 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P3959658652141062527

/-! ## A377847.P10353986612056061175

`∩[A375145(n+1), A377846(n+1)]`
-/

namespace A377847.P10353986612056061175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P10353986612056061175

/-! ## A377847.P9822117538978863619

`∩[A046099(n+1), A377846(n+1)]`
-/

namespace A377847.P9822117538978863619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377846 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P9822117538978863619

/-! ## A377847.P13437987078055629254

`∩[A375145(n+1), A393924(n+1)]`
-/

namespace A377847.P13437987078055629254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377847.P13437987078055629254

/-!
# A377848: Even numbers which are the sum of two palindromic primes.

The programs for A377848, there is no canonical definition to state claims against.
-/

/-! ## A377848.P4994348847170976297

`∩[2*n, A287961(n+1)]`
-/

namespace A377848.P4994348847170976297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377848.P4994348847170976297

/-! ## A377848.P11807638696260978591

`filter[A287961(1+n), A059841(#)]`
-/

namespace A377848.P11807638696260978591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A377848.P11807638696260978591

/-! ## A377848.P6632767126955663450

`filter[A287961(1+n), A135528(#)]`
-/

namespace A377848.P6632767126955663450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A377848.P6632767126955663450

/-! ## A377848.P14807702729685326840

`filter[A287961(n+1), A266591(#)]`
-/

namespace A377848.P14807702729685326840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A377848.P14807702729685326840

/-! ## A377848.P7900228472822611121

`filter[A287961(n+1), A267043(#)]`
-/

namespace A377848.P7900228472822611121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A377848.P7900228472822611121

/-! ## A377848.P5858782102130048141

`∩[A287961(n+1), A317440(n+1)]`
-/

namespace A377848.P5858782102130048141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377848.P5858782102130048141

/-!
# A377850: Noll index series of Zernike polynomials converted to Fringe index.

The programs for A377850, the canonical program `A377850.P14551492886905901967` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377850 has offset 1).

The definition of A377850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9991 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377850.P14551492886905901967

`A375510(A375779(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A377850

/-- `A375510(A375779(n+1))` -/
def P14551492886905901967.Spec : Prop :=
  ∀ n, P14551492886905901967.a n = A377850 (n + 1)

theorem P14551492886905901967.correct : P14551492886905901967.Spec := by
  intro n
  simp only [A377850, Nat.add_sub_cancel]

end A377850

/-!
# A377851: Smallest multiplier which can complete the square for n-polygonal numbers, together with a constant offset.

The programs for A377851, the canonical program `A377851.P3394216349372385044` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377851 has offset 3).

The definition of A377851 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377851.P3394216349372385044

`8*(n+1)/gcd(n+3, 4)²`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377851

/-- `8*(n+1)/gcd(n+3, 4)²` -/
def P3394216349372385044.Spec : Prop :=
  ∀ n, P3394216349372385044.a n = (A377851 (n + 3) : ℚ)

end A377851

/-! ## A377851.P5848027632736382823

`ogf((8+x+24x^2+8x^3+24x^4+x^5+8x^6)/(1-2x^4+x^8))`
-/

namespace A377851.P5848027632736382823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 1, 24, 8, 24, 1, 8] [1, 0, 0, 0, -2, 0, 0, 0, 1] n

end

end A377851.P5848027632736382823

namespace A377851

/-- `ogf((8+x+24x^2+8x^3+24x^4+x^5+8x^6)/(1-2x^4+x^8))` -/
def P5848027632736382823.Spec : Prop :=
  ∀ n, P5848027632736382823.a n = A377851 (n + 3)

end A377851

/-! ## A377851.P10485505901864907197

`lcm((n+3)², Δ[(2*n+1)²])/(n+3)²`
-/

namespace A377851.P10485505901864907197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((n + 3) ^ 2 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / ((n + 3) ^ 2 : ℚ)

end

end A377851.P10485505901864907197

namespace A377851

/-- `lcm((n+3)², Δ[(2*n+1)²])/(n+3)²` -/
def P10485505901864907197.Spec : Prop :=
  ∀ n, P10485505901864907197.a n = (A377851 (n + 3) : ℚ)

end A377851

/-! ## A377851.P1866513800634538428

`A010685(n+1)*A188167(n+1)`
-/

namespace A377851.P1866513800634538428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 (n + 1) * A188167 (n + 1)

end

end A377851.P1866513800634538428

namespace A377851

/-- `A010685(n+1)*A188167(n+1)` -/
def P1866513800634538428.Spec : Prop :=
  ∀ n, P1866513800634538428.a n = A377851 (n + 3)

end A377851

/-! ## A377851.P16404195045524333515

`(A246943(n+1)+A246943(n+1))/A138191(n+1)`
-/

namespace A377851.P16404195045524333515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246943 (n + 1) + A246943 (n + 1) : ℚ) / (A138191 (n + 1) : ℚ)

end

end A377851.P16404195045524333515

namespace A377851

/-- `(A246943(n+1)+A246943(n+1))/A138191(n+1)` -/
def P16404195045524333515.Spec : Prop :=
  ∀ n, P16404195045524333515.a n = (A377851 (n + 3) : ℚ)

end A377851

/-! ## A377851.P16713207072282274531

`(A246943(n+1)+A246943(n+1))/A236398(n+2)`
-/

namespace A377851.P16713207072282274531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246943 (n + 1) + A246943 (n + 1) : ℚ) / (A236398 (n + 2) : ℚ)

end

end A377851.P16713207072282274531

namespace A377851

/-- `(A246943(n+1)+A246943(n+1))/A236398(n+2)` -/
def P16713207072282274531.Spec : Prop :=
  ∀ n, P16713207072282274531.a n = (A377851 (n + 3) : ℚ)

end A377851

/-! ## A377851.P7949744074921159125

`A195161(A064680(n+1))`
-/

namespace A377851.P7949744074921159125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195161 (A064680 (n + 1)).toNat

end

end A377851.P7949744074921159125

namespace A377851

/-- `A195161(A064680(n+1))` -/
def P7949744074921159125.Spec : Prop :=
  ∀ n, P7949744074921159125.a n = A377851 (n + 3)

end A377851

/-! ## A377851.P15544096888212221261

`A022998(A246943(n+1))`
-/

namespace A377851.P15544096888212221261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (A246943 (n + 1)).toNat

end

end A377851.P15544096888212221261

namespace A377851

/-- `A022998(A246943(n+1))` -/
def P15544096888212221261.Spec : Prop :=
  ∀ n, P15544096888212221261.a n = A377851 (n + 3)

end A377851

/-! ## A377851.P4464994315243293263

`A246943(2*A246943(n+1))`
-/

namespace A377851.P4464994315243293263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246943 (2 * A246943 (n + 1)).toNat

end

end A377851.P4464994315243293263

namespace A377851

/-- `A246943(2*A246943(n+1))` -/
def P4464994315243293263.Spec : Prop :=
  ∀ n, P4464994315243293263.a n = A377851 (n + 3)

end A377851

/-!
# A377852: Triangle T(n,k) read by rows in which n-th row lists in increasing order all multiplicative partitions mu of n whose sum is also n (with factors >= 1), encoded as Product_{j in mu} prime(j); n>=1, 1<=k<=A001055(n).

The programs for A377852, there is no canonical definition to state claims against.
-/

/-! ## A377852.P3395717036318978158

`A185974(eq[A036042(n), A118851(n)])`
-/

namespace A377852.P3395717036318978158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185974 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A377852.P3395717036318978158

/-!
# A377854: Achilles numbers whose squarefree kernel is a primorial.

The programs for A377854, there is no canonical definition to state claims against.
-/

/-! ## A377854.P4150212327379485275

`∪[A378002(n+1), A386433(n+1)]`
-/

namespace A377854.P4150212327379485275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P4150212327379485275

/-! ## A377854.P1502632880351876121

`∩[A055932(n+1), A378859(n+1)]`
-/

namespace A377854.P1502632880351876121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378859 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P1502632880351876121

/-! ## A377854.P9488278044033350658

`∩[A363814(n+1), A378859(n+1)]`
-/

namespace A377854.P9488278044033350658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378859 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P9488278044033350658

/-! ## A377854.P11527605990273222706

`∩[A369374(n+1), A378859(n+1)]`
-/

namespace A377854.P11527605990273222706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378859 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P11527605990273222706

/-! ## A377854.P13344747636118108064

`∩[A378859(n+1), A387901(n+1)]`
-/

namespace A377854.P13344747636118108064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P13344747636118108064

/-! ## A377854.P17034203785319400205

`∩[A378859(n+1), A398301(n+1)]`
-/

namespace A377854.P17034203785319400205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P17034203785319400205

/-! ## A377854.P16697986032645773590

`∩[A055932(n+1), A390952(n+1)]`
-/

namespace A377854.P16697986032645773590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P16697986032645773590

/-! ## A377854.P11892585723971188783

`∩[A066312(n+1), A390952(n+1)]`
-/

namespace A377854.P11892585723971188783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P11892585723971188783

/-! ## A377854.P10800420772108415086

`∩[A363814(n+1), A390952(n+1)]`
-/

namespace A377854.P10800420772108415086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P10800420772108415086

/-! ## A377854.P9440530731929144931

`∩[A369374(n+1), A390952(n+1)]`
-/

namespace A377854.P9440530731929144931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P9440530731929144931

/-! ## A377854.P4803703872478902741

`∩[A387901(n+1), A390952(n+1)]`
-/

namespace A377854.P4803703872478902741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P4803703872478902741

/-! ## A377854.P3173483864383245278

`∩[A390952(n+1), A398301(n+1)]`
-/

namespace A377854.P3173483864383245278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390952 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P3173483864383245278

/-! ## A377854.P10504193744802377469

`∩[A052486(n+1), A055932(n+1)]`
-/

namespace A377854.P10504193744802377469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P10504193744802377469

/-! ## A377854.P13014997078754905822

`∩[A052486(n+1), A363814(n+1)]`
-/

namespace A377854.P13014997078754905822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P13014997078754905822

/-! ## A377854.P3561165322880558594

`∩[A052486(n+1), A369374(n+1)]`
-/

namespace A377854.P3561165322880558594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369374 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P3561165322880558594

/-! ## A377854.P15624353767962681623

`∩[A052486(n+1), A387901(n+1)]`
-/

namespace A377854.P15624353767962681623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P15624353767962681623

/-! ## A377854.P733974836663925907

`∩[A052486(n+1), A398301(n+1)]`
-/

namespace A377854.P733974836663925907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P733974836663925907

/-! ## A377854.P12583184972889425492

`∩[A052486(n+1), A304450(n+1)]`
-/

namespace A377854.P12583184972889425492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P12583184972889425492

/-! ## A377854.P16796886485581533466

`∩[A102834(n+1), A304450(n+1)]`
-/

namespace A377854.P16796886485581533466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P16796886485581533466

/-! ## A377854.P11208819559481193656

`∩[A216426(n+1), A304450(n+1)]`
-/

namespace A377854.P11208819559481193656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377854.P11208819559481193656

/-!
# A377855: Cogrowth sequence of the 16-element group C4:C4 = <S,T | S^4, T^4, STST^3>.

The programs for A377855, the canonical program `A377855.P17583073578526589575` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377855 has offset 0).

The definition of A377855 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377855.P17583073578526589575

`ogf((1-2x-2x^2-6x^3-12x^4)/(1-2x-4x^2-8x^3-32x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377855

/-- `ogf((1-2x-2x^2-6x^3-12x^4)/(1-2x-4x^2-8x^3-32x^4))` -/
def P17583073578526589575.Spec : Prop :=
  ∀ n, P17583073578526589575.a n = A377855 n

theorem P17583073578526589575.correct : P17583073578526589575.Spec := by
  intro n
  simp only [A377855]

end A377855

/-! ## A377855.P12249923741431882035

`and(A192420(A048631(n)), A295022(n+1))`
-/

namespace A377855.P12249923741431882035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A192420 (A048631 n).toNat) (A295022 (n + 1))

end

end A377855.P12249923741431882035

namespace A377855

/-- `and(A192420(A048631(n)), A295022(n+1))` -/
def P12249923741431882035.Spec : Prop :=
  ∀ n, P12249923741431882035.a n = A377855 n

end A377855

/-!
# A377857: Number of subwords of the form UUUD in nondecreasing Dyck paths of length 2n.

The programs for A377857, the canonical program `A377857.P1123388521160344201` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377857 has offset 0).

The definition of A377857 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377857.P1123388521160344201

`ogf((x^3-x^4-x^5+x^6)/(1-6x+11x^2-6x^3+x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377857

/-- `ogf((x^3-x^4-x^5+x^6)/(1-6x+11x^2-6x^3+x^4))` -/
def P1123388521160344201.Spec : Prop :=
  ∀ n, P1123388521160344201.a n = A377857 n

theorem P1123388521160344201.correct : P1123388521160344201.Spec := by
  intro n
  simp only [A377857]

end A377857

/-! ## A377857.P783299892598954245

`A085860(A121156(n+10))`
-/

namespace A377857.P783299892598954245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085860 (A121156 (n + 10)).toNat

end

end A377857.P783299892598954245

namespace A377857

/-- `A085860(A121156(n+10))` -/
def P783299892598954245.Spec : Prop :=
  ∀ n, P783299892598954245.a n = A377857 n

end A377857

/-! ## A377857.P4567949421409753034

`A318229(n+1)-A011782(n)`
-/

namespace A377857.P4567949421409753034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318229 (n + 1) - A011782 n

end

end A377857.P4567949421409753034

namespace A377857

/-- `A318229(n+1)-A011782(n)` -/
def P4567949421409753034.Spec : Prop :=
  ∀ n, P4567949421409753034.a n = A377857 n

end A377857

/-! ## A377857.P12711556404202815067

`∑[A054897(A054897(3^(n+1)))]`
-/

namespace A377857.P12711556404202815067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054897 (A054897 (3 ^ (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377857.P12711556404202815067

namespace A377857

/-- `∑[A054897(A054897(3^(n+1)))]` -/
def P12711556404202815067.Spec : Prop :=
  ∀ n, P12711556404202815067.a n = A377857 n

end A377857

/-!
# A377858: a(n) = Sum_{k=1..n} tan(k*Pi/(1+2*n))^4.

The programs for A377858, the canonical program `A377858.P16831755507497244394` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377858 has offset 0).

The definition of A377858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377858.P16831755507497244394

`ogf((9x+45x^2+11x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377858

/-- `ogf((9x+45x^2+11x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P16831755507497244394.Spec : Prop :=
  ∀ n, P16831755507497244394.a n = A377858 n

theorem P16831755507497244394.correct : P16831755507497244394.Spec := by
  intro n
  simp only [A377858]

end A377858

/-! ## A377858.P14016511264235908881

`n*(2*n+1)*(4*n²+6*n-1)/3`
-/

namespace A377858.P14016511264235908881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (2 * n + 1) : ℤ) * ((4 * n ^ 2 + 6 * n : ℤ) - 1) : ℚ) / 3

end

end A377858.P14016511264235908881

namespace A377858

/-- `n*(2*n+1)*(4*n²+6*n-1)/3` -/
def P14016511264235908881.Spec : Prop :=
  ∀ n, P14016511264235908881.a n = (A377858 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14016511264235908881.correct : P14016511264235908881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377858, Nat.add_sub_cancel, A377858.P14016511264235908881.a, A377858.P16831755507497244394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A377858

/-! ## A377858.P12425336976801092239

`∑[8*C(2*n+1, 3)]+n`
-/

namespace A377858.P12425336976801092239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (2 * n + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A377858.P12425336976801092239

namespace A377858

/-- `∑[8*C(2*n+1, 3)]+n` -/
def P12425336976801092239.Spec : Prop :=
  ∀ n, (P12425336976801092239.a n : ℤ) = A377858 n

/-- Found by the tactic `generating_function`. -/
theorem P12425336976801092239.correct : P12425336976801092239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377858, Nat.add_sub_cancel, A377858.P12425336976801092239.f1, A377858.P12425336976801092239.a, A377858.P16831755507497244394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A377858

/-! ## A377858.P9498556120479176109

`lcm(2*n+1, (2*n+1)*(∑[(2*n)²]-n))`
-/

namespace A377858.P9498556120479176109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 * n + 1 : ℤ) ((2 * n + 1 : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)))

end

end A377858.P9498556120479176109

namespace A377858

/-- `lcm(2*n+1, (2*n+1)*(∑[(2*n)²]-n))` -/
def P9498556120479176109.Spec : Prop :=
  ∀ n, (P9498556120479176109.a n : ℤ) = A377858 n

end A377858

/-! ## A377858.P10912138214329055882

`∑[A267031(n)]-n²`
-/

namespace A377858.P10912138214329055882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267031 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A377858.P10912138214329055882

namespace A377858

/-- `∑[A267031(n)]-n²` -/
def P10912138214329055882.Spec : Prop :=
  ∀ n, P10912138214329055882.a n = A377858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10912138214329055882.correct : P10912138214329055882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377858] [A377858.P10912138214329055882.f1, A377858.P10912138214329055882.a, A377858.P16831755507497244394.a] [A267031, A267031.P197408911467712128.a]

end A377858

/-! ## A377858.P1916040168823473010

`A008911(2*n)+A002412(2*n)`
-/

namespace A377858.P1916040168823473010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 (2 * n) + A002412 (2 * n)

end

end A377858.P1916040168823473010

namespace A377858

/-- `A008911(2*n)+A002412(2*n)` -/
def P1916040168823473010.Spec : Prop :=
  ∀ n, P1916040168823473010.a n = A377858 n

end A377858

/-! ## A377858.P838959359208904746

`A326278(Δ[n²])`
-/

namespace A377858.P838959359208904746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326278 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A377858.P838959359208904746

namespace A377858

/-- `A326278(Δ[n²])` -/
def P838959359208904746.Spec : Prop :=
  ∀ n, P838959359208904746.a n = A377858 n

end A377858

/-! ## A377858.P16620349822318122752

`(2*n+1)*A064843(2*n+1)`
-/

namespace A377858.P16620349822318122752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A064843 (2 * n + 1)

end

end A377858.P16620349822318122752

namespace A377858

/-- `(2*n+1)*A064843(2*n+1)` -/
def P16620349822318122752.Spec : Prop :=
  ∀ n, P16620349822318122752.a n = A377858 n

end A377858

/-! ## A377858.P10795758196160630120

`A008911(2*n+1)-A014105(n)`
-/

namespace A377858.P10795758196160630120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 (2 * n + 1) - A014105 n

end

end A377858.P10795758196160630120

namespace A377858

/-- `A008911(2*n+1)-A014105(n)` -/
def P10795758196160630120.Spec : Prop :=
  ∀ n, P10795758196160630120.a n = A377858 n

end A377858

/-! ## A377858.P18273168871249272474

`A135503(2*n)+A071239(2*n)`
-/

namespace A377858.P18273168871249272474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135503 (2 * n) + A071239 (2 * n)

end

end A377858.P18273168871249272474

namespace A377858

/-- `A135503(2*n)+A071239(2*n)` -/
def P18273168871249272474.Spec : Prop :=
  ∀ n, P18273168871249272474.a n = A377858 n

end A377858

/-! ## A377858.P17867248294041530915

`A329523(2*n+1)-A000384(n+1)`
-/

namespace A377858.P17867248294041530915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329523 (2 * n + 1) - A000384 (n + 1)

end

end A377858.P17867248294041530915

namespace A377858

/-- `A329523(2*n+1)-A000384(n+1)` -/
def P17867248294041530915.Spec : Prop :=
  ∀ n, P17867248294041530915.a n = A377858 n

end A377858

/-! ## A377858.P2515928778220604945

`A002418(2*n)-A000332(2*n+1)`
-/

namespace A377858.P2515928778220604945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002418 (2 * n) - A000332 (2 * n + 1)

end

end A377858.P2515928778220604945

namespace A377858

/-- `A002418(2*n)-A000332(2*n+1)` -/
def P2515928778220604945.Spec : Prop :=
  ∀ n, P2515928778220604945.a n = A377858 n

end A377858

/-! ## A377858.P4056835225754316305

`A008911(2*n+1)-A000217(2*n)`
-/

namespace A377858.P4056835225754316305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008911 (2 * n + 1) - A000217 (2 * n)

end

end A377858.P4056835225754316305

namespace A377858

/-- `A008911(2*n+1)-A000217(2*n)` -/
def P4056835225754316305.Spec : Prop :=
  ∀ n, P4056835225754316305.a n = A377858 n

end A377858

/-! ## A377858.P7291740465034791601

`A000537(2*n)-A034827(2*n+1)`
-/

namespace A377858.P7291740465034791601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000537 (2 * n) - A034827 (2 * n + 1)

end

end A377858.P7291740465034791601

namespace A377858

/-- `A000537(2*n)-A034827(2*n+1)` -/
def P7291740465034791601.Spec : Prop :=
  ∀ n, P7291740465034791601.a n = A377858 n

end A377858

/-! ## A377858.P13421404984100515244

`A153978(2*n+1)-A006007(2*n)`
-/

namespace A377858.P13421404984100515244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153978 (2 * n + 1) - A006007 (2 * n)

end

end A377858.P13421404984100515244

namespace A377858

/-- `A153978(2*n+1)-A006007(2*n)` -/
def P13421404984100515244.Spec : Prop :=
  ∀ n, P13421404984100515244.a n = A377858 n

end A377858

/-! ## A377858.P5884494199840712420

`A000217(2*n)²-A034827(2*n+1)`
-/

namespace A377858.P5884494199840712420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n) ^ 2 - A034827 (2 * n + 1)

end

end A377858.P5884494199840712420

namespace A377858

/-- `A000217(2*n)²-A034827(2*n+1)` -/
def P5884494199840712420.Spec : Prop :=
  ∀ n, P5884494199840712420.a n = A377858 n

end A377858

/-! ## A377858.P15849688139737256415

`A007290(2*n+1)+A006325(2*n+1)`
-/

namespace A377858.P15849688139737256415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007290 (2 * n + 1) + A006325 (2 * n + 1)

end

end A377858.P15849688139737256415

namespace A377858

/-- `A007290(2*n+1)+A006325(2*n+1)` -/
def P15849688139737256415.Spec : Prop :=
  ∀ n, P15849688139737256415.a n = A377858 n

end A377858

/-! ## A377858.P14371879717908165499

`A050297(2*n+1)+A002415(2*n+1)`
-/

namespace A377858.P14371879717908165499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050297 (2 * n + 1) + A002415 (2 * n + 1)

end

end A377858.P14371879717908165499

namespace A377858

/-- `A050297(2*n+1)+A002415(2*n+1)` -/
def P14371879717908165499.Spec : Prop :=
  ∀ n, P14371879717908165499.a n = A377858 n

end A377858

/-! ## A377858.P5732549878591364079

`A117662(2*n+1)+A002415(2*n+1)`
-/

namespace A377858.P5732549878591364079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117662 (2 * n + 1) + A002415 (2 * n + 1)

end

end A377858.P5732549878591364079

namespace A377858

/-- `A117662(2*n+1)+A002415(2*n+1)` -/
def P5732549878591364079.Spec : Prop :=
  ∀ n, P5732549878591364079.a n = A377858 n

end A377858

/-! ## A377858.P16046339149386504137

`A329523(2*n+1)-A000217(2*n+1)`
-/

namespace A377858.P16046339149386504137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329523 (2 * n + 1) - A000217 (2 * n + 1)

end

end A377858.P16046339149386504137

namespace A377858

/-- `A329523(2*n+1)-A000217(2*n+1)` -/
def P16046339149386504137.Spec : Prop :=
  ∀ n, P16046339149386504137.a n = A377858 n

end A377858

/-!
# A377859: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x) * exp(x) ).

The programs for A377859, there is no canonical definition to state claims against.
-/

/-! ## A377859.P13156372849219927696

`A327917(A176738(n))`
-/

namespace A377859.P13156372849219927696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327917 (A176738 n).toNat

end

end A377859.P13156372849219927696

/-! ## A377859.P10602159276335579350

`A373095(A302109(n))`
-/

namespace A377859.P10602159276335579350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373095 (A302109 n).toNat

end

end A377859.P10602159276335579350

/-!
# A377860: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x)^2 * exp(x) ).

The programs for A377860, there is no canonical definition to state claims against.
-/

/-! ## A377860.P2915726040482839298

`A364099(n!²)`
-/

namespace A377860.P2915726040482839298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364099 (Nat.factorial n ^ 2)

end

end A377860.P2915726040482839298

/-!
# A377861: Expansion of e.g.f. (1/x) * Series_Reversion( x * (1 - x)^3 * exp(x) ).

The programs for A377861, there is no canonical definition to state claims against.
-/

/-! ## A377861.P10775550883126238114

`A292658(A360474(n))+row(n)`
-/

namespace A377861.P10775550883126238114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292658 (A360474 n).toNat + (SequenceMachineLib.triRow n : ℤ)

end

end A377861.P10775550883126238114

/-!
# A377863: Numbers missing from A377862.

The programs for A377863, there is no canonical definition to state claims against.
-/

/-! ## A377863.P1123385941053498704

`lt[A377896(n+1), 1]+1`
-/

namespace A377863.P1123385941053498704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377896 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377863.P1123385941053498704

/-! ## A377863.P16857487724805491814

`2+A228100(A000272(n))*a(n-1)` with `a(0)=30`
-/

namespace A377863.P16857487724805491814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30] fun n a =>
  2 + A228100 (A000272 n).toNat * a (n - 1)

end

end A377863.P16857487724805491814

/-!
# A377864: Largest divisor of 2n-1 less than or equal to sqrt(2n-1).

The programs for A377864, there is no canonical definition to state claims against.
-/

/-! ## A377864.P6181779167211522793

`A377499(n+1)-A219695(n+1)`
-/

namespace A377864.P6181779167211522793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377499 (n + 1) - A219695 (n + 1)

end

end A377864.P6181779167211522793

/-! ## A377864.P10238217037359840004

`A033676(2*n+1)`
-/

namespace A377864.P10238217037359840004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (2 * n + 1)

end

end A377864.P10238217037359840004

/-! ## A377864.P14678736948824139002

`Δ[n²]/A377865(n+1)`
-/

namespace A377864.P14678736948824139002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (A377865 (n + 1) : ℚ)

end

end A377864.P14678736948824139002

/-! ## A377864.P16377335823915599793

`A366519(Δ[n²])`
-/

namespace A377864.P16377335823915599793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366519 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A377864.P16377335823915599793

/-! ## A377864.P14393928035341633631

`A033676(record[xor(1, n)])`
-/

namespace A377864.P14393928035341633631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A377864.P14393928035341633631

/-! ## A377864.P6694701323394721438

`A162348(1+n*4)`
-/

namespace A377864.P6694701323394721438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (1 + n * 4)

end

end A377864.P6694701323394721438

/-! ## A377864.P3918256072537353077

`(2*n+1)/A033677(2*n+1)`
-/

namespace A377864.P3918256072537353077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (A033677 (2 * n + 1) : ℚ)

end

end A377864.P3918256072537353077

/-! ## A377864.P1920394994938629735

`A033677(2*n+1)-A056737(2*n+1)`
-/

namespace A377864.P1920394994938629735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (2 * n + 1) - A056737 (2 * n + 1)

end

end A377864.P1920394994938629735

/-! ## A377864.P16711047168734942095

`sqrt(A366523((2*n+1)²))`
-/

namespace A377864.P16711047168734942095
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A366523 ((2 * n + 1) ^ 2) : ℝ)

end

end A377864.P16711047168734942095

/-!
# A377865: Smallest divisor of 2n-1 greater than or equal to sqrt(2n-1).

The programs for A377865, there is no canonical definition to state claims against.
-/

/-! ## A377865.P5289298462719702146

`A377499(n+1)+A219695(n+1)`
-/

namespace A377865.P5289298462719702146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377499 (n + 1) + A219695 (n + 1)

end

end A377865.P5289298462719702146

/-! ## A377865.P16829024612381057835

`A033677(2*n+1)`
-/

namespace A377865.P16829024612381057835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (2 * n + 1)

end

end A377865.P16829024612381057835

/-! ## A377865.P11857692567209250109

`Δ[n²]/A377864(n+1)`
-/

namespace A377865.P11857692567209250109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (A377864 (n + 1) : ℚ)

end

end A377865.P11857692567209250109

/-! ## A377865.P10217910293830408057

`A033677(record[xor(1, n)])`
-/

namespace A377865.P10217910293830408057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A377865.P10217910293830408057

/-! ## A377865.P10504774731367366312

`A162348(2+n*4)`
-/

namespace A377865.P10504774731367366312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 + n * 4)

end

end A377865.P10504774731367366312

/-! ## A377865.P5682190436344815413

`Δ[n²]/A033676(Δ[n²])`
-/

namespace A377865.P5682190436344815413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (A033676 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℚ)

end

end A377865.P5682190436344815413

/-! ## A377865.P8750330249909994081

`A248835(2*n+1)-(2*n+1)`
-/

namespace A377865.P8750330249909994081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248835 (2 * n + 1) - (2 * n + 1 : ℤ)

end

end A377865.P8750330249909994081

/-! ## A377865.P4818758615344441296

`2*n+1-A398341(2*n+1)`
-/

namespace A377865.P4818758615344441296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A398341 (2 * n + 1)

end

end A377865.P4818758615344441296

/-! ## A377865.P2350032255323414643

`(2*n+1)/A366519(2*n+1)`
-/

namespace A377865.P2350032255323414643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (A366519 (2 * n + 1) : ℚ)

end

end A377865.P2350032255323414643

/-! ## A377865.P9196025461707708384

`A377864(n+1)+A056737(2*n+1)`
-/

namespace A377865.P9196025461707708384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377864 (n + 1) + A056737 (2 * n + 1)

end

end A377865.P9196025461707708384

/-! ## A377865.P13805883591745306647

`A361565(2*n+1)+A219695(n+1)`
-/

namespace A377865.P13805883591745306647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361565 (2 * n + 1) + A219695 (n + 1)

end

end A377865.P13805883591745306647

/-! ## A377865.P13363272228931372862

`A063655(2*n+1)-A377864(n+1)`
-/

namespace A377865.P13363272228931372862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (2 * n + 1) - A377864 (n + 1)

end

end A377865.P13363272228931372862

/-! ## A377865.P7510293297445724719

`A063655(2*n+1)-A033676(2*n+1)`
-/

namespace A377865.P7510293297445724719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (2 * n + 1) - A033676 (2 * n + 1)

end

end A377865.P7510293297445724719

/-!
# A377866: Number of subwords of the form DUUD or DDUUD in nondecreasing Dyck paths of length 2n.

The programs for A377866, the canonical program `A377866.P4229993940463870278` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377866 has offset 0).

The definition of A377866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377866.P4229993940463870278

`ogf((x^3-x^4-x^5)/(1-6x+11x^2-6x^3+x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377866

/-- `ogf((x^3-x^4-x^5)/(1-6x+11x^2-6x^3+x^4))` -/
def P4229993940463870278.Spec : Prop :=
  ∀ n, P4229993940463870278.a n = A377866 n

theorem P4229993940463870278.correct : P4229993940463870278.Spec := by
  intro n
  simp only [A377866]

end A377866

/-! ## A377866.P11288015747233166131

`A010049(2*A289207(n))`
-/

namespace A377866.P11288015747233166131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (2 * A289207 n).toNat

end

end A377866.P11288015747233166131

namespace A377866

/-- `A010049(2*A289207(n))` -/
def P11288015747233166131.Spec : Prop :=
  ∀ n, P11288015747233166131.a n = A377866 n

end A377866

/-! ## A377866.P14864775893735138861

`∑[∑[A135663(A294506(n))]]`
-/

namespace A377866.P14864775893735138861
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135663 (A294506 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377866.P14864775893735138861

namespace A377866

/-- `∑[∑[A135663(A294506(n))]]` -/
def P14864775893735138861.Spec : Prop :=
  ∀ n, P14864775893735138861.a n = A377866 n

end A377866

/-! ## A377866.P2495182184689090735

`∑[floor(A083382(A090857(n))/3)]`
-/

namespace A377866.P2495182184689090735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A083382 (A090857 n).toNat : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377866.P2495182184689090735

namespace A377866

/-- `∑[floor(A083382(A090857(n))/3)]` -/
def P2495182184689090735.Spec : Prop :=
  ∀ n, P2495182184689090735.a n = A377866 n

end A377866

/-!
# A377867: Number of subwords of the form DDDD in nondecreasing Dyck paths of length 2n.

The programs for A377867, the canonical program `A377867.P3966935887566961656` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377867 has offset 0).

The definition of A377867 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377867.P3966935887566961656

`ogf((x^4-3x^5+2x^6+x^8)/(1-10x+39x^2-74x^3+69x^4-28x^5+4x^6))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377867

/-- `ogf((x^4-3x^5+2x^6+x^8)/(1-10x+39x^2-74x^3+69x^4-28x^5+4x^6))` -/
def P3966935887566961656.Spec : Prop :=
  ∀ n, P3966935887566961656.a n = A377867 n

theorem P3966935887566961656.correct : P3966935887566961656.Spec := by
  intro n
  simp only [A377867]

end A377867

/-! ## A377867.P5103437993701137449

`A377679(n)-A378383(n)`
-/

namespace A377867.P5103437993701137449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377679 n - A378383 n

end

end A377867.P5103437993701137449

namespace A377867

/-- `A377679(n)-A378383(n)` -/
def P5103437993701137449.Spec : Prop :=
  ∀ n, P5103437993701137449.a n = A377867 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5103437993701137449.correct : P5103437993701137449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377867, Nat.add_sub_cancel, A377867.P5103437993701137449.a, A377867.P3966935887566961656.a, A377679, A377679.P9781997931126508745.a, A378383, A378383.P11341661492518621237.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 0, 1, -3, 2, 0, 1] [1, -10, 39, -74, 69, -28, 4] [1] [1, -10, 39, -74, 69, -28, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 1, -5, 8, -5, 2, -1] [1, -10, 39, -74, 69, -28, 4] [1] [1, -10, 39, -74, 69, -28, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 1, -2, 1, -1] [1, -8, 23, -28, 13, -2] [1, -2] [1, -10, 39, -74, 69, -28, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377867

/-! ## A377867.P889131964190935240

`A066810((n-2)^A290342(n))`
-/

namespace A377867.P889131964190935240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066810 (SequenceMachineLib.roundAway (((n : ℤ) - 2 : ℚ) ^ (A290342 n : ℤ))).toNat

end

end A377867.P889131964190935240

namespace A377867

/-- `A066810((n-2)^A290342(n))` -/
def P889131964190935240.Spec : Prop :=
  ∀ n, P889131964190935240.a n = A377867 n

end A377867

/-! ## A377867.P2707485728217629524

`A085810(A077739(n+1))-A122367(n)`
-/

namespace A377867.P2707485728217629524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085810 (A077739 (n + 1)).toNat - A122367 n

end

end A377867.P2707485728217629524

namespace A377867

/-- `A085810(A077739(n+1))-A122367(n)` -/
def P2707485728217629524.Spec : Prop :=
  ∀ n, P2707485728217629524.a n = A377867 n

end A377867

/-!
# A377868: a(n) = A359550(A276085(n)), where A359550 is multiplicative with a(p^e) = 1 if p > e, otherwise 0, and A276085 is fully additive with a(p) = p#/p.

The programs for A377868, there is no canonical definition to state claims against.
-/

/-! ## A377868.P6567933768542197949

`Δ[fp[A377869(n+1)]]`
-/

namespace A377868.P6567933768542197949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377868.P6567933768542197949

/-! ## A377868.P6615486336219403748

`char[A377869(1+n)-1]`
-/

namespace A377868.P6615486336219403748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A377868.P6615486336219403748

/-! ## A377868.P3607397003841918249

`1-char[A377873(1+n)-1]`
-/

namespace A377868.P3607397003841918249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377873 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A377868.P3607397003841918249

/-! ## A377868.P17031235892267427029

`A112470(A083345(n+1))%2`
-/

namespace A377868.P17031235892267427029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112470 (A083345 (n + 1)).toNat) 2

end

end A377868.P17031235892267427029

/-! ## A377868.P11925341286538605054

`A000035(77*A083345(n+1))`
-/

namespace A377868.P11925341286538605054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (77 * A083345 (n + 1)).toNat

end

end A377868.P11925341286538605054

/-! ## A377868.P2044141612389314736

`and(A083345(n+1), A172196(n))`
-/

namespace A377868.P2044141612389314736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A172196 n)

end

end A377868.P2044141612389314736

/-! ## A377868.P16001473859270109238

`and(A083345(n+1), A084508(n))`
-/

namespace A377868.P16001473859270109238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A084508 n)

end

end A377868.P16001473859270109238

/-! ## A377868.P9797580088997575145

`and(A083345(n+1), A092896(n))`
-/

namespace A377868.P9797580088997575145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A092896 n)

end

end A377868.P9797580088997575145

/-! ## A377868.P11076630650041868872

`and(A001576(n), A083345(n+1))`
-/

namespace A377868.P11076630650041868872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001576 n) (A083345 (n + 1))

end

end A377868.P11076630650041868872

/-! ## A377868.P16706977659556917768

`and(A020515(n), A083345(n+1))`
-/

namespace A377868.P16706977659556917768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020515 n) (A083345 (n + 1))

end

end A377868.P16706977659556917768

/-! ## A377868.P6871087550546749230

`and(A028400(n), A083345(n+1))`
-/

namespace A377868.P6871087550546749230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A028400 n) (A083345 (n + 1))

end

end A377868.P6871087550546749230

/-! ## A377868.P17778855282604579070

`and(A052539(n), A083345(n+1))`
-/

namespace A377868.P17778855282604579070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052539 n) (A083345 (n + 1))

end

end A377868.P17778855282604579070

/-! ## A377868.P271698107435021106

`and(A083345(n+1), A188129(n))`
-/

namespace A377868.P271698107435021106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A188129 n)

end

end A377868.P271698107435021106

/-! ## A377868.P15870033792567717856

`and(A001576(n), A373377(n+1))`
-/

namespace A377868.P15870033792567717856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001576 n) (A373377 (n + 1))

end

end A377868.P15870033792567717856

/-! ## A377868.P8646154035188455392

`and(A001576(n), A373485(n+1))`
-/

namespace A377868.P8646154035188455392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001576 n) (A373485 (n + 1))

end

end A377868.P8646154035188455392

/-! ## A377868.P12658003666931831566

`and(A020515(n), A373377(n+1))`
-/

namespace A377868.P12658003666931831566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020515 n) (A373377 (n + 1))

end

end A377868.P12658003666931831566

/-! ## A377868.P16736303147566049854

`and(A020515(n), A373485(n+1))`
-/

namespace A377868.P16736303147566049854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020515 n) (A373485 (n + 1))

end

end A377868.P16736303147566049854

/-! ## A377868.P16370029241491046695

`and(A083345(n+1), A085601(n))`
-/

namespace A377868.P16370029241491046695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A085601 n)

end

end A377868.P16370029241491046695

/-! ## A377868.P17706631266597957990

`and(A083345(n+1), A087289(n))`
-/

namespace A377868.P17706631266597957990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083345 (n + 1)) (A087289 n)

end

end A377868.P17706631266597957990

/-!
# A377869: Numbers k such that A276085(k) has no divisors of the form p^p, where A276085 is fully additive with a(p) = p#/p.

The programs for A377869, there is no canonical definition to state claims against.
-/

/-! ## A377869.P12696685842357181451

`lt[0, A377868(n+1)]+1`
-/

namespace A377869.P12696685842357181451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A377869.P12696685842357181451

/-! ## A377869.P13984330620607078839

`eq[1, A377868(1+n)]+1`
-/

namespace A377869.P13984330620607078839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377869.P13984330620607078839

/-! ## A377869.P13177344604825997627

`comp[A377873(1+n)-1]+1`
-/

namespace A377869.P13177344604825997627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377873 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377869.P13177344604825997627

/-! ## A377869.P6222629894416713049

`filter[A344180(n), A377868(#)]`
-/

namespace A377869.P6222629894416713049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377869.P6222629894416713049

/-! ## A377869.P3535576640324692733

`lt[0, A377868(A028310(n))]`
-/

namespace A377869.P3535576640324692733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A377869.P3535576640324692733

/-! ## A377869.P12427911799314835659

`eq[1, A377868(A000007(n)+n)]`
-/

namespace A377869.P12427911799314835659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377869.P12427911799314835659

/-! ## A377869.P12972958877417480549

`filter[A092942(n+1), A377868(#)]`
-/

namespace A377869.P12972958877417480549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377869.P12972958877417480549

/-! ## A377869.P17884093059658960599

`filter[A152271(n), A377868(#)]`
-/

namespace A377869.P17884093059658960599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377869.P17884093059658960599

/-! ## A377869.P364552278117721784

`filter[A158416(n), A377868(#)]`
-/

namespace A377869.P364552278117721784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377869.P364552278117721784

/-! ## A377869.P16369247003531312478

`filter[A144112(2*n+1), A377868(#)]`
-/

namespace A377869.P16369247003531312478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377869.P16369247003531312478

/-! ## A377869.P10737758796274160279

`filter[A144112(2*n+1), A377874(#)]`
-/

namespace A377869.P10737758796274160279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377874 (f1 j).toNat = 1) n)

end

end A377869.P10737758796274160279

/-!
# A377870: a(n) = A359550(n) * A359550(A276085(n)), where A359550 is multiplicative with a(p^e) = 1 if p > e, otherwise 0, and A276085 is fully additive with a(p) = p#/p.

The programs for A377870, the canonical program `A377870.P27424763897698138` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377870 has offset 1).

The definition of A377870 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, A359550, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A377870.P4419140728145061557

`A359550(n+1)*A377868(n+1)`
-/

namespace A377870.P4419140728145061557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (n + 1) * A377868 (n + 1)

end

end A377870.P4419140728145061557

namespace A377870

/-- `A359550(n+1)*A377868(n+1)` -/
def P4419140728145061557.Spec : Prop :=
  ∀ n, P4419140728145061557.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P27424763897698138

`A359550(n+1)*A359550(A276085(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A377870

/-- `A359550(n+1)*A359550(A276085(n+1))` -/
def P27424763897698138.Spec : Prop :=
  ∀ n, P27424763897698138.a n = A377870 (n + 1)

theorem P27424763897698138.correct : P27424763897698138.Spec := by
  intro n
  simp only [A377870, Nat.add_sub_cancel]

end A377870

/-! ## A377870.P14128959630980092448

`Δ[A377983(n)]`
-/

namespace A377870.P14128959630980092448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377983 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377870.P14128959630980092448

namespace A377870

/-- `Δ[A377983(n)]` -/
def P14128959630980092448.Spec : Prop :=
  ∀ n, P14128959630980092448.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P12146518579601885988

`Δ[fp[A377871(n+1)]]`
-/

namespace A377870.P12146518579601885988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377871 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377870.P12146518579601885988

namespace A377870

/-- `Δ[fp[A377871(n+1)]]` -/
def P12146518579601885988.Spec : Prop :=
  ∀ n, P12146518579601885988.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P2353702559606659862

`char[fp[A377983(n+1)]]`
-/

namespace A377870.P2353702559606659862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377983 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A377870.P2353702559606659862

namespace A377870

/-- `char[fp[A377983(n+1)]]` -/
def P2353702559606659862.Spec : Prop :=
  ∀ n, (P2353702559606659862.a n : ℤ) = A377870 (n + 1)

end A377870

/-! ## A377870.P11695666172785729585

`A377983(n+1)-A377983(n)`
-/

namespace A377870.P11695666172785729585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377983 (n + 1) - A377983 n

end

end A377870.P11695666172785729585

namespace A377870

/-- `A377983(n+1)-A377983(n)` -/
def P11695666172785729585.Spec : Prop :=
  ∀ n, P11695666172785729585.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P3328307205297730490

`A359550((n+1)*A377868(n+1))`
-/

namespace A377870.P3328307205297730490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 ((n + 1 : ℤ) * A377868 (n + 1)).toNat

end

end A377870.P3328307205297730490

namespace A377870

/-- `A359550((n+1)*A377868(n+1))` -/
def P3328307205297730490.Spec : Prop :=
  ∀ n, P3328307205297730490.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P10830484224127641231

`A165560(and(n+1, A347706(n+1)-1))`
-/

namespace A377870.P10830484224127641231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165560 (Int.land (n + 1 : ℤ) (A347706 (n + 1) - 1)).toNat

end

end A377870.P10830484224127641231

namespace A377870

/-- `A165560(and(n+1, A347706(n+1)-1))` -/
def P10830484224127641231.Spec : Prop :=
  ∀ n, P10830484224127641231.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P5640153002454042509

`and(A023394(n+1), A342014(n+1))`
-/

namespace A377870.P5640153002454042509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023394 (n + 1)) (A342014 (n + 1))

end

end A377870.P5640153002454042509

namespace A377870

/-- `and(A023394(n+1), A342014(n+1))` -/
def P5640153002454042509.Spec : Prop :=
  ∀ n, P5640153002454042509.a n = A377870 (n + 1)

end A377870

/-! ## A377870.P2802025097650654989

`and(A023394(n+1), A345373(n+1))`
-/

namespace A377870.P2802025097650654989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023394 (n + 1)) (A345373 (n + 1))

end

end A377870.P2802025097650654989

namespace A377870

/-- `and(A023394(n+1), A345373(n+1))` -/
def P2802025097650654989.Spec : Prop :=
  ∀ n, P2802025097650654989.a n = A377870 (n + 1)

end A377870

/-!
# A377871: Numbers k such that neither k nor A276085(k) has divisors of the form p^p, where A276085 is fully additive with a(p) = p#/p.

The programs for A377871, the canonical program `A377871.P15364490249703246391` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377871 has offset 1).

The definition of A377871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377871.P17748148504996780416

`fp[A377983(n)]`
-/

namespace A377871.P17748148504996780416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377983 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377871.P17748148504996780416

namespace A377871

/-- `fp[A377983(n)]` -/
def P17748148504996780416.Spec : Prop :=
  ∀ n, (P17748148504996780416.a n : ℤ) = A377871 (n + 1)

end A377871

/-! ## A377871.P15364490249703246391

`eq[1, A377870(1+n)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A377871

/-- `eq[1, A377870(1+n)]+1` -/
def P15364490249703246391.Spec : Prop :=
  ∀ n, (P15364490249703246391.a n : ℤ) = A377871 (n + 1)

theorem P15364490249703246391.correct : P15364490249703246391.Spec := by
  intro n
  simp only [A377871, Nat.add_sub_cancel]

end A377871

/-! ## A377871.P16506028462766300940

`∑[runs[A377870(n)+a(n-1)]]` with `a(0)=0`
-/

namespace A377871.P16506028462766300940
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A377870 n + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377871.P16506028462766300940

namespace A377871

/-- `∑[runs[A377870(n)+a(n-1)]]` -/
def P16506028462766300940.Spec : Prop :=
  ∀ n, (P16506028462766300940.a n : ℤ) = A377871 (n + 1)

end A377871

/-! ## A377871.P4926241623051289208

`filter[A344180(n), A377870(#)]`
-/

namespace A377871.P4926241623051289208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P4926241623051289208

namespace A377871

/-- `filter[A344180(n), A377870(#)]` -/
def P4926241623051289208.Spec : Prop :=
  ∀ n, P4926241623051289208.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P9816397094700882385

`filter[A235991(n+1), A377870(#)]`
-/

namespace A377871.P9816397094700882385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P9816397094700882385

namespace A377871

/-- `filter[A235991(n+1), A377870(#)]` -/
def P9816397094700882385.Spec : Prop :=
  ∀ n, P9816397094700882385.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P7119635078323547651

`filter[A359782(n+1), A377870(#)]`
-/

namespace A377871.P7119635078323547651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P7119635078323547651

namespace A377871

/-- `filter[A359782(n+1), A377870(#)]` -/
def P7119635078323547651.Spec : Prop :=
  ∀ n, P7119635078323547651.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P14036083535127427545

`filter[A368999(n+1), A377870(#)]`
-/

namespace A377871.P14036083535127427545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P14036083535127427545

namespace A377871

/-- `filter[A368999(n+1), A377870(#)]` -/
def P14036083535127427545.Spec : Prop :=
  ∀ n, P14036083535127427545.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P12316659505953638893

`filter[A373376(n+1), A377870(#)]`
-/

namespace A377871.P12316659505953638893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P12316659505953638893

namespace A377871

/-- `filter[A373376(n+1), A377870(#)]` -/
def P12316659505953638893.Spec : Prop :=
  ∀ n, P12316659505953638893.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P2869888944513502338

`filter[A377869(n+1), A359550(#)]`
-/

namespace A377871.P2869888944513502338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359550 (f1 j).toNat = 1) n)

end

end A377871.P2869888944513502338

namespace A377871

/-- `filter[A377869(n+1), A359550(#)]` -/
def P2869888944513502338.Spec : Prop :=
  ∀ n, P2869888944513502338.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P16969298912649285035

`filter[A377869(n+1), A377870(#)]`
-/

namespace A377871.P16969298912649285035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P16969298912649285035

namespace A377871

/-- `filter[A377869(n+1), A377870(#)]` -/
def P16969298912649285035.Spec : Prop :=
  ∀ n, P16969298912649285035.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P1426739218440643560

`filter[A369003(n+1), A377870(#)]`
-/

namespace A377871.P1426739218440643560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P1426739218440643560

namespace A377871

/-- `filter[A369003(n+1), A377870(#)]` -/
def P1426739218440643560.Spec : Prop :=
  ∀ n, P1426739218440643560.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P10976236779283156740

`filter[A048103(n+1), A377868(#)]`
-/

namespace A377871.P10976236779283156740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377868 (f1 j).toNat = 1) n)

end

end A377871.P10976236779283156740

namespace A377871

/-- `filter[A048103(n+1), A377868(#)]` -/
def P10976236779283156740.Spec : Prop :=
  ∀ n, P10976236779283156740.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P7959935012736969037

`filter[A048103(n+1), A377870(#)]`
-/

namespace A377871.P7959935012736969037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P7959935012736969037

namespace A377871

/-- `filter[A048103(n+1), A377870(#)]` -/
def P7959935012736969037.Spec : Prop :=
  ∀ n, P7959935012736969037.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P4041237091312590198

`∩[A048103(n+1), A377869(n+1)]`
-/

namespace A377871.P4041237091312590198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377871.P4041237091312590198

namespace A377871

/-- `∩[A048103(n+1), A377869(n+1)]` -/
def P4041237091312590198.Spec : Prop :=
  ∀ n, (P4041237091312590198.a n : ℤ) = A377871 (n + 1)

end A377871

/-! ## A377871.P8999284398035910011

`filter[A042968(n+1), A377870(#)]`
-/

namespace A377871.P8999284398035910011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P8999284398035910011

namespace A377871

/-- `filter[A042968(n+1), A377870(#)]` -/
def P8999284398035910011.Spec : Prop :=
  ∀ n, P8999284398035910011.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P11237748698311081167

`filter[A359794(n+2), A377870(#)]`
-/

namespace A377871.P11237748698311081167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359794 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P11237748698311081167

namespace A377871

/-- `filter[A359794(n+2), A377870(#)]` -/
def P11237748698311081167.Spec : Prop :=
  ∀ n, P11237748698311081167.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P11607645977108786906

`filter[A047592(n+1), A377870(#)]`
-/

namespace A377871.P11607645977108786906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047592 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P11607645977108786906

namespace A377871

/-- `filter[A047592(n+1), A377870(#)]` -/
def P11607645977108786906.Spec : Prop :=
  ∀ n, P11607645977108786906.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P5381725192300425095

`filter[A110303(n+1), A377870(#)]`
-/

namespace A377871.P5381725192300425095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P5381725192300425095

namespace A377871

/-- `filter[A110303(n+1), A377870(#)]` -/
def P5381725192300425095.Spec : Prop :=
  ∀ n, P5381725192300425095.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P5083318824699107846

`filter[A000037(n+1), A377870(#)]`
-/

namespace A377871.P5083318824699107846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P5083318824699107846

namespace A377871

/-- `filter[A000037(n+1), A377870(#)]` -/
def P5083318824699107846.Spec : Prop :=
  ∀ n, P5083318824699107846.a n = A377871 (n + 1)

end A377871

/-! ## A377871.P9481166236384907979

`filter[A068938(n+1), A377870(#)]`
-/

namespace A377871.P9481166236384907979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068938 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377870 (f1 j).toNat = 1) n)

end

end A377871.P9481166236384907979

namespace A377871

/-- `filter[A068938(n+1), A377870(#)]` -/
def P9481166236384907979.Spec : Prop :=
  ∀ n, P9481166236384907979.a n = A377871 (n + 1)

end A377871

/-!
# A377872: Numbers k for which A276085(k) is a multiple of 27, where A276085 is fully additive with a(p) = p#/p.

The programs for A377872, there is no canonical definition to state claims against.
-/

/-! ## A377872.P14615451493795690918

`A176255(n+1)%A123105(3*n)`
-/

namespace A377872.P14615451493795690918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A176255 (n + 1)) (A123105 (3 * n + 31))

end

end A377872.P14615451493795690918

/-!
# A377873: Numbers k such that A276085(k) has at least one divisor of the form p^p, where A276085 is fully additive with a(p) = p#/p.

The programs for A377873, there is no canonical definition to state claims against.
-/

/-! ## A377873.P13140340068055889867

`eq[0, A377868(1+n)]+1`
-/

namespace A377873.P13140340068055889867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377873.P13140340068055889867

/-! ## A377873.P5618681526281213286

`comp[(n+1)*A377868(n+1)]`
-/

namespace A377873.P5618681526281213286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A377868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377873.P5618681526281213286

/-! ## A377873.P15209067730217451443

`lt[A316436(3*(n+1))*A377868(n+1), 2]+1`
-/

namespace A377873.P15209067730217451443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (3 * (n + 1)) * A377868 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377873.P15209067730217451443

/-! ## A377873.P11200213102414546127

`comp[A377869(1+n)-1]+1`
-/

namespace A377873.P11200213102414546127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377869 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377873.P11200213102414546127

/-! ## A377873.P11958534465901180792

`lt[A045823(n*A377868(n+1)), 2]+1`
-/

namespace A377873.P11958534465901180792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045823 ((n : ℤ) * A377868 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377873.P11958534465901180792

/-! ## A377873.P5793006999849619457

`lt[A016969(n)*A377868(n+1), 2]+1`
-/

namespace A377873.P5793006999849619457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n * A377868 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377873.P5793006999849619457

/-! ## A377873.P17373614739048525846

`lt[A377868(n+1), 1/A000040(n+1)]+1`
-/

namespace A377873.P17373614739048525846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377868 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A000040 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A377873.P17373614739048525846

/-! ## A377873.P6512324671931324643

`lt[A065019(n*A377868(n+1)), 2]+1`
-/

namespace A377873.P6512324671931324643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065019 ((n : ℤ) * A377868 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377873.P6512324671931324643

/-!
# A377874: Parity of A083345(n), where A083345(n) = n' / gcd(n,n') = numerator of Sum(e/p: n=Product(p^e)).

The programs for A377874, the canonical program `A377874.P7069178578801249354` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377874 has offset 1).

The definition of A377874 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377874.P7069178578801249354

`1-A369001(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A377874

/-- `1-A369001(n+1)` -/
def P7069178578801249354.Spec : Prop :=
  ∀ n, P7069178578801249354.a n = A377874 (n + 1)

theorem P7069178578801249354.correct : P7069178578801249354.Spec := by
  intro n
  simp only [A377874, Nat.add_sub_cancel]

end A377874

/-! ## A377874.P4875548942913008472

`A000035(A083345(n+1))`
-/

namespace A377874.P4875548942913008472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A083345 (n + 1)).toNat

end

end A377874.P4875548942913008472

namespace A377874

/-- `A000035(A083345(n+1))` -/
def P4875548942913008472.Spec : Prop :=
  ∀ n, P4875548942913008472.a n = A377874 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4875548942913008472.correct : P4875548942913008472.Spec := by
  intro n
  simp only [A377874, Nat.add_sub_cancel, A377874.P4875548942913008472.a, A377874.P7069178578801249354.a, A000035, A000035.P2023072528413494694.a, A083345, A083345.P17056663291398447745.a, A369001, A369001.P2904300838152435751.a, A059841, A059841.P7264174615531153985.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A085731, A085731.P17818604226734037125.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377874

/-! ## A377874.P17604937737688383584

`A083345(1+n)%2`
-/

namespace A377874.P17604937737688383584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083345 (1 + n)) 2

end

end A377874.P17604937737688383584

namespace A377874

/-- `A083345(1+n)%2` -/
def P17604937737688383584.Spec : Prop :=
  ∀ n, P17604937737688383584.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P6707698095064088423

`A373377(n+1)%2`
-/

namespace A377874.P6707698095064088423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373377 (n + 1)) 2

end

end A377874.P6707698095064088423

namespace A377874

/-- `A373377(n+1)%2` -/
def P6707698095064088423.Spec : Prop :=
  ∀ n, P6707698095064088423.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P3097514842211297294

`A373485(n+1)%2`
-/

namespace A377874.P3097514842211297294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373485 (n + 1)) 2

end

end A377874.P3097514842211297294

namespace A377874

/-- `A373485(n+1)%2` -/
def P3097514842211297294.Spec : Prop :=
  ∀ n, P3097514842211297294.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P1346609366690406034

`Δ[fp[A369003(n+1)]]`
-/

namespace A377874.P1346609366690406034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369003 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377874.P1346609366690406034

namespace A377874

/-- `Δ[fp[A369003(n+1)]]` -/
def P1346609366690406034.Spec : Prop :=
  ∀ n, P1346609366690406034.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P1675752053315220829

`1-A373141(3*(n+1))`
-/

namespace A377874.P1675752053315220829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A373141 (3 * (n + 1))

end

end A377874.P1675752053315220829

namespace A377874

/-- `1-A373141(3*(n+1))` -/
def P1675752053315220829.Spec : Prop :=
  ∀ n, P1675752053315220829.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P8384009309989193447

`A166486(A372576(n+1))`
-/

namespace A377874.P8384009309989193447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 (A372576 (n + 1)).toNat

end

end A377874.P8384009309989193447

namespace A377874

/-- `A166486(A372576(n+1))` -/
def P8384009309989193447.Spec : Prop :=
  ∀ n, P8384009309989193447.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P14568943209939031098

`A165560(A392879(n+1))`
-/

namespace A377874.P14568943209939031098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165560 (A392879 (n + 1)).toNat

end

end A377874.P14568943209939031098

namespace A377874

/-- `A165560(A392879(n+1))` -/
def P14568943209939031098.Spec : Prop :=
  ∀ n, P14568943209939031098.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P9842028750767428314

`A152822(A372576(n+1)+2)`
-/

namespace A377874.P9842028750767428314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152822 (A372576 (n + 1) + 2).toNat

end

end A377874.P9842028750767428314

namespace A377874

/-- `A152822(A372576(n+1)+2)` -/
def P9842028750767428314.Spec : Prop :=
  ∀ n, P9842028750767428314.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P10297965391499372877

`A373141(n+1)+A096268(n)`
-/

namespace A377874.P10297965391499372877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373141 (n + 1) + A096268 n

end

end A377874.P10297965391499372877

namespace A377874

/-- `A373141(n+1)+A096268(n)` -/
def P10297965391499372877.Spec : Prop :=
  ∀ n, P10297965391499372877.a n = A377874 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10297965391499372877.correct : P10297965391499372877.Spec := by
  intro n
  simp only [A377874, Nat.add_sub_cancel, A377874.P10297965391499372877.a, A377874.P7069178578801249354.a, A096268, A096268.P10327595005272142114.a, A369001, A369001.P2904300838152435751.a, A373141, A373141.P12083770546413304913.a, A035263, A035263.P6825362395192920526.a, A059841, A059841.P7264174615531153985.a, A083345, A083345.P17056663291398447745.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A006519, A006519.P10435570611646570274.a, A085731, A085731.P17818604226734037125.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377874

/-! ## A377874.P111630904489494595

`and(A054977(n), A083345(n+1))`
-/

namespace A377874.P111630904489494595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054977 n) (A083345 (n + 1))

end

end A377874.P111630904489494595

namespace A377874

/-- `and(A054977(n), A083345(n+1))` -/
def P111630904489494595.Spec : Prop :=
  ∀ n, P111630904489494595.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P2682730919797635420

`and(A057427(n), A083345(n+1))`
-/

namespace A377874.P2682730919797635420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057427 n) (A083345 (n + 1))

end

end A377874.P2682730919797635420

namespace A377874

/-- `and(A057427(n), A083345(n+1))` -/
def P2682730919797635420.Spec : Prop :=
  ∀ n, P2682730919797635420.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P10833096346624580092

`A035263(A369001(n+1)+2*n+1)`
-/

namespace A377874.P10833096346624580092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (A369001 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A377874.P10833096346624580092

namespace A377874

/-- `A035263(A369001(n+1)+2*n+1)` -/
def P10833096346624580092.Spec : Prop :=
  ∀ n, P10833096346624580092.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P5919137279829016181

`A373141(n+1)+A035263(2*(n+1))`
-/

namespace A377874.P5919137279829016181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373141 (n + 1) + A035263 (2 * (n + 1))

end

end A377874.P5919137279829016181

namespace A377874

/-- `A373141(n+1)+A035263(2*(n+1))` -/
def P5919137279829016181.Spec : Prop :=
  ∀ n, P5919137279829016181.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P13893495660623466291

`A079979((2*n+1)*A369001(n+1))`
-/

namespace A377874.P13893495660623466291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079979 ((2 * n + 1 : ℤ) * A369001 (n + 1)).toNat

end

end A377874.P13893495660623466291

namespace A377874

/-- `A079979((2*n+1)*A369001(n+1))` -/
def P13893495660623466291.Spec : Prop :=
  ∀ n, P13893495660623466291.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P1083932366965980410

`∑{d}[n+1, A008683(#)*A378445((n+1)/#)]`
-/

namespace A377874.P1083932366965980410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A378445 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A377874.P1083932366965980410

namespace A377874

/-- `∑{d}[n+1, A008683(#)*A378445((n+1)/#)]` -/
def P1083932366965980410.Spec : Prop :=
  ∀ n, P1083932366965980410.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P3896110191031140520

`∑{d}[n+1, A055615(#)*A378547((n+1)/#)]`
-/

namespace A377874.P3896110191031140520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A378547 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A377874.P3896110191031140520

namespace A377874

/-- `∑{d}[n+1, A055615(#)*A378547((n+1)/#)]` -/
def P3896110191031140520.Spec : Prop :=
  ∀ n, P3896110191031140520.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P16358756667204145974

`A253513((2*n+1)*A369001(n+1))`
-/

namespace A377874.P16358756667204145974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253513 ((2 * n + 1 : ℤ) * A369001 (n + 1)).toNat

end

end A377874.P16358756667204145974

namespace A377874

/-- `A253513((2*n+1)*A369001(n+1))` -/
def P16358756667204145974.Spec : Prop :=
  ∀ n, P16358756667204145974.a n = A377874 (n + 1)

end A377874

/-! ## A377874.P3926641324172889957

`A059841(A369001(n+1)+2*n)`
-/

namespace A377874.P3926641324172889957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A369001 (n + 1) + (2 * n : ℤ)).toNat

end

end A377874.P3926641324172889957

namespace A377874

/-- `A059841(A369001(n+1)+2*n)` -/
def P3926641324172889957.Spec : Prop :=
  ∀ n, P3926641324172889957.a n = A377874 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3926641324172889957.correct : P3926641324172889957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377874] [A377874.P3926641324172889957.a, A377874.P7069178578801249354.a] [A059841, A059841.P7264174615531153985.a, A369001, A369001.P2904300838152435751.a, A083345, A083345.P17056663291398447745.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A085731, A085731.P17818604226734037125.a]

end A377874

/-!
# A377875: Numbers k for which A276085(k) is not a multiple of 4 and has at least one divisor of the form p^p, with p an odd prime, where A276085 is fully additive with a(p) = p#/p.

The programs for A377875, there is no canonical definition to state claims against.
-/

/-! ## A377875.P14835943033286287212

`filter[A377873(n+1), A377874(#)]`
-/

namespace A377875.P14835943033286287212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377874 (f1 j).toNat = 1) n)

end

end A377875.P14835943033286287212

/-!
# A377876: The n-th primorial number reduced modulo 27.

The programs for A377876, the canonical program `A377876.P4332793020141651312` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377876 has offset 0).

The definition of A377876 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377876.P4332793020141651312

`A002110(n)%27`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A377876

/-- `A002110(n)%27` -/
def P4332793020141651312.Spec : Prop :=
  ∀ n, P4332793020141651312.a n = A377876 n

theorem P4332793020141651312.correct : P4332793020141651312.Spec := by
  intro n
  simp only [A377876]

end A377876

/-! ## A377876.P15622840114693021267

`(a(n-1)*record[∑{p}[n, #]])%27` with `a(0)=1`
-/

namespace A377876.P15622840114693021267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) % 27

end

end A377876.P15622840114693021267

namespace A377876

/-- `(a(n-1)*record[∑{p}[n, #]])%27` -/
def P15622840114693021267.Spec : Prop :=
  ∀ n, (P15622840114693021267.a n : ℤ) = A377876 n

end A377876

/-! ## A377876.P13007884906158297511

`∏[eq[n, ∏{d}[n, #]]]%27`
-/

namespace A377876.P13007884906158297511
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % 27

end

end A377876.P13007884906158297511

namespace A377876

/-- `∏[eq[n, ∏{d}[n, #]]]%27` -/
def P13007884906158297511.Spec : Prop :=
  ∀ n, (P13007884906158297511.a n : ℤ) = A377876 n

end A377876

/-! ## A377876.P6601156103546692553

`∏[∏{d}[record[∑{p}[n, #]], #]]%27`
-/

namespace A377876.P6601156103546692553
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % 27

end

end A377876.P6601156103546692553

namespace A377876

/-- `∏[∏{d}[record[∑{p}[n, #]], #]]%27` -/
def P6601156103546692553.Spec : Prop :=
  ∀ n, (P6601156103546692553.a n : ℤ) = A377876 n

end A377876

/-! ## A377876.P17815401468610674090

`∏[record[A258567(n+1)]]%27`
-/

namespace A377876.P17815401468610674090
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258567 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) 27

end

end A377876.P17815401468610674090

namespace A377876

/-- `∏[record[A258567(n+1)]]%27` -/
def P17815401468610674090.Spec : Prop :=
  ∀ n, P17815401468610674090.a n = A377876 n

end A377876

/-! ## A377876.P18176726744915023191

`A276085(A000040(n+1))%27`
-/

namespace A377876.P18176726744915023191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276085 (A000040 (n + 1)).toNat) 27

end

end A377876.P18176726744915023191

namespace A377876

/-- `A276085(A000040(n+1))%27` -/
def P18176726744915023191.Spec : Prop :=
  ∀ n, P18176726744915023191.a n = A377876 n

end A377876

/-!
# A377877: The n-th primorial number reduced modulo 3125.

The programs for A377877, there is no canonical definition to state claims against.
-/

/-! ## A377877.P10614914605312200944

`A002110(n)%A255458(A280208(n+1))`
-/

namespace A377877.P10614914605312200944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002110 n) (A255458 (A280208 (n + 1)).toNat)

end

end A377877.P10614914605312200944

/-! ## A377877.P12275863317508223304

`A136351(n+1)%A003398(n+1)`
-/

namespace A377877.P12275863317508223304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136351 (n + 1)) (A003398 (n + 1))

end

end A377877.P12275863317508223304

/-!
# A377879: Deficiency of squares: a(n) = 2n^2 - sigma(n^2).

The programs for A377879, the canonical program `A377879.P1126299264812417651` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377879 has offset 1).

The definition of A377879 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)²-A000203((n+1)²)` (program `A377879.P1126299264812417651`, by `A377879.P1126299264812417651.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377879.P1126299264812417651

`2*(n+1)²-A000203((n+1)²)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377879

/-- `2*(n+1)²-A000203((n+1)²)` -/
def P1126299264812417651.Spec : Prop :=
  ∀ n, P1126299264812417651.a n = A377879 (n + 1)

theorem P1126299264812417651.correct : P1126299264812417651.Spec := by
  intro n
  simp only [A377879, Nat.add_sub_cancel]

end A377879

/-! ## A377879.P14705173764961041786

`A033879((n+1)*(n+1))`
-/

namespace A377879.P14705173764961041786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 ((n + 1) * (n + 1))

end

end A377879.P14705173764961041786

namespace A377879

/-- `A033879((n+1)*(n+1))` -/
def P14705173764961041786.Spec : Prop :=
  ∀ n, P14705173764961041786.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14705173764961041786.correct : P14705173764961041786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P14705173764961041786.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033879, A033879.P5965131822542929609.a]

end A377879

/-! ## A377879.P16412146344402606985

`2*(n+1)²-A065764(n+1)`
-/

namespace A377879.P16412146344402606985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ 2 : ℤ) - A065764 (n + 1)

end

end A377879.P16412146344402606985

namespace A377879

/-- `2*(n+1)²-A065764(n+1)` -/
def P16412146344402606985.Spec : Prop :=
  ∀ n, P16412146344402606985.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16412146344402606985.correct : P16412146344402606985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P16412146344402606985.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A065764, A065764.P16236740945723656355.a]

end A377879

/-! ## A377879.P16964605537014958546

`A002618(n+1)-A228498(n+1)`
-/

namespace A377879.P16964605537014958546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002618 (n + 1) - A228498 (n + 1)

end

end A377879.P16964605537014958546

namespace A377879

/-- `A002618(n+1)-A228498(n+1)` -/
def P16964605537014958546.Spec : Prop :=
  ∀ n, P16964605537014958546.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P12703908374129902415

`(n+1)²-A326053((n+1)²)`
-/

namespace A377879.P12703908374129902415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A326053 ((n + 1) ^ 2)

end

end A377879.P12703908374129902415

namespace A377879

/-- `(n+1)²-A326053((n+1)²)` -/
def P12703908374129902415.Spec : Prop :=
  ∀ n, P12703908374129902415.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P11598059464040273381

`(n+1)²-A326184((n+1)²)`
-/

namespace A377879.P11598059464040273381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A326184 ((n + 1) ^ 2)

end

end A377879.P11598059464040273381

namespace A377879

/-- `(n+1)²-A326184((n+1)²)` -/
def P11598059464040273381.Spec : Prop :=
  ∀ n, P11598059464040273381.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P3751258565410788174

`-A326054((n+1)²)`
-/

namespace A377879.P3751258565410788174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A326054 ((n + 1) ^ 2)

end

end A377879.P3751258565410788174

namespace A377879

/-- `-A326054((n+1)²)` -/
def P3751258565410788174.Spec : Prop :=
  ∀ n, P3751258565410788174.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P15623256783135432224

`-A326185((n+1)²)`
-/

namespace A377879.P15623256783135432224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A326185 ((n + 1) ^ 2)

end

end A377879.P15623256783135432224

namespace A377879

/-- `-A326185((n+1)²)` -/
def P15623256783135432224.Spec : Prop :=
  ∀ n, P15623256783135432224.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P2973820892785869248

`A117966(A295882((n+1)²))`
-/

namespace A377879.P2973820892785869248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A295882 ((n + 1) ^ 2)).toNat

end

end A377879.P2973820892785869248

namespace A377879

/-- `A117966(A295882((n+1)²))` -/
def P2973820892785869248.Spec : Prop :=
  ∀ n, P2973820892785869248.a n = A377879 (n + 1)

end A377879

/-! ## A377879.P7053619525972445733

`-A033880((n+1)²)`
-/

namespace A377879.P7053619525972445733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A033880 ((n + 1) ^ 2)

end

end A377879.P7053619525972445733

namespace A377879

/-- `-A033880((n+1)²)` -/
def P7053619525972445733.Spec : Prop :=
  ∀ n, P7053619525972445733.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7053619525972445733.correct : P7053619525972445733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P7053619525972445733.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033880, A033880.P6005875780263802708.a, A001065, A001065.P4097147489331274860.a]

end A377879

/-! ## A377879.P17237652514934478101

`A235796((n+1)²)+1`
-/

namespace A377879.P17237652514934478101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235796 ((n + 1) ^ 2) + 1

end

end A377879.P17237652514934478101

namespace A377879

/-- `A235796((n+1)²)+1` -/
def P17237652514934478101.Spec : Prop :=
  ∀ n, P17237652514934478101.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17237652514934478101.correct : P17237652514934478101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P17237652514934478101.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A235796, A235796.P5769590272751401819.a]

end A377879

/-! ## A377879.P13823464055793531573

`1-A237588((n+1)²)`
-/

namespace A377879.P13823464055793531573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A237588 ((n + 1) ^ 2)

end

end A377879.P13823464055793531573

namespace A377879

/-- `1-A237588((n+1)²)` -/
def P13823464055793531573.Spec : Prop :=
  ∀ n, P13823464055793531573.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13823464055793531573.correct : P13823464055793531573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P13823464055793531573.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A237588, A237588.P10590847318200798620.a]

end A377879

/-! ## A377879.P14369631648524317633

`(n+1)²-A001065((n+1)²)`
-/

namespace A377879.P14369631648524317633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A001065 ((n + 1) ^ 2)

end

end A377879.P14369631648524317633

namespace A377879

/-- `(n+1)²-A001065((n+1)²)` -/
def P14369631648524317633.Spec : Prop :=
  ∀ n, P14369631648524317633.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14369631648524317633.correct : P14369631648524317633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P14369631648524317633.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a]

end A377879

/-! ## A377879.P7630389206268017083

`A033885((n+1)²)-(n+1)²`
-/

namespace A377879.P7630389206268017083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033885 ((n + 1) ^ 2) - ((n + 1) ^ 2 : ℤ)

end

end A377879.P7630389206268017083

namespace A377879

/-- `A033885((n+1)²)-(n+1)²` -/
def P7630389206268017083.Spec : Prop :=
  ∀ n, P7630389206268017083.a n = A377879 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7630389206268017083.correct : P7630389206268017083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377879] [A377879.P7630389206268017083.a, A377879.P1126299264812417651.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033885, A033885.P621255430935931612.a]

end A377879

/-!
# A377880: Nonprime cubefree numbers.

The programs for A377880, the canonical program `A377880.P16509850841699067558` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377880 has offset 1).

The definition of A377880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377880.P9704964618316876388

`filter[A018252(n+1), A212793(#)]`
-/

namespace A377880.P9704964618316876388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A377880.P9704964618316876388

namespace A377880

/-- `filter[A018252(n+1), A212793(#)]` -/
def P9704964618316876388.Spec : Prop :=
  ∀ n, P9704964618316876388.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P13398222970486233391

`filter[A141468(n+2), A212793(#)]`
-/

namespace A377880.P13398222970486233391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A377880.P13398222970486233391

namespace A377880

/-- `filter[A141468(n+2), A212793(#)]` -/
def P13398222970486233391.Spec : Prop :=
  ∀ n, P13398222970486233391.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P8919642395368440704

`filter[A222307(2*n+1), A212793(#)]`
-/

namespace A377880.P8919642395368440704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A377880.P8919642395368440704

namespace A377880

/-- `filter[A222307(2*n+1), A212793(#)]` -/
def P8919642395368440704.Spec : Prop :=
  ∀ n, P8919642395368440704.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P16509850841699067558

`∪[A000469(n+1), A067259(n+1)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A377880

/-- `∪[A000469(n+1), A067259(n+1)]` -/
def P16509850841699067558.Spec : Prop :=
  ∀ n, (P16509850841699067558.a n : ℤ) = A377880 (n + 1)

theorem P16509850841699067558.correct : P16509850841699067558.Spec := by
  intro n
  simp only [A377880, Nat.add_sub_cancel]

end A377880

/-! ## A377880.P15618848276759938398

`∪[A062503(n+1), A390289(n+1)]`
-/

namespace A377880.P15618848276759938398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390289 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377880.P15618848276759938398

namespace A377880

/-- `∪[A062503(n+1), A390289(n+1)]` -/
def P15618848276759938398.Spec : Prop :=
  ∀ n, (P15618848276759938398.a n : ℤ) = A377880 (n + 1)

end A377880

/-! ## A377880.P15541469133383584967

`filter[A004709(1+n), A005171(#)]`
-/

namespace A377880.P15541469133383584967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A377880.P15541469133383584967

namespace A377880

/-- `filter[A004709(1+n), A005171(#)]` -/
def P15541469133383584967.Spec : Prop :=
  ∀ n, P15541469133383584967.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P207954771692361323

`∩[A004709(n+1), A018252(n+1)]`
-/

namespace A377880.P207954771692361323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377880.P207954771692361323

namespace A377880

/-- `∩[A004709(n+1), A018252(n+1)]` -/
def P207954771692361323.Spec : Prop :=
  ∀ n, (P207954771692361323.a n : ℤ) = A377880 (n + 1)

end A377880

/-! ## A377880.P4807412088618407146

`∩[A004709(n+1), A141468(n+1)]`
-/

namespace A377880.P4807412088618407146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377880.P4807412088618407146

namespace A377880

/-- `∩[A004709(n+1), A141468(n+1)]` -/
def P4807412088618407146.Spec : Prop :=
  ∀ n, (P4807412088618407146.a n : ℤ) = A377880 (n + 1)

end A377880

/-! ## A377880.P2391597118057555009

`record[A007948(A005451(n+1))]`
-/

namespace A377880.P2391597118057555009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (A005451 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377880.P2391597118057555009

namespace A377880

/-- `record[A007948(A005451(n+1))]` -/
def P2391597118057555009.Spec : Prop :=
  ∀ n, P2391597118057555009.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P11282104229375405102

`record[A007948(A018252(n+1))]`
-/

namespace A377880.P11282104229375405102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (A018252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377880.P11282104229375405102

namespace A377880

/-- `record[A007948(A018252(n+1))]` -/
def P11282104229375405102.Spec : Prop :=
  ∀ n, P11282104229375405102.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P7200782335035899535

`record[A288469(A004709(n+1))]`
-/

namespace A377880.P7200782335035899535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (A004709 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377880.P7200782335035899535

namespace A377880

/-- `record[A288469(A004709(n+1))]` -/
def P7200782335035899535.Spec : Prop :=
  ∀ n, P7200782335035899535.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P1005456064812692515

`record[A007948(A141468(n+2))]`
-/

namespace A377880.P1005456064812692515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (A141468 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377880.P1005456064812692515

namespace A377880

/-- `record[A007948(A141468(n+2))]` -/
def P1005456064812692515.Spec : Prop :=
  ∀ n, P1005456064812692515.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P16883990206475655715

`record[A050985(n+1)%A151800(n)]`
-/

namespace A377880.P16883990206475655715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A050985 (n + 1)) (A151800 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377880.P16883990206475655715

namespace A377880

/-- `record[A050985(n+1)%A151800(n)]` -/
def P16883990206475655715.Spec : Prop :=
  ∀ n, P16883990206475655715.a n = A377880 (n + 1)

end A377880

/-! ## A377880.P16030207152563374746

`filter[A073846(2*n+1), A212793(#)]`
-/

namespace A377880.P16030207152563374746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A377880.P16030207152563374746

namespace A377880

/-- `filter[A073846(2*n+1), A212793(#)]` -/
def P16030207152563374746.Spec : Prop :=
  ∀ n, P16030207152563374746.a n = A377880 (n + 1)

end A377880

/-!
# A377881: Number of ordered pairs of real n X n (0,1)-matrices that satisfy the equation A + B = A * B.

The programs for A377881, there is no canonical definition to state claims against.
-/

/-! ## A377881.P17167110349227486104

`A033950(∏[n!])`
-/

namespace A377881.P17167110349227486104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033950 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A377881.P17167110349227486104

/-!
# A377882: Numbers i for which A194627(i) is prime.

The programs for A377882, there is no canonical definition to state claims against.
-/

/-! ## A377882.P13656651572936774118

`A063772(A377791(n+1))`
-/

namespace A377882.P13656651572936774118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063772 (A377791 (n + 1)).toNat

end

end A377882.P13656651572936774118

/-!
# A377883: Cogrowth sequence of the 16-element modular group M4(2) = <S,T | S^8, T^2, STS^3T>.

The programs for A377883, the canonical program `A377883.P191782531102742543` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377883 has offset 0).

The definition of A377883 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377883.P191782531102742543

`ogf((1-5x+9x^2-17x^3+14x^4-4x^5)/(1-6x+14x^2-32x^3+40x^4-32x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377883

/-- `ogf((1-5x+9x^2-17x^3+14x^4-4x^5)/(1-6x+14x^2-32x^3+40x^4-32x^5))` -/
def P191782531102742543.Spec : Prop :=
  ∀ n, P191782531102742543.a n = A377883 n

theorem P191782531102742543.correct : P191782531102742543.Spec := by
  intro n
  simp only [A377883]

end A377883

/-! ## A377883.P11929721113300965405

`A377946(n)-A038505(n)`
-/

namespace A377883.P11929721113300965405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377946 n - A038505 n

end

end A377883.P11929721113300965405

namespace A377883

/-- `A377946(n)-A038505(n)` -/
def P11929721113300965405.Spec : Prop :=
  ∀ n, P11929721113300965405.a n = A377883 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11929721113300965405.correct : P11929721113300965405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377883, Nat.add_sub_cancel, A377883.P11929721113300965405.a, A377883.P191782531102742543.a, A038505, A038505.P15386344615957042470.a, A377946, A377946.P7955994811227506454.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -5, 9, -17, 14, -4] [1, -6, 14, -32, 40, -32] [1, -4, 6, -4] [1, -10, 44, -128, 276, -440, 496, -352, 128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -5, 8, -14, 12] [1, -6, 12, -24, 32] [1, -4, 8, -8, 4] [1, -10, 44, -128, 276, -440, 496, -352, 128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377883

/-!
# A377884: Composite numbers k without prime factors that are divisors of the greatest primorial less than k.

The programs for A377884, there is no canonical definition to state claims against.
-/

/-! ## A377884.P8140168123446539165

`filter[A335284(1+n), A005171(#)]`
-/

namespace A377884.P8140168123446539165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A377884.P8140168123446539165

/-! ## A377884.P10595576812437073874

`filter[A335284(1+n), A064911(#)]`
-/

namespace A377884.P10595576812437073874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A377884.P10595576812437073874

/-! ## A377884.P4881885984679939274

`filter[A335284(n+1), A065043(#)]`
-/

namespace A377884.P4881885984679939274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A377884.P4881885984679939274

/-! ## A377884.P14411170176634311844

`filter[A335284(n+1), A066247(#)]`
-/

namespace A377884.P14411170176634311844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A377884.P14411170176634311844

/-! ## A377884.P4247651968466173250

`filter[A335284(n+1), A174898(#)]`
-/

namespace A377884.P4247651968466173250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A377884.P4247651968466173250

/-! ## A377884.P6256460544564424307

`filter[A335284(n+1), A202238(#)]`
-/

namespace A377884.P6256460544564424307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A377884.P6256460544564424307

/-! ## A377884.P2185552229523973817

`filter[A251728(n+1), A355820(#)]`
-/

namespace A377884.P2185552229523973817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355820 (f1 j).toNat = 1) n)

end

end A377884.P2185552229523973817

/-! ## A377884.P13071154130880209695

`filter[A335284(n+1), A292438(#)]`
-/

namespace A377884.P13071154130880209695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A377884.P13071154130880209695

/-! ## A377884.P10260676616013467049

`filter[A335284(n+1), A323162(#)]`
-/

namespace A377884.P10260676616013467049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A377884.P10260676616013467049

/-! ## A377884.P13674415865034710216

`filter[A335284(n+1), A353374(#)]`
-/

namespace A377884.P13674415865034710216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353374 (f1 j).toNat = 1) n)

end

end A377884.P13674415865034710216

/-!
# A377885: Cogrowth sequence of the 16-element quasihedral group SD16 = <S,T | S^8, T^2, STS^5T>.

The programs for A377885, the canonical program `A377885.P17247009333824009983` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377885 has offset 0).

The definition of A377885 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377885.P17247009333824009983

`ogf((1-5x+7x^2-6x^3)/(1-6x+12x^2-16x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377885

/-- `ogf((1-5x+7x^2-6x^3)/(1-6x+12x^2-16x^3))` -/
def P17247009333824009983.Spec : Prop :=
  ∀ n, P17247009333824009983.a n = A377885 n

theorem P17247009333824009983.correct : P17247009333824009983.Spec := by
  intro n
  simp only [A377885]

end A377885

/-! ## A377885.P9028006057979218799

`A073121(A024493(n))`
-/

namespace A377885.P9028006057979218799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073121 (A024493 n).toNat

end

end A377885.P9028006057979218799

namespace A377885

/-- `A073121(A024493(n))` -/
def P9028006057979218799.Spec : Prop :=
  ∀ n, P9028006057979218799.a n = A377885 n

end A377885

/-! ## A377885.P15708533058879654230

`A248375(A024493(n)²)`
-/

namespace A377885.P15708533058879654230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248375 (A024493 n ^ 2).toNat

end

end A377885.P15708533058879654230

namespace A377885

/-- `A248375(A024493(n)²)` -/
def P15708533058879654230.Spec : Prop :=
  ∀ n, P15708533058879654230.a n = A377885 n

end A377885

/-!
# A377888: E.g.f. A(x) satisfies A(x) = exp(x * A(x))/(1 - x*A(x)^2).

The programs for A377888, the canonical program `A377888.P7264736185827650815` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377888 has offset 0).

The definition of A377888 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377888.P7264736185827650815

`n!*∑{#}[n, (2*n-#+1)^(#-1)*C(3*n-2*#, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377888

/-- `n!*∑{#}[n, (2*n-#+1)^(#-1)*C(3*n-2*#, n-#)/#!]` -/
def P7264736185827650815.Spec : Prop :=
  ∀ n, P7264736185827650815.a n = (A377888 n : ℚ)

end A377888

/-!
# A377890: E.g.f. A(x) satisfies A(x) = (1 + x*A(x)^2) * exp(x * A(x)).

The programs for A377890, the canonical program `A377890.P15930082077581979917` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377890 has offset 0).

The definition of A377890 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377890.P15930082077581979917

`n!*∑{#}[n, (2*n-#+1)^(#-1)*C(2*n-#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377890

/-- `n!*∑{#}[n, (2*n-#+1)^(#-1)*C(2*n-#+1, n-#)/#!]` -/
def P15930082077581979917.Spec : Prop :=
  ∀ n, P15930082077581979917.a n = (A377890 n : ℚ)

end A377890

/-!
# A377892: E.g.f. A(x) satisfies A(x) = (1 + x*A(x)^2) * exp(x * A(x)^2).

The programs for A377892, the canonical program `A377892.P18330639381847482305` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377892 has offset 0).

The definition of A377892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377892.P18330639381847482305

`n!*∑{#}[n, (2*n+1)^(#-1)*C(2*n+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377892

/-- `n!*∑{#}[n, (2*n+1)^(#-1)*C(2*n+1, n-#)/#!]` -/
def P18330639381847482305.Spec : Prop :=
  ∀ n, P18330639381847482305.a n = (A377892 n : ℚ)

end A377892

/-!
# A377893: E.g.f. A(x) satisfies A(x) = (1 + x*A(x)^3) * exp(x * A(x)^3).

The programs for A377893, the canonical program `A377893.P14808192364977241270` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377893 has offset 0).

The definition of A377893 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377893.P14808192364977241270

`n!*∑{#}[n, (3*n+1)^(#-1)*C(3*n+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377893

/-- `n!*∑{#}[n, (3*n+1)^(#-1)*C(3*n+1, n-#)/#!]` -/
def P14808192364977241270.Spec : Prop :=
  ∀ n, P14808192364977241270.a n = (A377893 n : ℚ)

end A377893

/-!
# A377894: E.g.f. satisfies A(x) = (1 + x) * exp(x * A(x)^2).

The programs for A377894, the canonical program `A377894.P1769085068120417526` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377894 has offset 0).

The definition of A377894 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377894.P1769085068120417526

`n!*∑{#}[n, (2*#+1)^(#-1)*C(2*#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377894

/-- `n!*∑{#}[n, (2*#+1)^(#-1)*C(2*#+1, n-#)/#!]` -/
def P1769085068120417526.Spec : Prop :=
  ∀ n, P1769085068120417526.a n = (A377894 n : ℚ)

end A377894

/-!
# A377895: E.g.f. satisfies A(x) = (1 + x) * exp(x * A(x)^3).

The programs for A377895, the canonical program `A377895.P971648917031879560` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377895 has offset 0).

The definition of A377895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377895.P971648917031879560

`n!*∑{#}[n, (3*#+1)^(#-1)*C(3*#+1, n-#)/#!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377895

/-- `n!*∑{#}[n, (3*#+1)^(#-1)*C(3*#+1, n-#)/#!]` -/
def P971648917031879560.Spec : Prop :=
  ∀ n, P971648917031879560.a n = (A377895 n : ℚ)

end A377895

/-!
# A377896: a(n) is the number of occurrences of n in A377862.

The programs for A377896, there is no canonical definition to state claims against.
-/

/-! ## A377896.P5687939730607943826

`Δ[fp[A377862(n+1)]]`
-/

namespace A377896.P5687939730607943826
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377862 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377896.P5687939730607943826

/-! ## A377896.P73828444429192456

`A001462(n+1)%A369603(A006530(3*n+4))`
-/

namespace A377896.P73828444429192456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001462 (n + 1)) (A369603 (A006530 (3 * n + 4)).toNat)

end

end A377896.P73828444429192456

/-! ## A377896.P12519165114875822161

`A007376(A001462(n+1)%A089473(n+2))`
-/

namespace A377896.P12519165114875822161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (Int.tmod (A001462 (n + 1)) (A089473 (n + 2))).toNat

end

end A377896.P12519165114875822161

/-! ## A377896.P18133930311200195389

`runs[A092098(A377862(n+1)²)]`
-/

namespace A377896.P18133930311200195389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092098 (A377862 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A377896.P18133930311200195389

/-! ## A377896.P2242552030257541203

`runs[A099884(A377862(n+1)²)]`
-/

namespace A377896.P2242552030257541203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099884 (A377862 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A377896.P2242552030257541203

/-!
# A377897: Numbers k such that k + PrimePi(k) is even.

The programs for A377897, the canonical program `A377897.P18341778639889552640` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377897 has offset 1).

The definition of A377897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377897.P18341778639889552640

`eq[1, (A000720(n+1)+n)%2]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377897

/-- `eq[1, (A000720(n+1)+n)%2]+1` -/
def P18341778639889552640.Spec : Prop :=
  ∀ n, (P18341778639889552640.a n : ℤ) = A377897 (n + 1)

theorem P18341778639889552640.correct : P18341778639889552640.Spec := by
  intro n
  simp only [A377897, Nat.add_sub_cancel]

end A377897

/-! ## A377897.P2406194390701909730

`eq[1, A065855(n+1)%2]+1`
-/

namespace A377897.P2406194390701909730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065855 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377897.P2406194390701909730

namespace A377897

/-- `eq[1, A065855(n+1)%2]+1` -/
def P2406194390701909730.Spec : Prop :=
  ∀ n, (P2406194390701909730.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P12992385935555131777

`eq[(n-1)%2, A131377(n)]`
-/

namespace A377897.P12992385935555131777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377897.P12992385935555131777

namespace A377897

/-- `eq[(n-1)%2, A131377(n)]` -/
def P12992385935555131777.Spec : Prop :=
  ∀ n, (P12992385935555131777.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P1934695211725299204

`eq[0, A062298(n+1)%2]+1`
-/

namespace A377897.P1934695211725299204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062298 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377897.P1934695211725299204

namespace A377897

/-- `eq[0, A062298(n+1)%2]+1` -/
def P1934695211725299204.Spec : Prop :=
  ∀ n, (P1934695211725299204.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P14404273630392401119

`eq[1, A383259(n+1)%2]+1`
-/

namespace A377897.P14404273630392401119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A383259 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377897.P14404273630392401119

namespace A377897

/-- `eq[1, A383259(n+1)%2]+1` -/
def P14404273630392401119.Spec : Prop :=
  ∀ n, (P14404273630392401119.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P13219065093722100206

`eq[1, (n-1-A230980(n))%2]`
-/

namespace A377897.P13219065093722100206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1 - A230980 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377897.P13219065093722100206

namespace A377897

/-- `eq[1, (n-1-A230980(n))%2]` -/
def P13219065093722100206.Spec : Prop :=
  ∀ n, (P13219065093722100206.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P5823452403099582692

`n+4-A071986(2*(n+2))+n`
-/

namespace A377897.P5823452403099582692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℤ) - A071986 (2 * (n + 2)) + (n : ℤ)

end

end A377897.P5823452403099582692

namespace A377897

/-- `n+4-A071986(2*(n+2))+n` -/
def P5823452403099582692.Spec : Prop :=
  ∀ n, P5823452403099582692.a n = A377897 (n + 1)

end A377897

/-! ## A377897.P10224219512547860681

`lt[1, A055396(A026233(n+1))]`
-/

namespace A377897.P10224219512547860681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A026233 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A377897.P10224219512547860681

namespace A377897

/-- `lt[1, A055396(A026233(n+1))]` -/
def P10224219512547860681.Spec : Prop :=
  ∀ n, (P10224219512547860681.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P9367662986809864385

`eq[A131378(n), A135528(n+1)]`
-/

namespace A377897.P9367662986809864385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377897.P9367662986809864385

namespace A377897

/-- `eq[A131378(n), A135528(n+1)]` -/
def P9367662986809864385.Spec : Prop :=
  ∀ n, (P9367662986809864385.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P6214963084557706074

`eq[A131378(n), A215036(n+1)]`
-/

namespace A377897.P6214963084557706074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131378 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A377897.P6214963084557706074

namespace A377897

/-- `eq[A131378(n), A215036(n+1)]` -/
def P6214963084557706074.Spec : Prop :=
  ∀ n, (P6214963084557706074.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P4027297046775278523

`eq[1, A215036(n+1)+A131377(n)]`
-/

namespace A377897.P4027297046775278523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215036 (n + 1) + A131377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377897.P4027297046775278523

namespace A377897

/-- `eq[1, A215036(n+1)+A131377(n)]` -/
def P4027297046775278523.Spec : Prop :=
  ∀ n, (P4027297046775278523.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P5259042858634496504

`record[A181642(2*n+7)]`
-/

namespace A377897.P5259042858634496504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181642 (2 * n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377897.P5259042858634496504

namespace A377897

/-- `record[A181642(2*n+7)]` -/
def P5259042858634496504.Spec : Prop :=
  ∀ n, P5259042858634496504.a n = A377897 (n + 1)

end A377897

/-! ## A377897.P17120625807682606683

`eq[1, A122458(A095117(n))]`
-/

namespace A377897.P17120625807682606683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 (A095117 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377897.P17120625807682606683

namespace A377897

/-- `eq[1, A122458(A095117(n))]` -/
def P17120625807682606683.Spec : Prop :=
  ∀ n, (P17120625807682606683.a n : ℤ) = A377897 (n + 1)

end A377897

/-! ## A377897.P7325594840035583872

`record[A165634(A111701(n+1)+5)]`
-/

namespace A377897.P7325594840035583872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165634 (A111701 (n + 1) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377897.P7325594840035583872

namespace A377897

/-- `record[A165634(A111701(n+1)+5)]` -/
def P7325594840035583872.Spec : Prop :=
  ∀ n, P7325594840035583872.a n = A377897 (n + 1)

end A377897

/-! ## A377897.P1914043513274951649

`eq[1, A107393(A026233(n+1)²)]`
-/

namespace A377897.P1914043513274951649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A026233 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A377897.P1914043513274951649

namespace A377897

/-- `eq[1, A107393(A026233(n+1)²)]` -/
def P1914043513274951649.Spec : Prop :=
  ∀ n, (P1914043513274951649.a n : ℤ) = A377897 (n + 1)

end A377897

/-!
# A377898: A121053 sorted into increasing order, or, equivalently, the indices of prime terms in A121053.

The programs for A377898, there is no canonical definition to state claims against.
-/

/-! ## A377898.P208660178695974334

`A377902(n)+a(n-1)` with `a(0)=1`
-/

namespace A377898.P208660178695974334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A377902 n + a (n - 1)

end

end A377898.P208660178695974334

/-! ## A377898.P6641667098693458908

`comp[A377900(a(n-1))]` with `a(0)=0, a(1)=24, a(2)=34, a(3)=4, a(4)=6`
-/

namespace A377898.P6641667098693458908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 24, 34, 4, 6] fun n f1 =>
  A377900 (f1 (n - 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377898.P6641667098693458908

/-! ## A377898.P12465289227984599344

`comp[A002808(n+1)*(n%2)^n]`
-/

namespace A377898.P12465289227984599344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) * (((n % 2) ^ n : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377898.P12465289227984599344

/-! ## A377898.P7409925049867238066

`comp[A072668(A131055(1+n))]+1`
-/

namespace A377898.P7409925049867238066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (A131055 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377898.P7409925049867238066

/-! ## A377898.P7019459091106575438

`comp[A002808(A004277(n))-1]+1`
-/

namespace A377898.P7019459091106575438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A004277 n).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377898.P7019459091106575438

/-! ## A377898.P6450392279096015742

`comp[A002808(n+1)*A288697(n)]`
-/

namespace A377898.P6450392279096015742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) * A288697 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A377898.P6450392279096015742

/-! ## A377898.P11326578620242110603

`eq[1, A001222(A121053(n+1))]+1`
-/

namespace A377898.P11326578620242110603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A121053 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377898.P11326578620242110603

/-! ## A377898.P11614448077624952521

`comp[A002808(A348717(n+1))-1]+1`
-/

namespace A377898.P11614448077624952521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A348717 (n + 1)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A377898.P11614448077624952521

/-! ## A377898.P4373450012332291929

`∪[A002808(2*n+3), A008578(n+1)]`
-/

namespace A377898.P4373450012332291929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377898.P4373450012332291929

/-! ## A377898.P15082341074008614525

`∪[A018252(2*(n+2)), record[A006530(n+1)]]`
-/

namespace A377898.P15082341074008614525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (2 * (n + 2))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377898.P15082341074008614525

/-!
# A377899: a(n) = number of composite numbers c_{2*k+1} <= n, where c_m = A002808(m) is the m-th composite number.

The programs for A377899, the canonical program `A377899.P15230961924577883064` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377899 has offset 1).

The definition of A377899 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377899.P15230961924577883064

`floor((n+1-A000720(n+1))/2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377899

/-- `floor((n+1-A000720(n+1))/2)` -/
def P15230961924577883064.Spec : Prop :=
  ∀ n, P15230961924577883064.a n = A377899 (n + 1)

theorem P15230961924577883064.correct : P15230961924577883064.Spec := by
  intro n
  simp only [A377899, Nat.add_sub_cancel]

end A377899

/-! ## A377899.P14996696201958712340

`floor(∑[∏{p}[1+n, C(#%n, #)]]/2)`
-/

namespace A377899.P14996696201958712340
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (p % n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A377899.P14996696201958712340

namespace A377899

/-- `floor(∑[∏{p}[1+n, C(#%n, #)]]/2)` -/
def P14996696201958712340.Spec : Prop :=
  ∀ n, P14996696201958712340.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P17106955098504324030

`ceil((n+1-∑[C(2, ∑{e}[n+1, #+1])])/2)`
-/

namespace A377899.P17106955098504324030
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ) / 2⌉

end

end A377899.P17106955098504324030

namespace A377899

/-- `ceil((n+1-∑[C(2, ∑{e}[n+1, #+1])])/2)` -/
def P17106955098504324030.Spec : Prop :=
  ∀ n, P17106955098504324030.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P1742849437870981827

`round((n+1-∑[C(2, ∑{e}[n+1, #+1])])/2)`
-/

namespace A377899.P1742849437870981827
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 1 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ) / 2)

end

end A377899.P1742849437870981827

namespace A377899

/-- `round((n+1-∑[C(2, ∑{e}[n+1, #+1])])/2)` -/
def P1742849437870981827.Spec : Prop :=
  ∀ n, P1742849437870981827.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P17100761731697320377

`∑[char[A072668(or(1, n))]]`
-/

namespace A377899.P17100761731697320377
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (Nat.lor 1 n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377899.P17100761731697320377

namespace A377899

/-- `∑[char[A072668(or(1, n))]]` -/
def P17100761731697320377.Spec : Prop :=
  ∀ n, (P17100761731697320377.a n : ℤ) = A377899 (n + 1)

end A377899

/-! ## A377899.P5088339487503976610

`floor(A062298(n+1)/2)`
-/

namespace A377899.P5088339487503976610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062298 (n + 1) : ℚ) / 2⌋

end

end A377899.P5088339487503976610

namespace A377899

/-- `floor(A062298(n+1)/2)` -/
def P5088339487503976610.Spec : Prop :=
  ∀ n, P5088339487503976610.a n = A377899 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5088339487503976610.correct : P5088339487503976610.Spec := by
  intro n
  simp only [A377899, Nat.add_sub_cancel, A377899.P5088339487503976610.a, A377899.P15230961924577883064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A062298, A062298.P8226643735375377344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A377899

/-! ## A377899.P9821811880046367706

`ceil(A065855(n+1)/2)`
-/

namespace A377899.P9821811880046367706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A065855 (n + 1) : ℚ) / 2⌉

end

end A377899.P9821811880046367706

namespace A377899

/-- `ceil(A065855(n+1)/2)` -/
def P9821811880046367706.Spec : Prop :=
  ∀ n, P9821811880046367706.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P5601352216562965171

`fp[A099861(n+1)-1]`
-/

namespace A377899.P5601352216562965171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099861 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377899.P5601352216562965171

namespace A377899

/-- `fp[A099861(n+1)-1]` -/
def P5601352216562965171.Spec : Prop :=
  ∀ n, (P5601352216562965171.a n : ℤ) = A377899 (n + 1)

end A377899

/-! ## A377899.P8882143780429267376

`fp[A072668(2*n+1)]`
-/

namespace A377899.P8882143780429267376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A377899.P8882143780429267376

namespace A377899

/-- `fp[A072668(2*n+1)]` -/
def P8882143780429267376.Spec : Prop :=
  ∀ n, (P8882143780429267376.a n : ℤ) = A377899 (n + 1)

end A377899

/-! ## A377899.P8531730510926653093

`∑[char[A060462(2*(n+1))]]`
-/

namespace A377899.P8531730510926653093
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060462 (2 * (n + 1))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377899.P8531730510926653093

namespace A377899

/-- `∑[char[A060462(2*(n+1))]]` -/
def P8531730510926653093.Spec : Prop :=
  ∀ n, (P8531730510926653093.a n : ℤ) = A377899 (n + 1)

end A377899

/-! ## A377899.P2831114886616086119

`A004526(A062298(n+1))`
-/

namespace A377899.P2831114886616086119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A062298 (n + 1)).toNat

end

end A377899.P2831114886616086119

namespace A377899

/-- `A004526(A062298(n+1))` -/
def P2831114886616086119.Spec : Prop :=
  ∀ n, P2831114886616086119.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P5827275531053124826

`A110654(A065855(n+1))`
-/

namespace A377899.P5827275531053124826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A065855 (n + 1)).toNat

end

end A377899.P5827275531053124826

namespace A377899

/-- `A110654(A065855(n+1))` -/
def P5827275531053124826.Spec : Prop :=
  ∀ n, P5827275531053124826.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P295553589054063674

`A090350(A179278(n+1))`
-/

namespace A377899.P295553589054063674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090350 (A179278 (n + 1)).toNat

end

end A377899.P295553589054063674

namespace A377899

/-- `A090350(A179278(n+1))` -/
def P295553589054063674.Spec : Prop :=
  ∀ n, P295553589054063674.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P5169937033208612829

`A008619(∑[A005171(n+1)])-1`
-/

namespace A377899.P5169937033208612829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - 1

end

end A377899.P5169937033208612829

namespace A377899

/-- `A008619(∑[A005171(n+1)])-1` -/
def P5169937033208612829.Spec : Prop :=
  ∀ n, P5169937033208612829.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P1773323832790753459

`A321017(A065308(n+1))`
-/

namespace A377899.P1773323832790753459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321017 (A065308 (n + 1)).toNat

end

end A377899.P1773323832790753459

namespace A377899

/-- `A321017(A065308(n+1))` -/
def P1773323832790753459.Spec : Prop :=
  ∀ n, P1773323832790753459.a n = A377899 (n + 1)

end A377899

/-! ## A377899.P16506926779154926475

`val(A089819(n+1), 4)`
-/

namespace A377899.P16506926779154926475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A089819 (n + 1)).toNat 4

end

end A377899.P16506926779154926475

namespace A377899

/-- `val(A089819(n+1), 4)` -/
def P16506926779154926475.Spec : Prop :=
  ∀ n, (P16506926779154926475.a n : ℤ) = A377899 (n + 1)

end A377899

/-! ## A377899.P2476802826570997437

`fp[A175228(n+1)-1]-1`
-/

namespace A377899.P2476802826570997437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175228 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A377899.P2476802826570997437

namespace A377899

/-- `fp[A175228(n+1)-1]-1` -/
def P2476802826570997437.Spec : Prop :=
  ∀ n, P2476802826570997437.a n = A377899 (n + 1)

end A377899

