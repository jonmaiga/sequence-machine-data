import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A219301: Numbers having factorization Product_{i=1..m} p(i)^e(i) such that p(i) + e(i) is the same for each i.

The programs for A219301, there is no canonical definition to state claims against.
-/

/-! ## A219301.P10750434982933632424

`∪[A000961(1+n), A219302(n+1)]`
-/

namespace A219301.P10750434982933632424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A219301.P10750434982933632424

/-! ## A219301.P16357316692435903104

`∪[record[A068794(n+1)], A219302(n+1)]`
-/

namespace A219301.P16357316692435903104
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068794 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A219301.P16357316692435903104

/-! ## A219301.P1445735421317215403

`∪[A219302(n+1), record[A330691(n+1)]]`
-/

namespace A219301.P1445735421317215403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219302 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330691 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A219301.P1445735421317215403

/-! ## A219301.P6991964884918823383

`∪[comp[A074591(n+1)], A219302(n+1)]`
-/

namespace A219301.P6991964884918823383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074591 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A219301.P6991964884918823383

/-! ## A219301.P9206854676480385430

`∪[A000961(n+1), A361868(A220787(n+1))]`
-/

namespace A219301.P9206854676480385430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361868 (A220787 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A219301.P9206854676480385430

/-!
# A219302: Numbers having factorization Product_{i=1..m} p(i)^e(i) such that m > 1 and p(i) + e(i) is the same for each i.

The programs for A219302, there is no canonical definition to state claims against.
-/

/-! ## A219302.P7599743496992910246

`filter[A219301(n+1), A065202(#)]`
-/

namespace A219302.P7599743496992910246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A219302.P7599743496992910246

/-! ## A219302.P3516378770990829660

`filter[A219301(n+1), A143731(#)]`
-/

namespace A219302.P3516378770990829660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A219302.P3516378770990829660

/-! ## A219302.P6276601087680025160

`filter[A219301(n+1), A355447(#)]`
-/

namespace A219302.P6276601087680025160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A219302.P6276601087680025160

/-! ## A219302.P15918122498620190265

`filter[A219301(n+1), A402589(#)]`
-/

namespace A219302.P15918122498620190265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A219302.P15918122498620190265

/-! ## A219302.P225160149437659158

`∩[A005279(n+1), A219301(n+1)]`
-/

namespace A219302.P225160149437659158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219302.P225160149437659158

/-!
# A219303: Numbers which do not reach zero under the repeated iteration x -> floor(sqrt(x)) * (x - floor(sqrt(x))^2).

The programs for A219303, there is no canonical definition to state claims against.
-/

/-! ## A219303.P4856919170197715575

`∑[A219552(round(sqrt(n²+1)))]+2`
-/

namespace A219303.P4856919170197715575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219552 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A219303.P4856919170197715575

/-!
# A219304: Unchanging value maps: number of n X n binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 n X n array.

The programs for A219304, there is no canonical definition to state claims against.
-/

/-! ## A219304.P16149045034509206042

`A219310(∑[4*n]+1)`
-/

namespace A219304.P16149045034509206042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219304.P16149045034509206042

/-! ## A219304.P13646411003102410010

`record[A219310(A152271(n²))]`
-/

namespace A219304.P13646411003102410010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219304.P13646411003102410010

/-! ## A219304.P10603856425207498351

`record[A219310(Δ[A235355(n)])]`
-/

namespace A219304.P10603856425207498351
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219304.P10603856425207498351

/-! ## A219304.P17666971608270096581

`record[A219310(A330613(n+1))]`
-/

namespace A219304.P17666971608270096581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219304.P17666971608270096581

/-!
# A219305: Unchanging value maps: number of nX3 binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 nX3 array.

The programs for A219305, there is no canonical definition to state claims against.
-/

/-! ## A219305.P7791024751235933907

`A219310(∑[n+2]+4)`
-/

namespace A219305.P7791024751235933907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219305.P7791024751235933907

/-! ## A219305.P14461417287811730016

`record[A219310(n+4)/A219142(n+1)]`
-/

namespace A219305.P14461417287811730016
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219310 (n + 4) : ℚ) / (A219142 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219305.P14461417287811730016

/-!
# A219306: Unchanging value maps: number of nX4 binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 nX4 array.

The programs for A219306, there is no canonical definition to state claims against.
-/

/-! ## A219306.P2945742048100686991

`A219310(∑[n+3]+7)`
-/

namespace A219306.P2945742048100686991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219306.P2945742048100686991

/-!
# A219307: Unchanging value maps: number of nX5 binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 nX5 array.

The programs for A219307, there is no canonical definition to state claims against.
-/

/-! ## A219307.P18044725958184731912

`A219310(A167499(n+3))`
-/

namespace A219307.P18044725958184731912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A167499 (n + 3)).toNat

end

end A219307.P18044725958184731912

/-! ## A219307.P5452446817771891261

`A219310(A374005(n+1))`
-/

namespace A219307.P5452446817771891261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A374005 (n + 1)).toNat

end

end A219307.P5452446817771891261

/-!
# A219308: Unchanging value maps: number of nX6 binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 nX6 array.

The programs for A219308, there is no canonical definition to state claims against.
-/

/-! ## A219308.P4337952190594167256

`A219310(A056115(n)+21)`
-/

namespace A219308.P4337952190594167256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A056115 n + 21).toNat

end

end A219308.P4337952190594167256

/-! ## A219308.P16583541243349586451

`A219310(A374007(n+1))`
-/

namespace A219308.P16583541243349586451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A374007 (n + 1)).toNat

end

end A219308.P16583541243349586451

/-!
# A219309: Unchanging value maps: number of n X 7 binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 n X 7 array.

The programs for A219309, there is no canonical definition to state claims against.
-/

/-! ## A219309.P2842369554997711332

`A219310(A374008(n+1))`
-/

namespace A219309.P2842369554997711332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219310 (A374008 (n + 1)).toNat

end

end A219309.P2842369554997711332

/-!
# A219310: T(n,k)=Unchanging value maps: number of nXk binary arrays indicating the locations of corresponding elements unequal to no horizontal or vertical neighbor in a random 0..2 nXk array.

The programs for A219310, there is no canonical definition to state claims against.
-/

/-! ## A219310.P1007161133854295588

`A218765(n+1)+A088434(A277793(n+1))`
-/

namespace A219310.P1007161133854295588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218765 (n + 1) + A088434 (A277793 (n + 1)).toNat

end

end A219310.P1007161133854295588

/-! ## A219310.P9848778334495237420

`A218765(n+1)+A184955(A055231(n+4))`
-/

namespace A219310.P9848778334495237420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218765 (n + 1) + A184955 (A055231 (n + 4)).toNat

end

end A219310.P9848778334495237420

/-! ## A219310.P2952639043143008546

`A055572(A252820(n+1))`
-/

namespace A219310.P2952639043143008546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055572 (A252820 (n + 1)).toNat

end

end A219310.P2952639043143008546

/-! ## A219310.P12368176641887628473

`A132016(A218765(n+1))`
-/

namespace A219310.P12368176641887628473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132016 (A218765 (n + 1)).toNat

end

end A219310.P12368176641887628473

/-! ## A219310.P7509123964907334607

`A236674(A218765(n+1)+1)`
-/

namespace A219310.P7509123964907334607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236674 (A218765 (n + 1) + 1).toNat

end

end A219310.P7509123964907334607

/-!
# A219311: Number T(n,k) of standard Young tableaux for partitions of n into exactly k distinct parts; triangle T(n,k), n>=0, 0<=k<=A003056(n), read by rows.

The programs for A219311, there is no canonical definition to state claims against.
-/

/-! ## A219311.P3333066024768148918

`A082861(A373118(n)²)`
-/

namespace A219311.P3333066024768148918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082861 (A373118 n ^ 2).toNat

end

end A219311.P3333066024768148918

/-! ## A219311.P18140471917263652848

`A277537(floor(log2(A253087(n))))`
-/

namespace A219311.P18140471917263652848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277537 (Nat.log 2 (A253087 n).toNat)

end

end A219311.P18140471917263652848

/-! ## A219311.P7481300854325969714

`A130259(A351637(n)^A108104(n))`
-/

namespace A219311.P7481300854325969714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130259 (SequenceMachineLib.roundAway ((A351637 n : ℚ) ^ (A108104 n : ℤ))).toNat

end

end A219311.P7481300854325969714

/-! ## A219311.P8556712825201952592

`A258059(A094535(n))`
-/

namespace A219311.P8556712825201952592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258059 (A094535 n).toNat

end

end A219311.P8556712825201952592

/-!
# A219312: Composition of the binomial transform of Fibonacci numbers and the Catalan transform of Fibonacci numbers.

The programs for A219312, the canonical program `A219312.P4976015755134366941` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219312 has offset 0).

The definition of A219312 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219312.P4976015755134366941

`∑{#}[n, C(n, #)*A109262(#)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A219312

/-- `∑{#}[n, C(n, #)*A109262(#)]` -/
def P4976015755134366941.Spec : Prop :=
  ∀ n, P4976015755134366941.a n = A219312 n

theorem P4976015755134366941.correct : P4976015755134366941.Spec := by
  intro n
  simp only [A219312]

end A219312

/-! ## A219312.P9004275736602219401

`A262869(A155609(n))+A002620(n)`
-/

namespace A219312.P9004275736602219401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262869 (A155609 n).toNat + A002620 n

end

end A219312.P9004275736602219401

namespace A219312

/-- `A262869(A155609(n))+A002620(n)` -/
def P9004275736602219401.Spec : Prop :=
  ∀ n, P9004275736602219401.a n = A219312 n

end A219312

/-! ## A219312.P17152555974269652745

`A099266(n+1)-A338883(A238876(2*n))`
-/

namespace A219312.P17152555974269652745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099266 (n + 1) - A338883 (A238876 (2 * n)).toNat

end

end A219312.P17152555974269652745

namespace A219312

/-- `A099266(n+1)-A338883(A238876(2*n))` -/
def P17152555974269652745.Spec : Prop :=
  ∀ n, P17152555974269652745.a n = A219312 n

end A219312

/-!
# A219314: Composition of the inverse binomial transform of Fibonacci numbers and the Catalan transform of Fibonacci numbers.

The programs for A219314, the canonical program `A219314.P13268482731968327062` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219314 has offset 0).

The definition of A219314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 149 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219314.P17361081453312157164

`A188442(n)-a(n-1)` with `a(0)=0`
-/

namespace A219314.P17361081453312157164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A188442 n - a (n - 1)

end

end A219314.P17361081453312157164

namespace A219314

/-- `A188442(n)-a(n-1)` -/
def P17361081453312157164.Spec : Prop :=
  ∀ n, P17361081453312157164.a n = A219314 n

end A219314

/-! ## A219314.P3270581694463191154

`abs(∑[A033999(n)*A188442(n)])`
-/

namespace A219314.P3270581694463191154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A188442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A219314.P3270581694463191154

namespace A219314

/-- `abs(∑[A033999(n)*A188442(n)])` -/
def P3270581694463191154.Spec : Prop :=
  ∀ n, P3270581694463191154.a n = A219314 n

end A219314

/-! ## A219314.P7645257341899443483

`∑[A033999(n)*A188442(n)]*A056594(2*n)`
-/

namespace A219314.P7645257341899443483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A188442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A056594 (2 * n)

end

end A219314.P7645257341899443483

namespace A219314

/-- `∑[A033999(n)*A188442(n)]*A056594(2*n)` -/
def P7645257341899443483.Spec : Prop :=
  ∀ n, P7645257341899443483.a n = A219314 n

end A219314

/-! ## A219314.P13268482731968327062

`∑{#}[n, (-1)^(n-#)*C(n, #)*A109262(#)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A219314

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A109262(#)]` -/
def P13268482731968327062.Spec : Prop :=
  ∀ n, P13268482731968327062.a n = (A219314 n : ℚ)

end A219314

/-!
# A219316: Number of standard Young tableaux for partitions of n into exactly 3 distinct parts.

The programs for A219316, there is no canonical definition to state claims against.
-/

/-! ## A219316.P14582652556559334643

`A219311(eq[3, A237451(n+1)])`
-/

namespace A219316.P14582652556559334643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219311 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219316.P14582652556559334643

/-!
# A219317: Number of standard Young tableaux for partitions of n into exactly 4 distinct parts.

The programs for A219317, there is no canonical definition to state claims against.
-/

/-! ## A219317.P14262864027206837115

`A219311(eq[4, A237451(n+1)])`
-/

namespace A219317.P14262864027206837115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219311 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219317.P14262864027206837115

/-!
# A219318: Number of standard Young tableaux for partitions of n into exactly 5 distinct parts.

The programs for A219318, there is no canonical definition to state claims against.
-/

/-! ## A219318.P12111470623919379664

`A219311(eq[5, A237451(1+n)])`
-/

namespace A219318.P12111470623919379664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219311 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219318.P12111470623919379664

/-!
# A219319: Number of standard Young tableaux for partitions of n into exactly 6 distinct parts.

The programs for A219319, there is no canonical definition to state claims against.
-/

/-! ## A219319.P16473986574153692614

`A219311(eq[6, A237451(1+n)])`
-/

namespace A219319.P16473986574153692614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219311 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A219319.P16473986574153692614

/-!
# A219324: Positive integers n that are equal to the determinant of the circulant matrix formed by the decimal digits of n.

The programs for A219324, there is no canonical definition to state claims against.
-/

/-! ## A219324.P9959105432714865220

`A219327(A167619(n+1))`
-/

namespace A219324.P9959105432714865220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219327 (A167619 (n + 1)).toNat

end

end A219324.P9959105432714865220

/-! ## A219324.P14308469031462916370

`∩[A043713(n+1), A219326(n+1)]`
-/

namespace A219324.P14308469031462916370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219324.P14308469031462916370

/-! ## A219324.P597528736815213311

`∩[A043713(n+1), A219327(n+1)]`
-/

namespace A219324.P597528736815213311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219324.P597528736815213311

/-! ## A219324.P400393821143527571

`∩[A219326(n+1), A280823(n+1)]`
-/

namespace A219324.P400393821143527571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219324.P400393821143527571

/-!
# A219326: Positive integers m that are equal to the determinant of the circulant matrix formed by the decimal digits of m in reverse order.

The programs for A219326, there is no canonical definition to state claims against.
-/

/-! ## A219326.P17392164230138055638

`A219327(∑[A185044(n)!])`
-/

namespace A219326.P17392164230138055638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A185044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219327 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219326.P17392164230138055638

/-!
# A219327: Positive integers k that are equal to the absolute value of the determinant of the circulant matrix formed by the decimal digits of k.

The programs for A219327, there is no canonical definition to state claims against.
-/

/-! ## A219327.P17711962664774103178

`∪[A219324(n+1), A219326(n+1)]`
-/

namespace A219327.P17711962664774103178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A219327.P17711962664774103178

/-! ## A219327.P11951330021831187918

`eq[n, abs(A177894(A028310(n)))]`
-/

namespace A219327.P11951330021831187918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A177894 (A028310 n).toNat|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219327.P11951330021831187918

/-! ## A219327.P9995468495027958819

`eq[A028310(n)², A177894(n)²]`
-/

namespace A219327.P9995468495027958819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177894 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A219327.P9995468495027958819

/-! ## A219327.P12798473456344993460

`A219326(A076084(n+1))`
-/

namespace A219327.P12798473456344993460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (A076084 (n + 1)).toNat

end

end A219327.P12798473456344993460

/-! ## A219327.P18147644589901287055

`A219326(A043320(n+1))`
-/

namespace A219327.P18147644589901287055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219326 (A043320 (n + 1)).toNat

end

end A219327.P18147644589901287055

/-!
# A219330: Number of random selections (with replacement) needed from a normal population to assure a greater than one-half chance that the selected group contains the top 10th percentile individual, top 1st percentile individual, the 0.1 percentile, 0.01 percentile etc...

The programs for A219330, there is no canonical definition to state claims against.
-/

/-! ## A219330.P9741006528699582564

`floor((A002283(n+1)-1)*log(2))+2`
-/

namespace A219330.P9741006528699582564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002283 (n + 1) - 1 : ℝ) * Real.log (2 : ℝ)⌋ + 2

end

end A219330.P9741006528699582564

/-!
# A219338: Numbers n for which n = (tau(n) - 1)^k with integer k.

The programs for A219338, there is no canonical definition to state claims against.
-/

/-! ## A219338.P13496499387326162231

`A277208(n+2)-1`
-/

namespace A219338.P13496499387326162231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277208 (n + 2) - 1

end

end A219338.P13496499387326162231

/-! ## A219338.P5673845584426437693

`A321800(n)+A277208(n+2)`
-/

namespace A219338.P5673845584426437693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 n + A277208 (n + 2)

end

end A219338.P5673845584426437693

/-! ## A219338.P12596031617186797124

`A305974(A005384(n+1))+A277208(n+2)`
-/

namespace A219338.P12596031617186797124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305974 (A005384 (n + 1)).toNat + A277208 (n + 2)

end

end A219338.P12596031617186797124

/-! ## A219338.P3178591750836892774

`A318656(A107692(n+1))+A277208(n+2)`
-/

namespace A219338.P3178591750836892774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318656 (A107692 (n + 1)).toNat + A277208 (n + 2)

end

end A219338.P3178591750836892774

/-! ## A219338.P378537011376706478

`A318656(A270999(n+1))+A277208(n+2)`
-/

namespace A219338.P378537011376706478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318656 (A270999 (n + 1)).toNat + A277208 (n + 2)

end

end A219338.P378537011376706478

/-!
# A219339: Number of standard Young tableaux for partitions of n into distinct parts with largest part floor(sqrt(2*n)+1/2).

The programs for A219339, there is no canonical definition to state claims against.
-/

/-! ## A219339.P3919398884048419318

`A219356(∑[n]-A006463(n))`
-/

namespace A219339.P3919398884048419318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219356 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006463 n).toNat

end

end A219339.P3919398884048419318

/-!
# A219340: Numbers not multiples of 9 whose digital sum coincides with digital sum of their largest proper divisor.

The programs for A219340, there is no canonical definition to state claims against.
-/

/-! ## A219340.P3093178353393190329

`A332798(eq[A008723(n), A229079(n)]+1)`
-/

namespace A219340.P3093178353393190329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008723 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332798 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A219340.P3093178353393190329

/-!
# A219341: Least prime k such that k*2^n + 1 divides 2^k - 1, or 0 if no such prime exists.

The programs for A219341, there is no canonical definition to state claims against.
-/

/-! ## A219341.P1987873155972878725

`A200924(a(n-1))` with `a(0)=2, a(1)=3, a(2)=0, a(3)=11`
-/

namespace A219341.P1987873155972878725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 0, 11] fun n a =>
  A200924 (a (n - 1)).toNat

end

end A219341.P1987873155972878725

/-!
# A219342: O.g.f. satisfies: A(x) = Sum_{n>=0} n^n * x^n * A(n^3*x)^n/n! * exp(-n*x*A(n^3*x)).

The programs for A219342, there is no canonical definition to state claims against.
-/

/-! ## A219342.P18239993123304473386

`A277203(floor(n/∏{p}[n+1, #])+1+C(n, 2))`
-/

namespace A219342.P18239993123304473386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277203 (⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)⌋ + (1 + Nat.choose n 2 : ℤ)).toNat

end

end A219342.P18239993123304473386

/-!
# A219347: Number of partitions of n into distinct parts with smallest possible largest part.

The programs for A219347, there is no canonical definition to state claims against.
-/

/-! ## A219347.P3498245503664746490

`A000009(col(ceil(sqrt(2*n+1))²-n))`
-/

namespace A219347.P3498245503664746490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (SequenceMachineLib.triCol (⌈Real.sqrt (2 * n + 1 : ℝ)⌉ ^ 2 - (n : ℤ)).toNat)

end

end A219347.P3498245503664746490

/-! ## A219347.P4125143346284276871

`A111133(A193592(n))+1`
-/

namespace A219347.P4125143346284276871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 (A193592 n).toNat + 1

end

end A219347.P4125143346284276871

/-! ## A219347.P11586907783615659153

`A117409(A193592(n)+2)`
-/

namespace A219347.P11586907783615659153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117409 (A193592 n + 2).toNat

end

end A219347.P11586907783615659153

/-! ## A219347.P11582348036345197780

`A035457(2*A193592(n))`
-/

namespace A219347.P11582348036345197780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * A193592 n).toNat

end

end A219347.P11582348036345197780

/-! ## A219347.P18293267994612668008

`A068049(A233583(1+n))-1`
-/

namespace A219347.P18293267994612668008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068049 (A233583 (1 + n)).toNat - 1

end

end A219347.P18293267994612668008

/-! ## A219347.P531651404760637181

`A050361(2^A193592(n))`
-/

namespace A219347.P531651404760637181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050361 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A193592 n : ℤ))).toNat

end

end A219347.P531651404760637181

/-!
# A219348: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X n array.

The programs for A219348, there is no canonical definition to state claims against.
-/

/-! ## A219348.P5021491702017199084

`A219354(∑[4*n]+1)`
-/

namespace A219348.P5021491702017199084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219348.P5021491702017199084

/-!
# A219349: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.

The programs for A219349, the canonical program `A219349.P4350561497736604169` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219349 has offset 1).

The definition of A219349 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219349.P5608180088050697861

`ogf((3-12x+23x^2-25x^3+17x^4-7x^5+3x^6-x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219349.P5608180088050697861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -12, 23, -25, 17, -7, 3, -1] [1, -5, 10, -10, 5, -1] n

end

end A219349.P5608180088050697861

namespace A219349

/-- `ogf((3-12x+23x^2-25x^3+17x^4-7x^5+3x^6-x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5608180088050697861.Spec : Prop :=
  ∀ n, P5608180088050697861.a n = A219349 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5608180088050697861.correct : P5608180088050697861.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219349, Nat.add_sub_cancel, A219349.P5608180088050697861.a, A219349.P4350561497736604169.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219349

/-! ## A219349.P4350561497736604169

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=3, a(2)=8, a(3)=15, a(4)=27, a(5)=46, a(6)=76, a(7)=122`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219349

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P4350561497736604169.Spec : Prop :=
  ∀ n, P4350561497736604169.a n = A219349 (n + 1)

theorem P4350561497736604169.correct : P4350561497736604169.Spec := by
  intro n
  simp only [A219349, Nat.add_sub_cancel]

end A219349

/-! ## A219349.P12617381638728386931

`A219354(∑[n+2]+4)`
-/

namespace A219349.P12617381638728386931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219349.P12617381638728386931

namespace A219349

/-- `A219354(∑[n+2]+4)` -/
def P12617381638728386931.Spec : Prop :=
  ∀ n, P12617381638728386931.a n = A219349 (n + 1)

end A219349

/-!
# A219350: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 4 array.

The programs for A219350, the canonical program `A219350.P14308880660772026362` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219350 has offset 1).

The definition of A219350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219350.P14308880660772026362

`ogf((4-32x+123x^2-292x^3+474x^4-555x^5+496x^6-364x^7+235x^8-139x^9+82x^10-48x^11+22x^12-7x^13+3x^14-x^15)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219350

/-- `ogf((4-32x+123x^2-292x^3+474x^4-555x^5+496x^6-364x^7+235x^8-139x^9+82x^10-48x^11+22x^12-7x^13+3x^14-x^15)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P14308880660772026362.Spec : Prop :=
  ∀ n, P14308880660772026362.a n = A219350 (n + 1)

theorem P14308880660772026362.correct : P14308880660772026362.Spec := by
  intro n
  simp only [A219350, Nat.add_sub_cancel]

end A219350

/-! ## A219350.P10605988636138165385

`A219354(∑[n+3]+7)`
-/

namespace A219350.P10605988636138165385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219350.P10605988636138165385

namespace A219350

/-- `A219354(∑[n+3]+7)` -/
def P10605988636138165385.Spec : Prop :=
  ∀ n, P10605988636138165385.a n = A219350 (n + 1)

end A219350

/-!
# A219351: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX5 array.

The programs for A219351, there is no canonical definition to state claims against.
-/

/-! ## A219351.P17919455138259193388

`A219354(A374005(n+1))`
-/

namespace A219351.P17919455138259193388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (A374005 (n + 1)).toNat

end

end A219351.P17919455138259193388

/-!
# A219352: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX6 array.

The programs for A219352, there is no canonical definition to state claims against.
-/

/-! ## A219352.P17766194606714415678

`A219354(∑[n+5]+16)`
-/

namespace A219352.P17766194606714415678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A219352.P17766194606714415678

/-!
# A219353: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX7 array.

The programs for A219353, there is no canonical definition to state claims against.
-/

/-! ## A219353.P12701701766251515540

`A219354(A374008(n+1))`
-/

namespace A219353.P12701701766251515540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219354 (A374008 (n + 1)).toNat

end

end A219353.P12701701766251515540

/-!
# A219354: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nXk array.

The programs for A219354, there is no canonical definition to state claims against.
-/

/-! ## A219354.P16374408098214545116

`A122066(A217547(n+1))`
-/

namespace A219354.P16374408098214545116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122066 (A217547 (n + 1)).toNat

end

end A219354.P16374408098214545116

/-! ## A219354.P3364087014444879330

`A131830(n)+A002324(A000041(2*n))`
-/

namespace A219354.P3364087014444879330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131830 n + A002324 (A000041 (2 * n)).toNat

end

end A219354.P3364087014444879330

/-! ## A219354.P2363152596450879023

`∑{p}[A188508(n+1), A244160(A197433(#))]`
-/

namespace A219354.P2363152596450879023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188508 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A244160 (A197433 p).toNat

end

end A219354.P2363152596450879023

/-! ## A219354.P14652651383107921220

`A270393(A219502(n+1))%19-A029954(A007318(n))`
-/

namespace A219354.P14652651383107921220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270393 (A219502 (n + 1)).toNat) 19 - A029954 (A007318 n).toNat

end

end A219354.P14652651383107921220

/-!
# A219355: Size of the edge set of the Generalized Lucas Cube Q_n(111).

The programs for A219355, the canonical program `A219355.P10789502985892615376` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219355 has offset 0).

The definition of A219355 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219355.P10789502985892615376

`ogf((x+2x^2-6x^4+2x^5+8x^6+5x^7+2x^8)/(1-2x-x^2+3x^4+2x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219355

/-- `ogf((x+2x^2-6x^4+2x^5+8x^6+5x^7+2x^8)/(1-2x-x^2+3x^4+2x^5+x^6))` -/
def P10789502985892615376.Spec : Prop :=
  ∀ n, P10789502985892615376.a n = A219355 n

theorem P10789502985892615376.correct : P10789502985892615376.Spec := by
  intro n
  simp only [A219355]

end A219355

/-! ## A219355.P15241265649248358033

`n*A003056(A239106(n)+1)`
-/

namespace A219355.P15241265649248358033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003056 (A239106 n + 1).toNat

end

end A219355.P15241265649248358033

namespace A219355

/-- `n*A003056(A239106(n)+1)` -/
def P15241265649248358033.Spec : Prop :=
  ∀ n, P15241265649248358033.a n = A219355 n

end A219355

/-! ## A219355.P13329284039640188083

`n*A122921(A149936(n))`
-/

namespace A219355.P13329284039640188083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A122921 (A149936 n).toNat

end

end A219355.P13329284039640188083

namespace A219355

/-- `n*A122921(A149936(n))` -/
def P13329284039640188083.Spec : Prop :=
  ∀ n, P13329284039640188083.a n = A219355 n

end A219355

/-! ## A219355.P11110838243385379515

`n*A307707(A071747(n))`
-/

namespace A219355.P11110838243385379515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A307707 (A071747 n).toNat

end

end A219355.P11110838243385379515

namespace A219355

/-- `n*A307707(A071747(n))` -/
def P11110838243385379515.Spec : Prop :=
  ∀ n, P11110838243385379515.a n = A219355 n

end A219355

/-! ## A219355.P4309096721953827241

`n*A122921(A020992(2*n))`
-/

namespace A219355.P4309096721953827241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A122921 (A020992 (2 * n)).toNat

end

end A219355.P4309096721953827241

namespace A219355

/-- `n*A122921(A020992(2*n))` -/
def P4309096721953827241.Spec : Prop :=
  ∀ n, P4309096721953827241.a n = A219355 n

end A219355

/-!
# A219358: G.f. satisfies: A(x) = Sum_{n>=0} n! * x^n * A(x)^(n*(n-1)/2).

The programs for A219358, there is no canonical definition to state claims against.
-/

/-! ## A219358.P14455987759361717252

`A057363(A034839(n)+A000670(n))`
-/

namespace A219358.P14455987759361717252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057363 (A034839 n + A000670 n).toNat

end

end A219358.P14455987759361717252

/-! ## A219358.P8127035174322747283

`A096921(n)+A057363(A052875(n))`
-/

namespace A219358.P8127035174322747283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096921 n + A057363 (A052875 n).toNat

end

end A219358.P8127035174322747283

/-!
# A219359: G.f. satisfies: A(x) = Sum_{n>=0} n! * x^n * A(x)^(n*(n+1)/2).

The programs for A219359, there is no canonical definition to state claims against.
-/

/-! ## A219359.P11130757268533748781

`floor(A272605((n+2)^n+1)/2)`
-/

namespace A219359.P11130757268533748781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A272605 ((n + 2) ^ n + 1) : ℚ) / 2⌋

end

end A219359.P11130757268533748781

/-! ## A219359.P354335864114756945

`A127757(2*n²*a(n-1))` with `a(0)=1`
-/

namespace A219359.P354335864114756945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A127757 (2 * ((n ^ 2 : ℤ) * a (n - 1))).toNat

end

end A219359.P354335864114756945

/-!
# A219361: Positive integers n such that the ring of integers of Q(sqrt n) is a UFD.

The programs for A219361, there is no canonical definition to state claims against.
-/

/-! ## A219361.P2683730819839561121

`eq[1, A202053(1+n)]+1`
-/

namespace A219361.P2683730819839561121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A219361.P2683730819839561121

/-! ## A219361.P8787243200029647949

`record[(n+1)/A202053(n+1)]`
-/

namespace A219361.P8787243200029647949
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A202053 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219361.P8787243200029647949

/-! ## A219361.P3607697152804323022

`record[n+1-A255324(A202053(n+1)²²+1)]`
-/

namespace A219361.P3607697152804323022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A255324 ((A202053 (n + 1) ^ 2) ^ 2 + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219361.P3607697152804323022

/-! ## A219361.P852975821271089480

`lt[A000161(A000290(3*n)), A034444(n+1)]`
-/

namespace A219361.P852975821271089480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (A000290 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219361.P852975821271089480

/-!
# A219362: Numbers k such that the product of divisors of sigma(k) is divisible by the product of divisors of k.

The programs for A219362, there is no canonical definition to state claims against.
-/

/-! ## A219362.P11867599111272103605

`A263928(A073956(n+1))`
-/

namespace A219362.P11867599111272103605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263928 (A073956 (n + 1)).toNat

end

end A219362.P11867599111272103605

/-!
# A219364: Numbers k whose product of divisors is greater than the product of divisors of sigma(k).

The programs for A219364, there is no canonical definition to state claims against.
-/

/-! ## A219364.P15245882425971670197

`A073804(lt[A073798(n+1), A073837(n+1)])`
-/

namespace A219364.P15245882425971670197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073804 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A219364.P15245882425971670197

/-!
# A219366: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X n array.

The programs for A219366, there is no canonical definition to state claims against.
-/

/-! ## A219366.P7519476520847205654

`A219373(∑[4*n]+1)`
-/

namespace A219366.P7519476520847205654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219366.P7519476520847205654

/-!
# A219367: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.

The programs for A219367, the canonical program `A219367.P4424970107245075365` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219367 has offset 1).

The definition of A219367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219367.P4424970107245075365

`ogf((4-23x+87x^2-215x^3+349x^4-353x^5+219x^6-84x^7+25x^8-6x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219367

/-- `ogf((4-23x+87x^2-215x^3+349x^4-353x^5+219x^6-84x^7+25x^8-6x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P4424970107245075365.Spec : Prop :=
  ∀ n, P4424970107245075365.a n = A219367 (n + 1)

theorem P4424970107245075365.correct : P4424970107245075365.Spec := by
  intro n
  simp only [A219367, Nat.add_sub_cancel]

end A219367

/-! ## A219367.P10585865084067888007

`A219373(∑[n+1]+2)`
-/

namespace A219367.P10585865084067888007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219367.P10585865084067888007

namespace A219367

/-- `A219373(∑[n+1]+2)` -/
def P10585865084067888007.Spec : Prop :=
  ∀ n, P10585865084067888007.a n = A219367 (n + 1)

end A219367

/-! ## A219367.P17788765131887334996

`record[A219373(n+1)/A156366(n)]`
-/

namespace A219367.P17788765131887334996
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219373 (n + 1) : ℚ) / (A156366 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219367.P17788765131887334996

namespace A219367

/-- `record[A219373(n+1)/A156366(n)]` -/
def P17788765131887334996.Spec : Prop :=
  ∀ n, P17788765131887334996.a n = (A219367 (n + 1) : ℚ)

end A219367

/-! ## A219367.P11775879012984136814

`record[A219373(n+1)/A162975(n)]`
-/

namespace A219367.P11775879012984136814
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219373 (n + 1) : ℚ) / (A162975 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219367.P11775879012984136814

namespace A219367

/-- `record[A219373(n+1)/A162975(n)]` -/
def P11775879012984136814.Spec : Prop :=
  ∀ n, P11775879012984136814.a n = (A219367 (n + 1) : ℚ)

end A219367

/-! ## A219367.P9422928129132360250

`record[gcd(A002262(n), A219373(n+2))]`
-/

namespace A219367.P9422928129132360250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A219373 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219367.P9422928129132360250

namespace A219367

/-- `record[gcd(A002262(n), A219373(n+2))]` -/
def P9422928129132360250.Spec : Prop :=
  ∀ n, (P9422928129132360250.a n : ℤ) = A219367 (n + 1)

end A219367

/-!
# A219368: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX3 array.

The programs for A219368, there is no canonical definition to state claims against.
-/

/-! ## A219368.P10376373077624864044

`A219373(∑[n+2]+4)`
-/

namespace A219368.P10376373077624864044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219368.P10376373077624864044

/-! ## A219368.P4646557269844719203

`record[A219373(A158823(n+1)+3)]`
-/

namespace A219368.P4646557269844719203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (A158823 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219368.P4646557269844719203

/-! ## A219368.P13070908607538973697

`record[A219373(n+4)/A225469(n)]`
-/

namespace A219368.P13070908607538973697
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219373 (n + 4) : ℚ) / (A225469 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219368.P13070908607538973697

/-!
# A219369: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX4 array.

The programs for A219369, there is no canonical definition to state claims against.
-/

/-! ## A219369.P16872097638115872979

`A219373(∑[n+3]+7)`
-/

namespace A219369.P16872097638115872979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219369.P16872097638115872979

/-!
# A219370: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX5 array.

The programs for A219370, there is no canonical definition to state claims against.
-/

/-! ## A219370.P503692625385180609

`A219373(A374005(n+1))`
-/

namespace A219370.P503692625385180609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (A374005 (n + 1)).toNat

end

end A219370.P503692625385180609

/-!
# A219371: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX6 array.

The programs for A219371, there is no canonical definition to state claims against.
-/

/-! ## A219371.P9649913816104507242

`A219373(A374007(n+1))`
-/

namespace A219371.P9649913816104507242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (A374007 (n + 1)).toNat

end

end A219371.P9649913816104507242

/-!
# A219372: Number of n X 7 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 7 array.

The programs for A219372, there is no canonical definition to state claims against.
-/

/-! ## A219372.P9072049889598332635

`A219373(A374008(n+1))`
-/

namespace A219372.P9072049889598332635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219373 (A374008 (n + 1)).toNat

end

end A219372.P9072049889598332635

/-!
# A219373: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nXk array.

The programs for A219373, there is no canonical definition to state claims against.
-/

/-! ## A219373.P594323514789053086

`A072088(A220931(n+1))`
-/

namespace A219373.P594323514789053086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A220931 (n + 1)).toNat

end

end A219373.P594323514789053086

/-! ## A219373.P17784140700636192171

`A072089(A221828(n+1)+A220204(n+1))`
-/

namespace A219373.P17784140700636192171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A221828 (n + 1) + A220204 (n + 1)).toNat

end

end A219373.P17784140700636192171

/-! ## A219373.P2763855883254479039

`A219828(xor(A052426(n+1), A093057(n+1)))`
-/

namespace A219373.P2763855883254479039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219828 (Int.xor (A052426 (n + 1)) (A093057 (n + 1))).toNat

end

end A219373.P2763855883254479039

/-!
# A219375: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X n array.

The programs for A219375, there is no canonical definition to state claims against.
-/

/-! ## A219375.P5736932643879798650

`A219381(∑[4*n]+1)`
-/

namespace A219375.P5736932643879798650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219375.P5736932643879798650

/-! ## A219375.P2203388388797754938

`record[A219381(Δ[A235355(n)])]`
-/

namespace A219375.P2203388388797754938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219375.P2203388388797754938

/-! ## A219375.P14487837453792085234

`record[gcd(A219381(n+1), A323833(n))]`
-/

namespace A219375.P14487837453792085234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A219381 (n + 1)) (A323833 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219375.P14487837453792085234

/-!
# A219376: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX3 array.

The programs for A219376, there is no canonical definition to state claims against.
-/

/-! ## A219376.P10066704844966557690

`A219381(∑[n+3]+1)`
-/

namespace A219376.P10066704844966557690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219376.P10066704844966557690

/-! ## A219376.P3606901167706447851

`record[A219381(A198464(n+1))]`
-/

namespace A219376.P3606901167706447851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219376.P3606901167706447851

/-!
# A219377: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX4 array.

The programs for A219377, there is no canonical definition to state claims against.
-/

/-! ## A219377.P14607014095234444660

`A219381(∑[n+4]+3)`
-/

namespace A219377.P14607014095234444660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219377.P14607014095234444660

/-!
# A219378: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX5 array.

The programs for A219378, there is no canonical definition to state claims against.
-/

/-! ## A219378.P3534484315448530548

`A219381(Δ[A264443(n)])`
-/

namespace A219378.P3534484315448530548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (f1 (n + 1) - f1 n).toNat

end

end A219378.P3534484315448530548

/-!
# A219379: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX6 array.

The programs for A219379, there is no canonical definition to state claims against.
-/

/-! ## A219379.P2741347464797268202

`A219381(A052905(n+3))`
-/

namespace A219379.P2741347464797268202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A052905 (n + 3)).toNat

end

end A219379.P2741347464797268202

/-!
# A219380: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX7 array.

The programs for A219380, there is no canonical definition to state claims against.
-/

/-! ## A219380.P1751632431616306668

`A219381(A055999(n+4))`
-/

namespace A219380.P1751632431616306668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A055999 (n + 4)).toNat

end

end A219380.P1751632431616306668

/-!
# A219382: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 2 X n array.

The programs for A219382, the canonical program `A219382.P11930171981713289880` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219382 has offset 1).

The definition of A219382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219382.P4617160924387772735

`ogf((6-23x+39x^2-35x^3+15x^4+5x^5-14x^6+13x^7-6x^8+x^9)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219382.P4617160924387772735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -23, 39, -35, 15, 5, -14, 13, -6, 1] [1, -5, 10, -10, 5, -1] n

end

end A219382.P4617160924387772735

namespace A219382

/-- `ogf((6-23x+39x^2-35x^3+15x^4+5x^5-14x^6+13x^7-6x^8+x^9)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4617160924387772735.Spec : Prop :=
  ∀ n, P4617160924387772735.a n = A219382 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4617160924387772735.correct : P4617160924387772735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219382, Nat.add_sub_cancel, A219382.P4617160924387772735.a, A219382.P11930171981713289880.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219382

/-! ## A219382.P11930171981713289880

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=6, a(1)=7, a(2)=14, a(3)=25, a(4)=40, a(5)=66, a(6)=103, a(7)=157, a(8)=234, a(9)=341`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219382

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P11930171981713289880.Spec : Prop :=
  ∀ n, P11930171981713289880.a n = A219382 (n + 1)

theorem P11930171981713289880.correct : P11930171981713289880.Spec := by
  intro n
  simp only [A219382, Nat.add_sub_cancel]

end A219382

/-! ## A219382.P14383113772512668962

`A219381(∑[n+1]+2)`
-/

namespace A219382.P14383113772512668962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219382.P14383113772512668962

namespace A219382

/-- `A219381(∑[n+1]+2)` -/
def P14383113772512668962.Spec : Prop :=
  ∀ n, P14383113772512668962.a n = A219382 (n + 1)

end A219382

/-! ## A219382.P17785292704332781290

`record[A219381(A129502(n+1)+2)]`
-/

namespace A219382.P17785292704332781290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A129502 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219382.P17785292704332781290

namespace A219382

/-- `record[A219381(A129502(n+1)+2)]` -/
def P17785292704332781290.Spec : Prop :=
  ∀ n, P17785292704332781290.a n = A219382 (n + 1)

end A219382

/-! ## A219382.P5746033768024212629

`record[gcd(A002262(n+1), A219381(n+3))]`
-/

namespace A219382.P5746033768024212629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 (n + 1)) (A219381 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219382.P5746033768024212629

namespace A219382

/-- `record[gcd(A002262(n+1), A219381(n+3))]` -/
def P5746033768024212629.Spec : Prop :=
  ∀ n, (P5746033768024212629.a n : ℤ) = A219382 (n + 1)

end A219382

/-!
# A219383: Number of 3Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 3Xn array.

The programs for A219383, there is no canonical definition to state claims against.
-/

/-! ## A219383.P9888888818659741968

`A219381(∑[n+2]+4)`
-/

namespace A219383.P9888888818659741968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219383.P9888888818659741968

/-!
# A219384: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 4Xn array.

The programs for A219384, there is no canonical definition to state claims against.
-/

/-! ## A219384.P12903938975237196356

`A219381(A141214(n)+7)`
-/

namespace A219384.P12903938975237196356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A141214 n + 7).toNat

end

end A219384.P12903938975237196356

/-!
# A219385: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 5Xn array.

The programs for A219385, there is no canonical definition to state claims against.
-/

/-! ## A219385.P246877777293769841

`A219381(A167499(n+3))`
-/

namespace A219385.P246877777293769841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A167499 (n + 3)).toNat

end

end A219385.P246877777293769841

/-!
# A219386: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 6Xn array.

The programs for A219386, there is no canonical definition to state claims against.
-/

/-! ## A219386.P8665403355749733697

`A219381(A166136(n+4))`
-/

namespace A219386.P8665403355749733697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A166136 (n + 4)).toNat

end

end A219386.P8665403355749733697

/-!
# A219387: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 7Xn array.

The programs for A219387, there is no canonical definition to state claims against.
-/

/-! ## A219387.P306335482010871218

`A219381(A056119(n)+28)`
-/

namespace A219387.P306335482010871218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219381 (A056119 n + 28).toNat

end

end A219387.P306335482010871218

/-!
# A219389: Numbers k such that 13*k+1 is a square.

The programs for A219389, the canonical program `A219389.P14093031656189874737` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219389 has offset 1).

The definition of A219389 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219389.P5314757886822765090

`ogf((11x+4x^2+11x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A219389.P5314757886822765090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 4, 11] [1, -1, -2, 2, 1, -1] n

end

end A219389.P5314757886822765090

namespace A219389

/-- `ogf((11x+4x^2+11x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5314757886822765090.Spec : Prop :=
  ∀ n, P5314757886822765090.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P14093031656189874737

`((13*floor((n+1)/2)+(-1)^(n+2))²-1)/13`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219389

/-- `((13*floor((n+1)/2)+(-1)^(n+2))²-1)/13` -/
def P14093031656189874737.Spec : Prop :=
  ∀ n, P14093031656189874737.a n = (A219389 (n + 1) : ℚ)

end A219389

/-! ## A219389.P3312770288087495416

`∑[(2+9*n%2)*n]`
-/

namespace A219389.P3312770288087495416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + 9 * (n % 2)) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P3312770288087495416

namespace A219389

/-- `∑[(2+9*n%2)*n]` -/
def P3312770288087495416.Spec : Prop :=
  ∀ n, (P3312770288087495416.a n : ℤ) = A219389 (n + 1)

end A219389

/-! ## A219389.P2518436638145502425

`∑[(10^and(1, n)+1)*n]`
-/

namespace A219389.P2518436638145502425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (10 ^ Nat.land 1 n + 1) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P2518436638145502425

namespace A219389

/-- `∑[(10^and(1, n)+1)*n]` -/
def P2518436638145502425.Spec : Prop :=
  ∀ n, (P2518436638145502425.a n : ℤ) = A219389 (n + 1)

end A219389

/-! ## A219389.P14245651240023798239

`∑[n*∑[-a(n-1)]]` with `a(0)=2, a(1)=9`
-/

namespace A219389.P14245651240023798239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n f2 =>
  -f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P14245651240023798239

namespace A219389

/-- `∑[n*∑[-a(n-1)]]` -/
def P14245651240023798239.Spec : Prop :=
  ∀ n, P14245651240023798239.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P16844397723006231804

`∑[3-a(n-1)]²+n²+n` with `a(0)=0`
-/

namespace A219389.P16844397723006231804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n ^ 2 + n : ℤ)

end

end A219389.P16844397723006231804

namespace A219389

/-- `∑[3-a(n-1)]²+n²+n` -/
def P16844397723006231804.Spec : Prop :=
  ∀ n, P16844397723006231804.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P5680331940396756049

`∑[n*(A010691(n)+1)]`
-/

namespace A219389.P5680331940396756049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010691 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P5680331940396756049

namespace A219389

/-- `∑[n*(A010691(n)+1)]` -/
def P5680331940396756049.Spec : Prop :=
  ∀ n, P5680331940396756049.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P2923601275980673196

`∑[n*(A010680(n)+2)]`
-/

namespace A219389.P2923601275980673196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010680 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P2923601275980673196

namespace A219389

/-- `∑[n*(A010680(n)+2)]` -/
def P2923601275980673196.Spec : Prop :=
  ∀ n, P2923601275980673196.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P6249444743037344874

`∑[n*and(11, A280193(n))]`
-/

namespace A219389.P6249444743037344874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land 11 (A280193 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P6249444743037344874

namespace A219389

/-- `∑[n*and(11, A280193(n))]` -/
def P6249444743037344874.Spec : Prop :=
  ∀ n, P6249444743037344874.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P2364467066961055755

`∑[abs(n-3*n*A010685(n))]`
-/

namespace A219389.P2364467066961055755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - 3 * ((n : ℤ) * A010685 n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P2364467066961055755

namespace A219389

/-- `∑[abs(n-3*n*A010685(n))]` -/
def P2364467066961055755.Spec : Prop :=
  ∀ n, P2364467066961055755.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P1371881704726626705

`∑[9*n*and(1, n)*A166486(n)+2*n]`
-/

namespace A219389.P1371881704726626705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 * (n * Nat.land 1 n) : ℤ) * A166486 n + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219389.P1371881704726626705

namespace A219389

/-- `∑[9*n*and(1, n)*A166486(n)+2*n]` -/
def P1371881704726626705.Spec : Prop :=
  ∀ n, P1371881704726626705.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P6698857981463509861

`A394829(n)+A074378(n)`
-/

namespace A219389.P6698857981463509861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394829 n + A074378 n

end

end A219389.P6698857981463509861

namespace A219389

/-- `A394829(n)+A074378(n)` -/
def P6698857981463509861.Spec : Prop :=
  ∀ n, P6698857981463509861.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P14306952691905843881

`A049598(n)-A303814(n)`
-/

namespace A219389.P14306952691905843881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049598 n - A303814 n

end

end A219389.P14306952691905843881

namespace A219389

/-- `A049598(n)-A303814(n)` -/
def P14306952691905843881.Spec : Prop :=
  ∀ n, P14306952691905843881.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P17238110328090010529

`A298037(n)-A062317(n+1)`
-/

namespace A219389.P17238110328090010529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298037 n - A062317 (n + 1)

end

end A219389.P17238110328090010529

namespace A219389

/-- `A298037(n)-A062317(n+1)` -/
def P17238110328090010529.Spec : Prop :=
  ∀ n, P17238110328090010529.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P2275072679031705692

`A219191(n+1)+A036498(n+1)`
-/

namespace A219389.P2275072679031705692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219191 (n + 1) + A036498 (n + 1)

end

end A219389.P2275072679031705692

namespace A219389

/-- `A219191(n+1)+A036498(n+1)` -/
def P2275072679031705692.Spec : Prop :=
  ∀ n, P2275072679031705692.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P13332104277357342977

`A219190(n+1)+A154260(n+1)`
-/

namespace A219389.P13332104277357342977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219190 (n + 1) + A154260 (n + 1)

end

end A219389.P13332104277357342977

namespace A219389

/-- `A219190(n+1)+A154260(n+1)` -/
def P13332104277357342977.Spec : Prop :=
  ∀ n, P13332104277357342977.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P7472621784222519654

`A219396(n+1)+A002378(n)-A132356(n)`
-/

namespace A219389.P7472621784222519654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219396 (n + 1) + (A002378 n - A132356 n)

end

end A219389.P7472621784222519654

namespace A219389

/-- `A219396(n+1)+A002378(n)-A132356(n)` -/
def P7472621784222519654.Spec : Prop :=
  ∀ n, P7472621784222519654.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P14137285714050948160

`A219191(n+1)+A132356(n)-A074378(n)`
-/

namespace A219389.P14137285714050948160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219191 (n + 1) + (A132356 n - A074378 n)

end

end A219389.P14137285714050948160

namespace A219389

/-- `A219191(n+1)+A132356(n)-A074378(n)` -/
def P14137285714050948160.Spec : Prop :=
  ∀ n, P14137285714050948160.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P8297281667880713482

`(A113802(n+1)-A110654(n))*A110654(n)`
-/

namespace A219389.P8297281667880713482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A113802 (n + 1) - A110654 n) * A110654 n

end

end A219389.P8297281667880713482

namespace A219389

/-- `(A113802(n+1)-A110654(n))*A110654(n)` -/
def P8297281667880713482.Spec : Prop :=
  ∀ n, P8297281667880713482.a n = A219389 (n + 1)

end A219389

/-! ## A219389.P4790443657510992034

`A057570(n+1)+A154260(n+1)+A001318(n)`
-/

namespace A219389.P4790443657510992034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057570 (n + 1) + (A154260 (n + 1) + A001318 n)

end

end A219389.P4790443657510992034

namespace A219389

/-- `A057570(n+1)+A154260(n+1)+A001318(n)` -/
def P4790443657510992034.Spec : Prop :=
  ∀ n, P4790443657510992034.a n = A219389 (n + 1)

end A219389

/-!
# A219390: Numbers k such that 14*k+1 is a square.

The programs for A219390, the canonical program `A219390.P17150077939141016358` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219390 has offset 1).

The definition of A219390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219390.P13829551904517320661

`ogf((12x+4x^2+12x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A219390.P13829551904517320661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 4, 12] [1, -1, -2, 2, 1, -1] n

end

end A219390.P13829551904517320661

namespace A219390

/-- `ogf((12x+4x^2+12x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P13829551904517320661.Spec : Prop :=
  ∀ n, P13829551904517320661.a n = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13829551904517320661.correct : P13829551904517320661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P13829551904517320661.a, A219390.P17150077939141016358.a] [A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P3737638648114621725

`(14*(n+1)*n+5*(-1)^(n+1)*(2*(n+1)-1)+1)/4+1`
-/

namespace A219390.P3737638648114621725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((14 * (n + 1) * n : ℤ) + 5 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 4 + 1

end

end A219390.P3737638648114621725

namespace A219390

/-- `(14*(n+1)*n+5*(-1)^(n+1)*(2*(n+1)-1)+1)/4+1` -/
def P3737638648114621725.Spec : Prop :=
  ∀ n, P3737638648114621725.a n = (A219390 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3737638648114621725.correct : P3737638648114621725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P3737638648114621725.a, A219390.P17150077939141016358.a] [A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P17150077939141016358

`2*A219191(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A219390

/-- `2*A219191(n+1)` -/
def P17150077939141016358.Spec : Prop :=
  ∀ n, P17150077939141016358.a n = A219390 (n + 1)

theorem P17150077939141016358.correct : P17150077939141016358.Spec := by
  intro n
  simp only [A219390, Nat.add_sub_cancel]

end A219390

/-! ## A219390.P9147453348728243173

`∑[lcm(4, lcm(2, n)+n)]`
-/

namespace A219390.P9147453348728243173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (Nat.lcm 2 n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P9147453348728243173

namespace A219390

/-- `∑[lcm(4, lcm(2, n)+n)]` -/
def P9147453348728243173.Spec : Prop :=
  ∀ n, (P9147453348728243173.a n : ℤ) = A219390 (n + 1)

end A219390

/-! ## A219390.P8963966776011927307

`∑[2*6^(n%2)*n]`
-/

namespace A219390.P8963966776011927307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (6 ^ (n % 2) * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P8963966776011927307

namespace A219390

/-- `∑[2*6^(n%2)*n]` -/
def P8963966776011927307.Spec : Prop :=
  ∀ n, (P8963966776011927307.a n : ℤ) = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8963966776011927307.correct : P8963966776011927307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P8963966776011927307.f1, A219390.P8963966776011927307.a, A219390.P17150077939141016358.a] [A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P18391512932547535069

`4*∑[n*(5/gcd(2, n)-2)]`
-/

namespace A219390.P18391512932547535069
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (5 / (Nat.gcd 2 n : ℚ) - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219390.P18391512932547535069

namespace A219390

/-- `4*∑[n*(5/gcd(2, n)-2)]` -/
def P18391512932547535069.Spec : Prop :=
  ∀ n, P18391512932547535069.a n = (A219390 (n + 1) : ℚ)

end A219390

/-! ## A219390.P8657754348609020726

`∑[2*n*((2*n+1)%4)!]`
-/

namespace A219390.P8657754348609020726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.factorial ((2 * n + 1) % 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P8657754348609020726

namespace A219390

/-- `∑[2*n*((2*n+1)%4)!]` -/
def P8657754348609020726.Spec : Prop :=
  ∀ n, (P8657754348609020726.a n : ℤ) = A219390 (n + 1)

end A219390

/-! ## A219390.P1081302937656509219

`∑[2*n*(2*and(1, n)+1)!]`
-/

namespace A219390.P1081302937656509219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.factorial (2 * Nat.land 1 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P1081302937656509219

namespace A219390

/-- `∑[2*n*(2*and(1, n)+1)!]` -/
def P1081302937656509219.Spec : Prop :=
  ∀ n, (P1081302937656509219.a n : ℤ) = A219390 (n + 1)

end A219390

/-! ## A219390.P14780939888891044127

`4*A057570(n+1)`
-/

namespace A219390.P14780939888891044127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A057570 (n + 1)

end

end A219390.P14780939888891044127

namespace A219390

/-- `4*A057570(n+1)` -/
def P14780939888891044127.Spec : Prop :=
  ∀ n, P14780939888891044127.a n = A219390 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14780939888891044127.correct : P14780939888891044127.Spec := by
  intro n
  simp only [A219390, Nat.add_sub_cancel, A219390.P14780939888891044127.a, A219390.P17150077939141016358.a, A057570, A057570.P12081305175984280186.a, A219191, A219191.P9095047944895296053.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A219390

/-! ## A219390.P1777933197897156429

`∑[2*lcm(2, A347365(n))]`
-/

namespace A219390.P1777933197897156429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Int.lcm 2 (A347365 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P1777933197897156429

namespace A219390

/-- `∑[2*lcm(2, A347365(n))]` -/
def P1777933197897156429.Spec : Prop :=
  ∀ n, (P1777933197897156429.a n : ℤ) = A219390 (n + 1)

end A219390

/-! ## A219390.P9009530350737471632

`∑[n*A040035(n+1)]`
-/

namespace A219390.P9009530350737471632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A040035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P9009530350737471632

namespace A219390

/-- `∑[n*A040035(n+1)]` -/
def P9009530350737471632.Spec : Prop :=
  ∀ n, P9009530350737471632.a n = A219390 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9009530350737471632.correct : P9009530350737471632.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219390] [A219390.P9009530350737471632.f1, A219390.P9009530350737471632.a, A219390.P17150077939141016358.a] [A040035, A040035.P4080685040601356505.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P757973894414532146

`∑[n*(A266327(n)+1)]`
-/

namespace A219390.P757973894414532146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A266327 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P757973894414532146

namespace A219390

/-- `∑[n*(A266327(n)+1)]` -/
def P757973894414532146.Spec : Prop :=
  ∀ n, P757973894414532146.a n = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P757973894414532146.correct : P757973894414532146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P757973894414532146.f1, A219390.P757973894414532146.a, A219390.P17150077939141016358.a] [A219191, A219191.P9095047944895296053.a, A266327, A266327.P6045920354980395591.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P17145469224329096308

`∑[n*(A010681(n)+2)]`
-/

namespace A219390.P17145469224329096308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010681 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P17145469224329096308

namespace A219390

/-- `∑[n*(A010681(n)+2)]` -/
def P17145469224329096308.Spec : Prop :=
  ∀ n, P17145469224329096308.a n = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17145469224329096308.correct : P17145469224329096308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P17145469224329096308.f1, A219390.P17145469224329096308.a, A219390.P17150077939141016358.a] [A010681, A010681.P16973312766987583541.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P15619430457711076607

`∑[2*n*A010687(n)]`
-/

namespace A219390.P15619430457711076607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A010687 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P15619430457711076607

namespace A219390

/-- `∑[2*n*A010687(n)]` -/
def P15619430457711076607.Spec : Prop :=
  ∀ n, P15619430457711076607.a n = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15619430457711076607.correct : P15619430457711076607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P15619430457711076607.f1, A219390.P15619430457711076607.a, A219390.P17150077939141016358.a] [A010687, A010687.P15130299772779713943.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P15567690033386131459

`2*(A132355(n+1)-∑[n])`
-/

namespace A219390.P15567690033386131459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A132355 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A219390.P15567690033386131459

namespace A219390

/-- `2*(A132355(n+1)-∑[n])` -/
def P15567690033386131459.Spec : Prop :=
  ∀ n, P15567690033386131459.a n = A219390 (n + 1)

end A219390

/-! ## A219390.P12768477785239160798

`∑[2*n*A040011(n+1)]`
-/

namespace A219390.P12768477785239160798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A040011 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P12768477785239160798

namespace A219390

/-- `∑[2*n*A040011(n+1)]` -/
def P12768477785239160798.Spec : Prop :=
  ∀ n, P12768477785239160798.a n = A219390 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12768477785239160798.correct : P12768477785239160798.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219390] [A219390.P12768477785239160798.f1, A219390.P12768477785239160798.a, A219390.P17150077939141016358.a] [A040011, A040011.P12223689499293120436.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-! ## A219390.P1738491562288314038

`∑[2*n*abs(2-A010689(n))]`
-/

namespace A219390.P1738491562288314038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * |2 - A010689 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219390.P1738491562288314038

namespace A219390

/-- `∑[2*n*abs(2-A010689(n))]` -/
def P1738491562288314038.Spec : Prop :=
  ∀ n, P1738491562288314038.a n = A219390 (n + 1)

end A219390

/-! ## A219390.P9166210756364919001

`2*∑[n*(A038507(Δ[or(1, n)]+1)-1)]`
-/

namespace A219390.P9166210756364919001
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A038507 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1).toNat - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219390.P9166210756364919001

namespace A219390

/-- `2*∑[n*(A038507(Δ[or(1, n)]+1)-1)]` -/
def P9166210756364919001.Spec : Prop :=
  ∀ n, P9166210756364919001.a n = A219390 (n + 1)

end A219390

/-! ## A219390.P835460498656080008

`A110654(n)*A113802(n+1)`
-/

namespace A219390.P835460498656080008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n * A113802 (n + 1)

end

end A219390.P835460498656080008

namespace A219390

/-- `A110654(n)*A113802(n+1)` -/
def P835460498656080008.Spec : Prop :=
  ∀ n, P835460498656080008.a n = A219390 (n + 1)

end A219390

/-! ## A219390.P2266659351469501205

`(A047522(n+1)-A007310(n+1))*A047336(n+1)`
-/

namespace A219390.P2266659351469501205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047522 (n + 1) - A007310 (n + 1)) * A047336 (n + 1)

end

end A219390.P2266659351469501205

namespace A219390

/-- `(A047522(n+1)-A007310(n+1))*A047336(n+1)` -/
def P2266659351469501205.Spec : Prop :=
  ∀ n, P2266659351469501205.a n = A219390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2266659351469501205.correct : P2266659351469501205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219390] [A219390.P2266659351469501205.a, A219390.P17150077939141016358.a] [A007310, A007310.P9946423629536973135.a, A047336, A047336.P15188184093084542706.a, A047522, A047522.P11200324688418318861.a, A219191, A219191.P9095047944895296053.a, A057570, A057570.P12081305175984280186.a]

end A219390

/-!
# A219391: Numbers k such that 21*k + 1 is a square.

The programs for A219391, the canonical program `A219391.P17470605678273681483` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219391 has offset 1).

The definition of A219391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219391.P17470605678273681483

`ogf((3x+5x^2+11x^3+4x^4+11x^5+5x^6+3x^7)/(1-x-2x^4+2x^5+x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219391

/-- `ogf((3x+5x^2+11x^3+4x^4+11x^5+5x^6+3x^7)/(1-x-2x^4+2x^5+x^8-x^9))` -/
def P17470605678273681483.Spec : Prop :=
  ∀ n, P17470605678273681483.a n = A219391 (n + 1)

theorem P17470605678273681483.correct : P17470605678273681483.Spec := by
  intro n
  simp only [A219391, Nat.add_sub_cancel]

end A219391

/-! ## A219391.P9876836619374613419

`∑[lcm(2, n)]+A057353(n+1)²`
-/

namespace A219391.P9876836619374613419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A057353 (n + 1) ^ 2

end

end A219391.P9876836619374613419

namespace A219391

/-- `∑[lcm(2, n)]+A057353(n+1)²` -/
def P9876836619374613419.Spec : Prop :=
  ∀ n, P9876836619374613419.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P3603793677398260373

`A001318(n)+2*A093722(n+1)`
-/

namespace A219391.P3603793677398260373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n + 2 * A093722 (n + 1)

end

end A219391.P3603793677398260373

namespace A219391

/-- `A001318(n)+2*A093722(n+1)` -/
def P3603793677398260373.Spec : Prop :=
  ∀ n, P3603793677398260373.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P10516324049039422313

`A152749(n)+A057353(n+1)*A057353(n+1)`
-/

namespace A219391.P10516324049039422313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152749 n + A057353 (n + 1) * A057353 (n + 1)

end

end A219391.P10516324049039422313

namespace A219391

/-- `A152749(n)+A057353(n+1)*A057353(n+1)` -/
def P10516324049039422313.Spec : Prop :=
  ∀ n, P10516324049039422313.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P10802390699656371335

`A154293(n+1)+A152749(n)-A152749(A004526(n))`
-/

namespace A219391.P10802390699656371335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154293 (n + 1) + (A152749 n - A152749 (A004526 n).toNat)

end

end A219391.P10802390699656371335

namespace A219391

/-- `A154293(n+1)+A152749(n)-A152749(A004526(n))` -/
def P10802390699656371335.Spec : Prop :=
  ∀ n, P10802390699656371335.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P11778554304262520397

`2*A001318(A007494(n))-A001318(n)`
-/

namespace A219391.P11778554304262520397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001318 (A007494 n).toNat - A001318 n

end

end A219391.P11778554304262520397

namespace A219391

/-- `2*A001318(A007494(n))-A001318(n)` -/
def P11778554304262520397.Spec : Prop :=
  ∀ n, P11778554304262520397.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P17002455747628123878

`A152749(A007494(n))-A152749(n)/2`
-/

namespace A219391.P17002455747628123878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152749 (A007494 n).toNat : ℚ) - (A152749 n : ℚ) / 2

end

end A219391.P17002455747628123878

namespace A219391

/-- `A152749(A007494(n))-A152749(n)/2` -/
def P17002455747628123878.Spec : Prop :=
  ∀ n, P17002455747628123878.a n = (A219391 (n + 1) : ℚ)

end A219391

/-! ## A219391.P2833391835228082803

`A272104(2*n+1)+A057353(n+1)²`
-/

namespace A219391.P2833391835228082803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272104 (2 * n + 1) + A057353 (n + 1) ^ 2

end

end A219391.P2833391835228082803

namespace A219391

/-- `A272104(2*n+1)+A057353(n+1)²` -/
def P2833391835228082803.Spec : Prop :=
  ∀ n, P2833391835228082803.a n = A219391 (n + 1)

end A219391

/-! ## A219391.P3414071032471159468

`A381847(A001651(n+2))`
-/

namespace A219391.P3414071032471159468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381847 (A001651 (n + 2)).toNat

end

end A219391.P3414071032471159468

namespace A219391

/-- `A381847(A001651(n+2))` -/
def P3414071032471159468.Spec : Prop :=
  ∀ n, P3414071032471159468.a n = A219391 (n + 1)

end A219391

/-!
# A219392: Numbers k such that 22*k+1 is a square.

The programs for A219392, the canonical program `A219392.P10020349146204699886` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219392 has offset 1).

The definition of A219392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219392.P10020349146204699886

`ogf((20x+4x^2+20x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219392

/-- `ogf((20x+4x^2+20x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P10020349146204699886.Spec : Prop :=
  ∀ n, P10020349146204699886.a n = A219392 (n + 1)

theorem P10020349146204699886.correct : P10020349146204699886.Spec := by
  intro n
  simp only [A219392, Nat.add_sub_cancel]

end A219392

/-! ## A219392.P8219687475527202160

`(22*(n+1)*n+9*(-1)^(n+1)*(2*(n+1)-1)+1)/4+2`
-/

namespace A219392.P8219687475527202160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((22 * (n + 1) * n : ℤ) + 9 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 4 + 2

end

end A219392.P8219687475527202160

namespace A219392

/-- `(22*(n+1)*n+9*(-1)^(n+1)*(2*(n+1)-1)+1)/4+2` -/
def P8219687475527202160.Spec : Prop :=
  ∀ n, P8219687475527202160.a n = (A219392 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8219687475527202160.correct : P8219687475527202160.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219392, Nat.add_sub_cancel, A219392.P8219687475527202160.a, A219392.P10020349146204699886.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219392

/-! ## A219392.P10605945770669245549

`∑[(19^(n%2)+1)*n]`
-/

namespace A219392.P10605945770669245549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (19 ^ (n % 2) + 1) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219392.P10605945770669245549

namespace A219392

/-- `∑[(19^(n%2)+1)*n]` -/
def P10605945770669245549.Spec : Prop :=
  ∀ n, (P10605945770669245549.a n : ℤ) = A219392 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10605945770669245549.correct : P10605945770669245549.Spec := by
  sequence_tactic Tactics.keepers_merged [A219392] [A219392.P10605945770669245549.f1, A219392.P10605945770669245549.a, A219392.P10020349146204699886.a] []

end A219392

/-! ## A219392.P4626862912547496283

`2*∑[n*∏[1/a(n-1)]]` with `a(0)=1, a(1)=10`
-/

namespace A219392.P4626862912547496283
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 10] fun n f2 =>
  1 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219392.P4626862912547496283

namespace A219392

/-- `2*∑[n*∏[1/a(n-1)]]` -/
def P4626862912547496283.Spec : Prop :=
  ∀ n, P4626862912547496283.a n = (A219392 (n + 1) : ℚ)

end A219392

/-! ## A219392.P13249473829026464825

`∑[2*n*A010691(n)]`
-/

namespace A219392.P13249473829026464825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A010691 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219392.P13249473829026464825

namespace A219392

/-- `∑[2*n*A010691(n)]` -/
def P13249473829026464825.Spec : Prop :=
  ∀ n, P13249473829026464825.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13249473829026464825.correct : P13249473829026464825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P13249473829026464825.f1, A219392.P13249473829026464825.a, A219392.P10020349146204699886.a] [A010691, A010691.P12156923789014395709.a]

end A219392

/-! ## A219392.P10202468399670280661

`2*(A219389(n+1)-∑[n])`
-/

namespace A219392.P10202468399670280661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A219389 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A219392.P10202468399670280661

namespace A219392

/-- `2*(A219389(n+1)-∑[n])` -/
def P10202468399670280661.Spec : Prop :=
  ∀ n, P10202468399670280661.a n = A219392 (n + 1)

end A219392

/-! ## A219392.P1347133697640019344

`∑[2*n*A040029(n+1)]`
-/

namespace A219392.P1347133697640019344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A040029 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219392.P1347133697640019344

namespace A219392

/-- `∑[2*n*A040029(n+1)]` -/
def P1347133697640019344.Spec : Prop :=
  ∀ n, P1347133697640019344.a n = A219392 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1347133697640019344.correct : P1347133697640019344.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219392] [A219392.P1347133697640019344.f1, A219392.P1347133697640019344.a, A219392.P10020349146204699886.a] [A040029, A040029.P13014443910113384287.a]

end A219392

/-! ## A219392.P1210041027076758056

`A273372(n+1)%A106390(n+1)`
-/

namespace A219392.P1210041027076758056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273372 (n + 1)) (A106390 (n + 1))

end

end A219392.P1210041027076758056

namespace A219392

/-- `A273372(n+1)%A106390(n+1)` -/
def P1210041027076758056.Spec : Prop :=
  ∀ n, P1210041027076758056.a n = A219392 (n + 1)

end A219392

/-! ## A219392.P5808963353725204609

`(A219394(n+1)+A219258(n+1))/2`
-/

namespace A219392.P5808963353725204609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219394 (n + 1) + A219258 (n + 1) : ℚ) / 2

end

end A219392.P5808963353725204609

namespace A219392

/-- `(A219394(n+1)+A219258(n+1))/2` -/
def P5808963353725204609.Spec : Prop :=
  ∀ n, P5808963353725204609.a n = (A219392 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5808963353725204609.correct : P5808963353725204609.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219392, Nat.add_sub_cancel, A219392.P5808963353725204609.a, A219392.P10020349146204699886.a, A219258, A219258.P14108931203772241973.a, A219394, A219394.P9144085661542335240.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 20, 4, 20] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 15, 4, 15] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 25, 4, 25] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219392

/-! ## A219392.P5279229951280375442

`(A219396(n+1)+A219259(n+1))/2`
-/

namespace A219392.P5279229951280375442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219396 (n + 1) + A219259 (n + 1) : ℚ) / 2

end

end A219392.P5279229951280375442

namespace A219392

/-- `(A219396(n+1)+A219259(n+1))/2` -/
def P5279229951280375442.Spec : Prop :=
  ∀ n, P5279229951280375442.a n = (A219392 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5279229951280375442.correct : P5279229951280375442.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219392, Nat.add_sub_cancel, A219392.P5279229951280375442.a, A219392.P10020349146204699886.a, A219259, A219259.P8247281550705964533.a, A219396, A219396.P692689812736971188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 20, 4, 20] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 17, 4, 17] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 23, 4, 23] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219392

/-! ## A219392.P15724815722118347266

`(A047522(n+1)-A007310(n+1))*A175885(n+1)`
-/

namespace A219392.P15724815722118347266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047522 (n + 1) - A007310 (n + 1)) * A175885 (n + 1)

end

end A219392.P15724815722118347266

namespace A219392

/-- `(A047522(n+1)-A007310(n+1))*A175885(n+1)` -/
def P15724815722118347266.Spec : Prop :=
  ∀ n, P15724815722118347266.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15724815722118347266.correct : P15724815722118347266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P15724815722118347266.a, A219392.P10020349146204699886.a] [A007310, A007310.P9946423629536973135.a, A047522, A047522.P11200324688418318861.a, A175885, A175885.P3656749870854080995.a]

end A219392

/-! ## A219392.P10767185505433284440

`(A047336(n+1)-A047209(n+1))*A175885(n+1)`
-/

namespace A219392.P10767185505433284440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047336 (n + 1) - A047209 (n + 1)) * A175885 (n + 1)

end

end A219392.P10767185505433284440

namespace A219392

/-- `(A047336(n+1)-A047209(n+1))*A175885(n+1)` -/
def P10767185505433284440.Spec : Prop :=
  ∀ n, P10767185505433284440.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10767185505433284440.correct : P10767185505433284440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P10767185505433284440.a, A219392.P10020349146204699886.a] [A047209, A047209.P980479515713272986.a, A047336, A047336.P15188184093084542706.a, A175885, A175885.P3656749870854080995.a]

end A219392

/-! ## A219392.P13237013807238242349

`(A056020(n+1)-A047336(n+1))*A175885(n+1)`
-/

namespace A219392.P13237013807238242349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056020 (n + 1) - A047336 (n + 1)) * A175885 (n + 1)

end

end A219392.P13237013807238242349

namespace A219392

/-- `(A056020(n+1)-A047336(n+1))*A175885(n+1)` -/
def P13237013807238242349.Spec : Prop :=
  ∀ n, P13237013807238242349.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13237013807238242349.correct : P13237013807238242349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P13237013807238242349.a, A219392.P10020349146204699886.a] [A047336, A047336.P15188184093084542706.a, A056020, A056020.P3627970378113192236.a, A175885, A175885.P3656749870854080995.a]

end A219392

/-! ## A219392.P4723910441756752605

`(A090771(n+1)-A047522(n+1))*A175885(n+1)`
-/

namespace A219392.P4723910441756752605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A090771 (n + 1) - A047522 (n + 1)) * A175885 (n + 1)

end

end A219392.P4723910441756752605

namespace A219392

/-- `(A090771(n+1)-A047522(n+1))*A175885(n+1)` -/
def P4723910441756752605.Spec : Prop :=
  ∀ n, P4723910441756752605.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4723910441756752605.correct : P4723910441756752605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P4723910441756752605.a, A219392.P10020349146204699886.a] [A047522, A047522.P11200324688418318861.a, A090771, A090771.P16871393916389809469.a, A175885, A175885.P3656749870854080995.a]

end A219392

/-! ## A219392.P1986220975977190669

`(A113801(n+1)-A091998(n+1))*A175885(n+1)`
-/

namespace A219392.P1986220975977190669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A113801 (n + 1) - A091998 (n + 1)) * A175885 (n + 1)

end

end A219392.P1986220975977190669

namespace A219392

/-- `(A113801(n+1)-A091998(n+1))*A175885(n+1)` -/
def P1986220975977190669.Spec : Prop :=
  ∀ n, P1986220975977190669.a n = A219392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1986220975977190669.correct : P1986220975977190669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219392] [A219392.P1986220975977190669.a, A219392.P10020349146204699886.a] [A091998, A091998.P7604830975372506493.a, A113801, A113801.P11387318838671763722.a, A175885, A175885.P3656749870854080995.a]

end A219392

/-! ## A219392.P3798337297126611226

`A175885(n+1)/A047336(n+1)*A219390(n+1)`
-/

namespace A219392.P3798337297126611226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175885 (n + 1) : ℚ) / (A047336 (n + 1) : ℚ) * (A219390 (n + 1) : ℚ)

end

end A219392.P3798337297126611226

namespace A219392

/-- `A175885(n+1)/A047336(n+1)*A219390(n+1)` -/
def P3798337297126611226.Spec : Prop :=
  ∀ n, P3798337297126611226.a n = (A219392 (n + 1) : ℚ)

end A219392

/-! ## A219392.P15547829295115835620

`∑[n*A040099(n+1)]`
-/

namespace A219392.P15547829295115835620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A040099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219392.P15547829295115835620

namespace A219392

/-- `∑[n*A040099(n+1)]` -/
def P15547829295115835620.Spec : Prop :=
  ∀ n, P15547829295115835620.a n = A219392 (n + 1)

end A219392

/-! ## A219392.P12641658333022668378

`A219257(A042948(n+1))/2`
-/

namespace A219392.P12641658333022668378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219257 (A042948 (n + 1)).toNat : ℚ) / 2

end

end A219392.P12641658333022668378

namespace A219392

/-- `A219257(A042948(n+1))/2` -/
def P12641658333022668378.Spec : Prop :=
  ∀ n, P12641658333022668378.a n = (A219392 (n + 1) : ℚ)

end A219392

/-!
# A219393: Numbers k such that 23*k+1 is a square.

The programs for A219393, the canonical program `A219393.P4145778764538041717` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219393 has offset 1).

The definition of A219393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219393.P4145778764538041717

`ogf((21x+4x^2+21x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219393

/-- `ogf((21x+4x^2+21x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P4145778764538041717.Spec : Prop :=
  ∀ n, P4145778764538041717.a n = A219393 (n + 1)

theorem P4145778764538041717.correct : P4145778764538041717.Spec := by
  intro n
  simp only [A219393, Nat.add_sub_cancel]

end A219393

/-! ## A219393.P12232059371095293682

`(46*(n+1)*n+19*(-1)^(n+1)*(2*(n+1)-1)+3)/8+2`
-/

namespace A219393.P12232059371095293682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((46 * (n + 1) * n : ℤ) + 19 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) + 3 : ℚ) / 8 + 2

end

end A219393.P12232059371095293682

namespace A219393

/-- `(46*(n+1)*n+19*(-1)^(n+1)*(2*(n+1)-1)+3)/8+2` -/
def P12232059371095293682.Spec : Prop :=
  ∀ n, P12232059371095293682.a n = (A219393 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12232059371095293682.correct : P12232059371095293682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219393, Nat.add_sub_cancel, A219393.P12232059371095293682.a, A219393.P4145778764538041717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219393

/-! ## A219393.P9545607794033446450

`lt[A295664(A215148(n)), 1]`
-/

namespace A219393.P9545607794033446450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295664 (A215148 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A219393.P9545607794033446450

namespace A219393

/-- `lt[A295664(A215148(n)), 1]` -/
def P9545607794033446450.Spec : Prop :=
  ∀ n, (P9545607794033446450.a n : ℤ) = A219393 (n + 1)

end A219393

/-! ## A219393.P922532222835082417

`eq[0, A146326(1+23*n)]`
-/

namespace A219393.P922532222835082417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146326 (1 + 23 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219393.P922532222835082417

namespace A219393

/-- `eq[0, A146326(1+23*n)]` -/
def P922532222835082417.Spec : Prop :=
  ∀ n, (P922532222835082417.a n : ℤ) = A219393 (n + 1)

end A219393

/-! ## A219393.P4620566381827550609

`eq[1, A010052(23*n+1)]`
-/

namespace A219393.P4620566381827550609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (23 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219393.P4620566381827550609

namespace A219393

/-- `eq[1, A010052(23*n+1)]` -/
def P4620566381827550609.Spec : Prop :=
  ∀ n, (P4620566381827550609.a n : ℤ) = A219393 (n + 1)

end A219393

/-!
# A219394: Numbers k such that 17*k+1 is a square.

The programs for A219394, the canonical program `A219394.P9144085661542335240` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219394 has offset 1).

The definition of A219394 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219394.P9144085661542335240

`ogf((15x+4x^2+15x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219394

/-- `ogf((15x+4x^2+15x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P9144085661542335240.Spec : Prop :=
  ∀ n, P9144085661542335240.a n = A219394 (n + 1)

theorem P9144085661542335240.correct : P9144085661542335240.Spec := by
  intro n
  simp only [A219394, Nat.add_sub_cancel]

end A219394

/-! ## A219394.P2388106838562751876

`(34*(n+1)*n+13*(-1)^(n+1)*(2*(n+1)-1)+5)/8+1`
-/

namespace A219394.P2388106838562751876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((34 * (n + 1) * n : ℤ) + 13 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) + 5 : ℚ) / 8 + 1

end

end A219394.P2388106838562751876

namespace A219394

/-- `(34*(n+1)*n+13*(-1)^(n+1)*(2*(n+1)-1)+5)/8+1` -/
def P2388106838562751876.Spec : Prop :=
  ∀ n, P2388106838562751876.a n = (A219394 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2388106838562751876.correct : P2388106838562751876.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219394, Nat.add_sub_cancel, A219394.P2388106838562751876.a, A219394.P9144085661542335240.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219394

/-! ## A219394.P861440509750513079

`∑[n*gcd(2, n+1)^3]+∑[n*7^(n%2)]`
-/

namespace A219394.P861440509750513079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 2 (n + 1) ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 7 ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A219394.P861440509750513079

namespace A219394

/-- `∑[n*gcd(2, n+1)^3]+∑[n*7^(n%2)]` -/
def P861440509750513079.Spec : Prop :=
  ∀ n, (P861440509750513079.a n : ℤ) = A219394 (n + 1)

end A219394

/-! ## A219394.P9648118426934985429

`∑[n*(A040055(n+1)+1)]`
-/

namespace A219394.P9648118426934985429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A040055 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219394.P9648118426934985429

namespace A219394

/-- `∑[n*(A040055(n+1)+1)]` -/
def P9648118426934985429.Spec : Prop :=
  ∀ n, P9648118426934985429.a n = A219394 (n + 1)

end A219394

/-! ## A219394.P16976602299896633970

`∑[A336957(3-(-1)^n)*n]`
-/

namespace A219394.P16976602299896633970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336957 (3 - (-1) ^ n).toNat * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219394.P16976602299896633970

namespace A219394

/-- `∑[A336957(3-(-1)^n)*n]` -/
def P16976602299896633970.Spec : Prop :=
  ∀ n, P16976602299896633970.a n = A219394 (n + 1)

end A219394

/-! ## A219394.P14661744192047504904

`(A219258(n+1)+A132354(n))/2`
-/

namespace A219394.P14661744192047504904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219258 (n + 1) + A132354 n : ℚ) / 2

end

end A219394.P14661744192047504904

namespace A219394

/-- `(A219258(n+1)+A132354(n))/2` -/
def P14661744192047504904.Spec : Prop :=
  ∀ n, P14661744192047504904.a n = (A219394 (n + 1) : ℚ)

end A219394

/-! ## A219394.P18092954392912900186

`(A219393(n+1)+A219257(n+1))/2`
-/

namespace A219394.P18092954392912900186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219393 (n + 1) + A219257 (n + 1) : ℚ) / 2

end

end A219394.P18092954392912900186

namespace A219394

/-- `(A219393(n+1)+A219257(n+1))/2` -/
def P18092954392912900186.Spec : Prop :=
  ∀ n, P18092954392912900186.a n = (A219394 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P18092954392912900186.correct : P18092954392912900186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219394, Nat.add_sub_cancel, A219394.P18092954392912900186.a, A219394.P9144085661542335240.a, A219257, A219257.P5863815064645111101.a, A219393, A219393.P4145778764538041717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 15, 4, 15] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 21, 4, 21] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 9, 4, 9] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219394

/-! ## A219394.P9576613521548949796

`A169603(A083363(n))`
-/

namespace A219394.P9576613521548949796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169603 (A083363 n).toNat

end

end A219394.P9576613521548949796

namespace A219394

/-- `A169603(A083363(n))` -/
def P9576613521548949796.Spec : Prop :=
  ∀ n, P9576613521548949796.a n = A219394 (n + 1)

end A219394

/-!
# A219395: Numbers k such that 18*k+1 is a square.

The programs for A219395, the canonical program `A219395.P15464216441576833688` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219395 has offset 1).

The definition of A219395 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219395.P15464216441576833688

`ogf((16x+4x^2+16x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219395

/-- `ogf((16x+4x^2+16x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P15464216441576833688.Spec : Prop :=
  ∀ n, P15464216441576833688.a n = A219395 (n + 1)

theorem P15464216441576833688.correct : P15464216441576833688.Spec := by
  intro n
  simp only [A219395, Nat.add_sub_cancel]

end A219395

/-! ## A219395.P18034227323894672740

`(18*(n+1)*n+7*(-1)^(n+1)*(2*(n+1)-1)-1)/4+2`
-/

namespace A219395.P18034227323894672740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((18 * (n + 1) * n : ℤ) + 7 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) - 1 : ℚ) / 4 + 2

end

end A219395.P18034227323894672740

namespace A219395

/-- `(18*(n+1)*n+7*(-1)^(n+1)*(2*(n+1)-1)-1)/4+2` -/
def P18034227323894672740.Spec : Prop :=
  ∀ n, P18034227323894672740.a n = (A219395 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18034227323894672740.correct : P18034227323894672740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219395, Nat.add_sub_cancel, A219395.P18034227323894672740.a, A219395.P15464216441576833688.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219395

/-! ## A219395.P14932584942322136904

`∑[2^4^(n%2)*n]`
-/

namespace A219395.P14932584942322136904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ 4 ^ (n % 2) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P14932584942322136904

namespace A219395

/-- `∑[2^4^(n%2)*n]` -/
def P14932584942322136904.Spec : Prop :=
  ∀ n, (P14932584942322136904.a n : ℤ) = A219395 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14932584942322136904.correct : P14932584942322136904.Spec := by
  sequence_tactic Tactics.keepers_merged [A219395] [A219395.P14932584942322136904.f1, A219395.P14932584942322136904.a, A219395.P15464216441576833688.a] []

end A219395

/-! ## A219395.P12129762465695876990

`∑[n*2^gcd(2, n+1)²]`
-/

namespace A219395.P12129762465695876990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 2 ^ Nat.gcd 2 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P12129762465695876990

namespace A219395

/-- `∑[n*2^gcd(2, n+1)²]` -/
def P12129762465695876990.Spec : Prop :=
  ∀ n, (P12129762465695876990.a n : ℤ) = A219395 (n + 1)

end A219395

/-! ## A219395.P1764141279713498357

`∑[2*n*gcd(8, 1-n²)]`
-/

namespace A219395.P1764141279713498357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Int.gcd 8 (1 - (n ^ 2 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P1764141279713498357

namespace A219395

/-- `∑[2*n*gcd(8, 1-n²)]` -/
def P1764141279713498357.Spec : Prop :=
  ∀ n, (P1764141279713498357.a n : ℤ) = A219395 (n + 1)

end A219395

/-! ## A219395.P14360865488261058535

`∑[lcm(2*n, (2*and(1, n)+2)²)]`
-/

namespace A219395.P14360865488261058535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n) ((2 * Nat.land 1 n + 2) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P14360865488261058535

namespace A219395

/-- `∑[lcm(2*n, (2*and(1, n)+2)²)]` -/
def P14360865488261058535.Spec : Prop :=
  ∀ n, (P14360865488261058535.a n : ℤ) = A219395 (n + 1)

end A219395

/-! ## A219395.P3610210832527124250

`2*A394829(n)`
-/

namespace A219395.P3610210832527124250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A394829 n

end

end A219395.P3610210832527124250

namespace A219395

/-- `2*A394829(n)` -/
def P3610210832527124250.Spec : Prop :=
  ∀ n, P3610210832527124250.a n = A219395 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3610210832527124250.correct : P3610210832527124250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219395, Nat.add_sub_cancel, A219395.P3610210832527124250.a, A219395.P15464216441576833688.a, A394829, A394829.P11026715478194024039.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 16, 4, 16] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 8, 2, 8] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219395

/-! ## A219395.P7430137359956004328

`∑[n*A040063(n+1)]`
-/

namespace A219395.P7430137359956004328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A040063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P7430137359956004328

namespace A219395

/-- `∑[n*A040063(n+1)]` -/
def P7430137359956004328.Spec : Prop :=
  ∀ n, P7430137359956004328.a n = A219395 (n + 1)

end A219395

/-! ## A219395.P7906768437260163371

`2*(A219257(n+1)-A000217(n))`
-/

namespace A219395.P7906768437260163371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A219257 (n + 1) - A000217 n)

end

end A219395.P7906768437260163371

namespace A219395

/-- `2*(A219257(n+1)-A000217(n))` -/
def P7906768437260163371.Spec : Prop :=
  ∀ n, P7906768437260163371.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7906768437260163371.correct : P7906768437260163371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P7906768437260163371.a, A219395.P15464216441576833688.a] [A000217, A000217.P10269402890581615239.a, A219257, A219257.P5863815064645111101.a]

end A219395

/-! ## A219395.P4491754470564056746

`(A217441(n+1)+A132356(n))/2`
-/

namespace A219395.P4491754470564056746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217441 (n + 1) + A132356 n : ℚ) / 2

end

end A219395.P4491754470564056746

namespace A219395

/-- `(A217441(n+1)+A132356(n))/2` -/
def P4491754470564056746.Spec : Prop :=
  ∀ n, P4491754470564056746.a n = (A219395 (n + 1) : ℚ)

end A219395

/-! ## A219395.P11183681241529124023

`(A014601(n)-n)*A056020(n+1)`
-/

namespace A219395.P11183681241529124023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014601 n - (n : ℤ)) * A056020 (n + 1)

end

end A219395.P11183681241529124023

namespace A219395

/-- `(A014601(n)-n)*A056020(n+1)` -/
def P11183681241529124023.Spec : Prop :=
  ∀ n, P11183681241529124023.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11183681241529124023.correct : P11183681241529124023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P11183681241529124023.a, A219395.P15464216441576833688.a] [A014601, A014601.P15167012504094999713.a, A056020, A056020.P3627970378113192236.a]

end A219395

/-! ## A219395.P4279796513949072601

`(A219259(n+1)+A219257(n+1))/2`
-/

namespace A219395.P4279796513949072601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219259 (n + 1) + A219257 (n + 1) : ℚ) / 2

end

end A219395.P4279796513949072601

namespace A219395

/-- `(A219259(n+1)+A219257(n+1))/2` -/
def P4279796513949072601.Spec : Prop :=
  ∀ n, P4279796513949072601.a n = (A219395 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4279796513949072601.correct : P4279796513949072601.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219395, Nat.add_sub_cancel, A219395.P4279796513949072601.a, A219395.P15464216441576833688.a, A219257, A219257.P5863815064645111101.a, A219259, A219259.P8247281550705964533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 16, 4, 16] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 23, 4, 23] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 9, 4, 9] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219395

/-! ## A219395.P9049542313322591237

`(A219393(n+1)+A219389(n+1))/2`
-/

namespace A219395.P9049542313322591237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219393 (n + 1) + A219389 (n + 1) : ℚ) / 2

end

end A219395.P9049542313322591237

namespace A219395

/-- `(A219393(n+1)+A219389(n+1))/2` -/
def P9049542313322591237.Spec : Prop :=
  ∀ n, P9049542313322591237.a n = (A219395 (n + 1) : ℚ)

end A219395

/-! ## A219395.P6618210196468543574

`(A219396(n+1)+A219394(n+1))/2`
-/

namespace A219395.P6618210196468543574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219396 (n + 1) + A219394 (n + 1) : ℚ) / 2

end

end A219395.P6618210196468543574

namespace A219395

/-- `(A219396(n+1)+A219394(n+1))/2` -/
def P6618210196468543574.Spec : Prop :=
  ∀ n, P6618210196468543574.a n = (A219395 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6618210196468543574.correct : P6618210196468543574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219395, Nat.add_sub_cancel, A219395.P6618210196468543574.a, A219395.P15464216441576833688.a, A219394, A219394.P9144085661542335240.a, A219396, A219396.P692689812736971188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 16, 4, 16] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 17, 4, 17] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 15, 4, 15] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219395

/-! ## A219395.P17766237892508027099

`(A047522(n+1)-A007310(n+1))*A056020(n+1)`
-/

namespace A219395.P17766237892508027099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047522 (n + 1) - A007310 (n + 1)) * A056020 (n + 1)

end

end A219395.P17766237892508027099

namespace A219395

/-- `(A047522(n+1)-A007310(n+1))*A056020(n+1)` -/
def P17766237892508027099.Spec : Prop :=
  ∀ n, P17766237892508027099.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17766237892508027099.correct : P17766237892508027099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P17766237892508027099.a, A219395.P15464216441576833688.a] [A007310, A007310.P9946423629536973135.a, A047522, A047522.P11200324688418318861.a, A056020, A056020.P3627970378113192236.a]

end A219395

/-! ## A219395.P8994884381078527096

`(A047336(n+1)-A047209(n+1))*A056020(n+1)`
-/

namespace A219395.P8994884381078527096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047336 (n + 1) - A047209 (n + 1)) * A056020 (n + 1)

end

end A219395.P8994884381078527096

namespace A219395

/-- `(A047336(n+1)-A047209(n+1))*A056020(n+1)` -/
def P8994884381078527096.Spec : Prop :=
  ∀ n, P8994884381078527096.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8994884381078527096.correct : P8994884381078527096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P8994884381078527096.a, A219395.P15464216441576833688.a] [A047209, A047209.P980479515713272986.a, A047336, A047336.P15188184093084542706.a, A056020, A056020.P3627970378113192236.a]

end A219395

/-! ## A219395.P14673114968612328795

`(A090771(n+1)-A047522(n+1))*A056020(n+1)`
-/

namespace A219395.P14673114968612328795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A090771 (n + 1) - A047522 (n + 1)) * A056020 (n + 1)

end

end A219395.P14673114968612328795

namespace A219395

/-- `(A090771(n+1)-A047522(n+1))*A056020(n+1)` -/
def P14673114968612328795.Spec : Prop :=
  ∀ n, P14673114968612328795.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14673114968612328795.correct : P14673114968612328795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P14673114968612328795.a, A219395.P15464216441576833688.a] [A047522, A047522.P11200324688418318861.a, A056020, A056020.P3627970378113192236.a, A090771, A090771.P16871393916389809469.a]

end A219395

/-! ## A219395.P491911334065893509

`(A113801(n+1)-A091998(n+1))*A056020(n+1)`
-/

namespace A219395.P491911334065893509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A113801 (n + 1) - A091998 (n + 1)) * A056020 (n + 1)

end

end A219395.P491911334065893509

namespace A219395

/-- `(A113801(n+1)-A091998(n+1))*A056020(n+1)` -/
def P491911334065893509.Spec : Prop :=
  ∀ n, P491911334065893509.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P491911334065893509.correct : P491911334065893509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P491911334065893509.a, A219395.P15464216441576833688.a] [A056020, A056020.P3627970378113192236.a, A091998, A091998.P7604830975372506493.a, A113801, A113801.P11387318838671763722.a]

end A219395

/-! ## A219395.P9610322257427409015

`(A175885(n+1)-A056020(n+1))*A056020(n+1)`
-/

namespace A219395.P9610322257427409015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175885 (n + 1) - A056020 (n + 1)) * A056020 (n + 1)

end

end A219395.P9610322257427409015

namespace A219395

/-- `(A175885(n+1)-A056020(n+1))*A056020(n+1)` -/
def P9610322257427409015.Spec : Prop :=
  ∀ n, P9610322257427409015.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9610322257427409015.correct : P9610322257427409015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P9610322257427409015.a, A219395.P15464216441576833688.a] [A056020, A056020.P3627970378113192236.a, A175885, A175885.P3656749870854080995.a]

end A219395

/-! ## A219395.P12910126305517650767

`∑[n*A144532(n+1)]`
-/

namespace A219395.P12910126305517650767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A144532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219395.P12910126305517650767

namespace A219395

/-- `∑[n*A144532(n+1)]` -/
def P12910126305517650767.Spec : Prop :=
  ∀ n, P12910126305517650767.a n = A219395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12910126305517650767.correct : P12910126305517650767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219395] [A219395.P12910126305517650767.f1, A219395.P12910126305517650767.a, A219395.P15464216441576833688.a] [A144532, A144532.P7452250628067383344.a]

end A219395

/-!
# A219396: Numbers k such that 19*k+1 is a square.

The programs for A219396, the canonical program `A219396.P692689812736971188` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219396 has offset 1).

The definition of A219396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219396.P692689812736971188

`ogf((17x+4x^2+17x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219396

/-- `ogf((17x+4x^2+17x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P692689812736971188.Spec : Prop :=
  ∀ n, P692689812736971188.a n = A219396 (n + 1)

theorem P692689812736971188.correct : P692689812736971188.Spec := by
  intro n
  simp only [A219396, Nat.add_sub_cancel]

end A219396

/-! ## A219396.P5072691100331407561

`(38*(n+1)*n+15*(-1)^(n+1)*(2*(n+1)-1)-1)/8+2`
-/

namespace A219396.P5072691100331407561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((38 * (n + 1) * n : ℤ) + 15 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) - 1 : ℚ) / 8 + 2

end

end A219396.P5072691100331407561

namespace A219396

/-- `(38*(n+1)*n+15*(-1)^(n+1)*(2*(n+1)-1)-1)/8+2` -/
def P5072691100331407561.Spec : Prop :=
  ∀ n, P5072691100331407561.a n = (A219396 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5072691100331407561.correct : P5072691100331407561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219396, Nat.add_sub_cancel, A219396.P5072691100331407561.a, A219396.P692689812736971188.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219396

/-! ## A219396.P16738900982630619216

`∑[((n%2+1)^4+1)*n]`
-/

namespace A219396.P16738900982630619216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 1) ^ 4 + 1) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P16738900982630619216

namespace A219396

/-- `∑[((n%2+1)^4+1)*n]` -/
def P16738900982630619216.Spec : Prop :=
  ∀ n, (P16738900982630619216.a n : ℤ) = A219396 (n + 1)

end A219396

/-! ## A219396.P4988743678884669320

`∑[n*(gcd(2, n+1)^4+1)]`
-/

namespace A219396.P4988743678884669320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.gcd 2 (n + 1) ^ 4 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P4988743678884669320

namespace A219396

/-- `∑[n*(gcd(2, n+1)^4+1)]` -/
def P4988743678884669320.Spec : Prop :=
  ∀ n, (P4988743678884669320.a n : ℤ) = A219396 (n + 1)

end A219396

/-! ## A219396.P4519801190895887989

`∑[n*(gcd(4, (n+1)²)²+1)]`
-/

namespace A219396.P4519801190895887989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.gcd 4 ((n + 1) ^ 2) ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P4519801190895887989

namespace A219396

/-- `∑[n*(gcd(4, (n+1)²)²+1)]` -/
def P4519801190895887989.Spec : Prop :=
  ∀ n, (P4519801190895887989.a n : ℤ) = A219396 (n + 1)

end A219396

/-! ## A219396.P1699762216583604308

`∑[(A040071(n+1)+1)*n]`
-/

namespace A219396.P1699762216583604308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040071 (n + 1) + 1) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P1699762216583604308

namespace A219396

/-- `∑[(A040071(n+1)+1)*n]` -/
def P1699762216583604308.Spec : Prop :=
  ∀ n, P1699762216583604308.a n = A219396 (n + 1)

end A219396

/-! ## A219396.P2677465398741764292

`∑[n*(A040240(n)-A040211(n))]`
-/

namespace A219396.P2677465398741764292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A040240 n - A040211 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P2677465398741764292

namespace A219396

/-- `∑[n*(A040240(n)-A040211(n))]` -/
def P2677465398741764292.Spec : Prop :=
  ∀ n, P2677465398741764292.a n = A219396 (n + 1)

end A219396

/-! ## A219396.P14551093916011997160

`A273372(n+1)%A061099(n+1)`
-/

namespace A219396.P14551093916011997160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273372 (n + 1)) (A061099 (n + 1))

end

end A219396.P14551093916011997160

namespace A219396

/-- `A273372(n+1)%A061099(n+1)` -/
def P14551093916011997160.Spec : Prop :=
  ∀ n, P14551093916011997160.a n = A219396 (n + 1)

end A219396

/-! ## A219396.P5074711480458960148

`(A219258(n+1)+A219257(n+1))/2`
-/

namespace A219396.P5074711480458960148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219258 (n + 1) + A219257 (n + 1) : ℚ) / 2

end

end A219396.P5074711480458960148

namespace A219396

/-- `(A219258(n+1)+A219257(n+1))/2` -/
def P5074711480458960148.Spec : Prop :=
  ∀ n, P5074711480458960148.a n = (A219396 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5074711480458960148.correct : P5074711480458960148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219396, Nat.add_sub_cancel, A219396.P5074711480458960148.a, A219396.P692689812736971188.a, A219257, A219257.P5863815064645111101.a, A219258, A219258.P14108931203772241973.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 17, 4, 17] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 25, 4, 25] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 9, 4, 9] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219396

/-! ## A219396.P17339659848187663856

`(A219389(n+1)+A219259(n+1))/2`
-/

namespace A219396.P17339659848187663856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219389 (n + 1) + A219259 (n + 1) : ℚ) / 2

end

end A219396.P17339659848187663856

namespace A219396

/-- `(A219389(n+1)+A219259(n+1))/2` -/
def P17339659848187663856.Spec : Prop :=
  ∀ n, P17339659848187663856.a n = (A219396 (n + 1) : ℚ)

end A219396

/-! ## A219396.P9398713146592818907

`(A322489(n+1)-A004526(n+1))*A004526(n+1)`
-/

namespace A219396.P9398713146592818907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A322489 (n + 1) - A004526 (n + 1)) * A004526 (n + 1)

end

end A219396.P9398713146592818907

namespace A219396

/-- `(A322489(n+1)-A004526(n+1))*A004526(n+1)` -/
def P9398713146592818907.Spec : Prop :=
  ∀ n, P9398713146592818907.a n = A219396 (n + 1)

end A219396

/-! ## A219396.P8464719226687178807

`∑[(A131743(2*n+1)^4+1)*n]`
-/

namespace A219396.P8464719226687178807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131743 (2 * n + 1) ^ 4 + 1) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219396.P8464719226687178807

namespace A219396

/-- `∑[(A131743(2*n+1)^4+1)*n]` -/
def P8464719226687178807.Spec : Prop :=
  ∀ n, P8464719226687178807.a n = A219396 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8464719226687178807.correct : P8464719226687178807.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219396] [A219396.P8464719226687178807.f1, A219396.P8464719226687178807.a, A219396.P692689812736971188.a] [A131743, A131743.P15251528054321007648.a]

end A219396

/-!
# A219397: Unchanging value maps: number of n X n binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 n X n array.

The programs for A219397, there is no canonical definition to state claims against.
-/

/-! ## A219397.P6578061754252247000

`A219403(∑[4*n]+1)`
-/

namespace A219397.P6578061754252247000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219397.P6578061754252247000

/-! ## A219397.P4436415519845720802

`record[(1-abs(round(sqrt(2*(n+1)))²-(2*n+1)))*A219403(n+1)]`
-/

namespace A219397.P4436415519845720802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)|) * A219403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219397.P4436415519845720802

/-! ## A219397.P6664423846640781949

`record[A219403(A330613(n+1))]`
-/

namespace A219397.P6664423846640781949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219397.P6664423846640781949

/-! ## A219397.P5787011967520199878

`record[A219403(Δ[A079824(n+1)])]`
-/

namespace A219397.P5787011967520199878
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219397.P5787011967520199878

/-!
# A219398: Unchanging value maps: number of n X 3 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 n X 3 array.

The programs for A219398, the canonical program `A219398.P10627063431695207504` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219398 has offset 1).

The definition of A219398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219398.P10627063431695207504

`ogf((4-8x+12x^2-9x^3-3x^4-7x^5+7x^6+2x^7)/(1-3x+2x^2-3x^3-4x^4-2x^5+5x^6+2x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219398

/-- `ogf((4-8x+12x^2-9x^3-3x^4-7x^5+7x^6+2x^7)/(1-3x+2x^2-3x^3-4x^4-2x^5+5x^6+2x^7))` -/
def P10627063431695207504.Spec : Prop :=
  ∀ n, P10627063431695207504.a n = A219398 (n + 1)

theorem P10627063431695207504.correct : P10627063431695207504.Spec := by
  intro n
  simp only [A219398, Nat.add_sub_cancel]

end A219398

/-! ## A219398.P17657187289785246471

`A219403(4+∑[n+2])`
-/

namespace A219398.P17657187289785246471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219398.P17657187289785246471

namespace A219398

/-- `A219403(4+∑[n+2])` -/
def P17657187289785246471.Spec : Prop :=
  ∀ n, P17657187289785246471.a n = A219398 (n + 1)

end A219398

/-! ## A219398.P1375602522858019425

`A219451(A167614(n+1))`
-/

namespace A219398.P1375602522858019425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219451 (A167614 (n + 1)).toNat

end

end A219398.P1375602522858019425

namespace A219398

/-- `A219451(A167614(n+1))` -/
def P1375602522858019425.Spec : Prop :=
  ∀ n, P1375602522858019425.a n = A219398 (n + 1)

end A219398

/-!
# A219399: Unchanging value maps: number of nX4 binary arrays indicating the locations of corresponding elements unequal to no king-move neighbor in a random 0..1 nX4 array.

The programs for A219399, there is no canonical definition to state claims against.
-/

/-! ## A219399.P1928940457823985681

`A219403(∑[n+3]+7)`
-/

namespace A219399.P1928940457823985681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219403 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219399.P1928940457823985681

