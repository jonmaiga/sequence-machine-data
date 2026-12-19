import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A392500: Numbers k > 1 whose largest proper divisor cannot be written as a sum of their other nontrivial divisors.

The programs for A392500, there is no canonical definition to state claims against.
-/

/-! ## A392500.P10192852291603057192

`filter[A392650(1+n), A066247(#)]`
-/

namespace A392500.P10192852291603057192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392650 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A392500.P10192852291603057192

/-! ## A392500.P3726555017771454534

`filter[A392650(2+n), A005171(#)]`
-/

namespace A392500.P3726555017771454534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392650 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A392500.P3726555017771454534

/-! ## A392500.P13395265629131581607

`eq[A293814(n), A339579(n+1)]`
-/

namespace A392500.P13395265629131581607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293814 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A392500.P13395265629131581607

/-! ## A392500.P16373251239696469304

`eq[A331979(n), A339579(n+1)]`
-/

namespace A392500.P16373251239696469304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331979 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A392500.P16373251239696469304

/-! ## A392500.P1634371335694351288

`∩[A002808(n+1), A392650(n+1)]`
-/

namespace A392500.P1634371335694351288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P1634371335694351288

/-! ## A392500.P16087127894805474930

`∪[A006039(n+1), A125493(n+1)]`
-/

namespace A392500.P16087127894805474930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P16087127894805474930

/-! ## A392500.P16134233199497765962

`∪[A006039(n+1), A180366(n+1)]`
-/

namespace A392500.P16134233199497765962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P16134233199497765962

/-! ## A392500.P8720036551142011210

`∪[A088011(n+1), A125493(n+1)]`
-/

namespace A392500.P8720036551142011210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P8720036551142011210

/-! ## A392500.P11515832818643966850

`∪[A117347(n+1), A125493(n+1)]`
-/

namespace A392500.P11515832818643966850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117347 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P11515832818643966850

/-! ## A392500.P14420304899228891268

`∪[A117348(n+1), A125493(n+1)]`
-/

namespace A392500.P14420304899228891268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392500.P14420304899228891268

/-!
# A392503: Number of partitions of [n] having exactly one block size whose multiplicity equals its size.

The programs for A392503, there is no canonical definition to state claims against.
-/

/-! ## A392503.P4130861575317038701

`A161390(C(A213418(n+1), A001678(n+1)))`
-/

namespace A392503.P4130861575317038701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161390 (Nat.choose (A213418 (n + 1)).toNat (A001678 (n + 1)).toNat)

end

end A392503.P4130861575317038701

/-!
# A392511: Number of planar partitions of n where parts decrease by at most 1 along each row and column.

The programs for A392511, there is no canonical definition to state claims against.
-/

/-! ## A392511.P12560513503838648748

`A000196(A304349(n+1)-A137027(n+1))`
-/

namespace A392511.P12560513503838648748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A304349 (n + 1) - A137027 (n + 1)).toNat

end

end A392511.P12560513503838648748

/-! ## A392511.P16703855293178821831

`∑[A046693(A098125(n))-1]`
-/

namespace A392511.P16703855293178821831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046693 (A098125 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392511.P16703855293178821831

/-! ## A392511.P15862647787053663660

`∑[A383710(A118767(n+1))]+1`
-/

namespace A392511.P15862647787053663660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383710 (A118767 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A392511.P15862647787053663660

/-! ## A392511.P8466685702596329922

`A121900(A048482(n))`
-/

namespace A392511.P8466685702596329922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A048482 n).toNat

end

end A392511.P8466685702596329922

/-! ## A392511.P2109898793308299639

`A259899(A181306(n))`
-/

namespace A392511.P2109898793308299639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A181306 n).toNat

end

end A392511.P2109898793308299639

/-!
# A392516: Number of graceful Prüfer codes on n vertices with n-2 in the last position of the code.

The programs for A392516, there is no canonical definition to state claims against.
-/

/-! ## A392516.P12260176500705643586

`A392515(∑[n+3]+1)`
-/

namespace A392516.P12260176500705643586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392515 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A392516.P12260176500705643586

/-! ## A392516.P2932467891475882620

`A025437(A349299(n))`
-/

namespace A392516.P2932467891475882620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025437 (A349299 n).toNat

end

end A392516.P2932467891475882620

/-! ## A392516.P4448215350809984186

`A065719(A369416(n))`
-/

namespace A392516.P4448215350809984186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065719 (A369416 n).toNat

end

end A392516.P4448215350809984186

/-! ## A392516.P18236620601161449601

`row(A370588(∑[A188345(n)]))`
-/

namespace A392516.P18236620601161449601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188345 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A370588 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A392516.P18236620601161449601

/-! ## A392516.P10477137624045927607

`floor(A383828(n)/A024606(n+1))`
-/

namespace A392516.P10477137624045927607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A383828 n : ℚ) / (A024606 (n + 1) : ℚ)⌋

end

end A392516.P10477137624045927607

/-!
# A392517: a(n) is the minimum diameter of a n-element set of integers for which no nonzero d has more than d-1 representations as a difference of elements of the set.

The programs for A392517, there is no canonical definition to state claims against.
-/

/-! ## A392517.P10327542545550225873

`∑[fp[C(n, 2)+1]]`
-/

namespace A392517.P10327542545550225873
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392517.P10327542545550225873

/-! ## A392517.P10147388075683021539

`∑[ceil(sqrt(log2(5)*n))]`
-/

namespace A392517.P10147388075683021539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.logb 2 (5 : ℝ) * (n : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392517.P10147388075683021539

/-! ## A392517.P7161155391062278518

`∑[row(n+row(n))]+n`
-/

namespace A392517.P7161155391062278518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n + SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A392517.P7161155391062278518

/-! ## A392517.P3219835662788438128

`fp[fp[∑[fp[∑[n-1]+2]]]]`
-/

namespace A392517.P3219835662788438128
noncomputable section

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f4 j) 0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A392517.P3219835662788438128

/-! ## A392517.P5886209469573070589

`comp[fp[∑[fp[∑[n]]]]+n+1]`
-/

namespace A392517.P5886209469573070589
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f4 j) 0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 + (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A392517.P5886209469573070589

/-!
# A392518: Numbers k such that sigma(k) = psi(k) + tau(k)^2 + omega(k).

The programs for A392518, there is no canonical definition to state claims against.
-/

/-! ## A392518.P14707923730545267919

`record[lcm(37, A000040(n+1)²)]`
-/

namespace A392518.P14707923730545267919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 37 (A000040 (n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392518.P14707923730545267919

/-! ## A392518.P14903574654027869234

`∩[n*A085959(n), A391447(n+1)]`
-/

namespace A392518.P14903574654027869234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A085959 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392518.P14903574654027869234

/-! ## A392518.P15921888525111266555

`∩[A085959(n), A391447(n+1)]`
-/

namespace A392518.P15921888525111266555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085959 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392518.P15921888525111266555

/-! ## A392518.P3001212032311653795

`∩[A227854(n+1), A391447(n+1)]`
-/

namespace A392518.P3001212032311653795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392518.P3001212032311653795

/-! ## A392518.P13439265292741550877

`A391447(comp[A291917(n+2)%A030515(n+1)])`
-/

namespace A392518.P13439265292741550877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291917 (n + 2)) (A030515 (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391447 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A392518.P13439265292741550877

/-!
# A392521: Irregular table: apply Ducci map to each binary string of length n-1 in order and read as binary digits to get the terms of row n.

The programs for A392521, the canonical program `A392521.P1705857083292960983` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392521 has offset 1).

The definition of A392521 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392521.P1705857083292960983

`xor(1+n, A080542(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392521

/-- `xor(1+n, A080542(n+1))` -/
def P1705857083292960983.Spec : Prop :=
  ∀ n, P1705857083292960983.a n = A392521 (n + 1)

theorem P1705857083292960983.correct : P1705857083292960983.Spec := by
  intro n
  simp only [A392521, Nat.add_sub_cancel]

end A392521

/-! ## A392521.P4080097655363613280

`xor((n+1-A080079(n+1))/2, A030109(A163807(n+1)))`
-/

namespace A392521.P4080097655363613280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (((n + 1 : ℤ) - A080079 (n + 1) : ℚ) / 2)) (A030109 (A163807 (n + 1)).toNat)

end

end A392521.P4080097655363613280

namespace A392521

/-- `xor((n+1-A080079(n+1))/2, A030109(A163807(n+1)))` -/
def P4080097655363613280.Spec : Prop :=
  ∀ n, P4080097655363613280.a n = A392521 (n + 1)

end A392521

/-! ## A392521.P1177862553708481246

`A030109(xor(A030109(n+1), A163807(n+1)))`
-/

namespace A392521.P1177862553708481246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (Int.xor (A030109 (n + 1)) (A163807 (n + 1))).toNat

end

end A392521.P1177862553708481246

namespace A392521

/-- `A030109(xor(A030109(n+1), A163807(n+1)))` -/
def P1177862553708481246.Spec : Prop :=
  ∀ n, P1177862553708481246.a n = A392521 (n + 1)

end A392521

/-!
# A392522: Determinant of the 3 X 3 Hankel matrix of consecutive primes starting at prime(n).

The programs for A392522, there is no canonical definition to state claims against.
-/

/-! ## A392522.P18117093881171208142

`A350200(eq[3, col(n)])`
-/

namespace A392522.P18117093881171208142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350200 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A392522.P18117093881171208142

/-!
# A392524: G.f. satisfies: A(x) = A( x^3 + 12*x*A(x)^3 )^(1/3), with A(0)=0, A'(0)=1.

The programs for A392524, there is no canonical definition to state claims against.
-/

/-! ## A392524.P4781209560353352699

`A347758(A371362(n)+A186738(n))`
-/

namespace A392524.P4781209560353352699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347758 (A371362 n + A186738 n).toNat

end

end A392524.P4781209560353352699

/-!
# A392526: E.g.f. satisfies A(x) = x + LambertW( -A(x) )^2.

The programs for A392526, there is no canonical definition to state claims against.
-/

/-! ## A392526.P7210132197118688005

`A093714(A242375(n))*A304098(3*n+1)`
-/

namespace A392526.P7210132197118688005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093714 (A242375 n).toNat * A304098 (3 * n + 1)

end

end A392526.P7210132197118688005

/-!
# A392527: G.f.: A(x) = 1 + x*F(x)*G(x)^2 where F(x) = A(x/F(x)) and G(x) = A(x*G(x)).

The programs for A392527, there is no canonical definition to state claims against.
-/

/-! ## A392527.P6098754506608486839

`A000262(n)-A185037(n²)`
-/

namespace A392527.P6098754506608486839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000262 n - A185037 (n ^ 2)

end

end A392527.P6098754506608486839

/-! ## A392527.P7141764381123158399

`A304819(8^n+32)+A000262(n)`
-/

namespace A392527.P7141764381123158399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304819 (8 ^ n + 32) + A000262 n

end

end A392527.P7141764381123158399

/-!
# A392528: G.f. Sum_{n>=0} x^n / (1 - x)^A002262(n), where A002262 is a triangle read by rows in which row n lists the first n+1 nonnegative integers.

The programs for A392528, there is no canonical definition to state claims against.
-/

/-! ## A392528.P17444926942110612890

`A276611(A036617(n))`
-/

namespace A392528.P17444926942110612890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276611 (A036617 n).toNat

end

end A392528.P17444926942110612890

/-! ## A392528.P7180573539892677205

`row(A124346(n+1)+A007293(n))`
-/

namespace A392528.P7180573539892677205
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A124346 (n + 1) + A007293 n).toNat

end

end A392528.P7180573539892677205

/-!
# A392529: G.f. Sum_{n>=0} x^n / (1 - x)^A053186(n), where A053186(n) is the difference between n and the largest square <= n.

The programs for A392529, there is no canonical definition to state claims against.
-/

/-! ## A392529.P636915807397525786

`A206245(A058331(n)^A206245(n))`
-/

namespace A392529.P636915807397525786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206245 (SequenceMachineLib.roundAway ((A058331 n : ℚ) ^ (A206245 n : ℤ))).toNat

end

end A392529.P636915807397525786

/-!
# A392531: Detour index of the n-necklace graph.

The programs for A392531, the canonical program `A392531.P17363857172919246622` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392531 has offset 0).

The definition of A392531 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392531.P17363857172919246622

`ogf((18x+150x^2+264x^3+134x^4+10x^5)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392531

/-- `ogf((18x+150x^2+264x^3+134x^4+10x^5)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P17363857172919246622.Spec : Prop :=
  ∀ n, P17363857172919246622.a n = A392531 n

theorem P17363857172919246622.correct : P17363857172919246622.Spec := by
  intro n
  simp only [A392531]

end A392531

/-! ## A392531.P11788307861027386374

`n*(8*n*(6*n+1)-21-(-1)^n)/2`
-/

namespace A392531.P11788307861027386374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((8 * n * (6 * n + 1) : ℤ) - 21 - (-1) ^ n) : ℚ) / 2

end

end A392531.P11788307861027386374

namespace A392531

/-- `n*(8*n*(6*n+1)-21-(-1)^n)/2` -/
def P11788307861027386374.Spec : Prop :=
  ∀ n, P11788307861027386374.a n = (A392531 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11788307861027386374.correct : P11788307861027386374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392531, Nat.add_sub_cancel, A392531.P11788307861027386374.a, A392531.P17363857172919246622.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392531

/-!
# A392532: G.f. A(x) satisfies: A(x) = 1 + x * A(2*x/(1 - x)^2) / (1 - x)^2.

The programs for A392532, there is no canonical definition to state claims against.
-/

/-! ## A392532.P18182375383688650999

`A161467(a(n-1))` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A392532.P18182375383688650999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A161467 (a (n - 1)).toNat

end

end A392532.P18182375383688650999

/-!
# A392533: Total number of 321 patterns in all heapable permutations of length n.

The programs for A392533, there is no canonical definition to state claims against.
-/

/-! ## A392533.P8058928373586035395

`A371132(A217649(n))`
-/

namespace A392533.P8058928373586035395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371132 (A217649 n).toNat

end

end A392533.P8058928373586035395

/-! ## A392533.P10822943175873487725

`A261308(A006319(n))%A202705(n)`
-/

namespace A392533.P10822943175873487725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A261308 (A006319 n).toNat) (A202705 n)

end

end A392533.P10822943175873487725

/-! ## A392533.P6213112234657870116

`A025443(A006530(n+1)+A000254(n))`
-/

namespace A392533.P6213112234657870116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 (A006530 (n + 1) + A000254 n).toNat

end

end A392533.P6213112234657870116

/-! ## A392533.P5054243339752323931

`A056239(n+1)*A364272(A120034(n))`
-/

namespace A392533.P5054243339752323931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) * A364272 (A120034 n).toNat

end

end A392533.P5054243339752323931

/-!
# A392534: a(n) is the least number k such that j * n! + 1 is prime for all j from k to k + n - 1.

The programs for A392534, there is no canonical definition to state claims against.
-/

/-! ## A392534.P4213425659556046056

`A311164(A318269(n+1))`
-/

namespace A392534.P4213425659556046056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311164 (A318269 (n + 1)).toNat

end

end A392534.P4213425659556046056

/-!
# A392535: Numbers k such that 2^k + 2*k - 3 is prime.

The programs for A392535, there is no canonical definition to state claims against.
-/

/-! ## A392535.P515056553871825261

`floor(log2(A192436(n+1)))`
-/

namespace A392535.P515056553871825261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A192436 (n + 1)).toNat

end

end A392535.P515056553871825261

/-!
# A392537: Biquadratefree numbers that are neither squareful nor squarefree.

The programs for A392537, the canonical program `A392537.P5789005694378708755` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392537 has offset 1).

The definition of A392537 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392537.P11291455044412648904

`filter[A382967(1+n), A389905(#)]`
-/

namespace A392537.P11291455044412648904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382967 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A392537.P11291455044412648904

namespace A392537

/-- `filter[A382967(1+n), A389905(#)]` -/
def P11291455044412648904.Spec : Prop :=
  ∀ n, P11291455044412648904.a n = A392537 (n + 1)

end A392537

/-! ## A392537.P5789005694378708755

`∩[A332785(n+1), A382967(n+1)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392537

/-- `∩[A332785(n+1), A382967(n+1)]` -/
def P5789005694378708755.Spec : Prop :=
  ∀ n, (P5789005694378708755.a n : ℤ) = A392537 (n + 1)

theorem P5789005694378708755.correct : P5789005694378708755.Spec := by
  intro n
  simp only [A392537, Nat.add_sub_cancel]

end A392537

/-! ## A392537.P17918386046875176180

`∩[A317616(n+1), A382967(n+1)]`
-/

namespace A392537.P17918386046875176180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382967 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392537.P17918386046875176180

namespace A392537

/-- `∩[A317616(n+1), A382967(n+1)]` -/
def P17918386046875176180.Spec : Prop :=
  ∀ n, (P17918386046875176180.a n : ℤ) = A392537 (n + 1)

end A392537

/-! ## A392537.P13751336496000354262

`filter[A046100(n+1), A389905(#)]`
-/

namespace A392537.P13751336496000354262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046100 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A392537.P13751336496000354262

namespace A392537

/-- `filter[A046100(n+1), A389905(#)]` -/
def P13751336496000354262.Spec : Prop :=
  ∀ n, P13751336496000354262.a n = A392537 (n + 1)

end A392537

/-! ## A392537.P13041404127246042364

`∩[A046100(n+1), A317616(n+1)]`
-/

namespace A392537.P13041404127246042364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392537.P13041404127246042364

namespace A392537

/-- `∩[A046100(n+1), A317616(n+1)]` -/
def P13041404127246042364.Spec : Prop :=
  ∀ n, (P13041404127246042364.a n : ℤ) = A392537 (n + 1)

end A392537

/-! ## A392537.P4618964461565346190

`∩[A046100(n+1), A332785(n+1)]`
-/

namespace A392537.P4618964461565346190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392537.P4618964461565346190

namespace A392537

/-- `∩[A046100(n+1), A332785(n+1)]` -/
def P4618964461565346190.Spec : Prop :=
  ∀ n, (P4618964461565346190.a n : ℤ) = A392537 (n + 1)

end A392537

/-! ## A392537.P7873713992444428483

`∩[A046100(n+1), A390055(n+1)]`
-/

namespace A392537.P7873713992444428483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392537.P7873713992444428483

namespace A392537

/-- `∩[A046100(n+1), A390055(n+1)]` -/
def P7873713992444428483.Spec : Prop :=
  ∀ n, (P7873713992444428483.a n : ℤ) = A392537 (n + 1)

end A392537

/-! ## A392537.P9622884507240684378

`∩[A052485(n+1), A382967(n+1)]`
-/

namespace A392537.P9622884507240684378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382967 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392537.P9622884507240684378

namespace A392537

/-- `∩[A052485(n+1), A382967(n+1)]` -/
def P9622884507240684378.Spec : Prop :=
  ∀ n, (P9622884507240684378.a n : ℤ) = A392537 (n + 1)

end A392537

/-! ## A392537.P3216871922070876122

`filter[A317616(n+1), A307430(#)]`
-/

namespace A392537.P3216871922070876122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307430 (f1 j).toNat = 1) n)

end

end A392537.P3216871922070876122

namespace A392537

/-- `filter[A317616(n+1), A307430(#)]` -/
def P3216871922070876122.Spec : Prop :=
  ∀ n, P3216871922070876122.a n = A392537 (n + 1)

end A392537

/-! ## A392537.P14202216929256613187

`filter[A332785(n+1), A307430(#)]`
-/

namespace A392537.P14202216929256613187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307430 (f1 j).toNat = 1) n)

end

end A392537.P14202216929256613187

namespace A392537

/-- `filter[A332785(n+1), A307430(#)]` -/
def P14202216929256613187.Spec : Prop :=
  ∀ n, P14202216929256613187.a n = A392537 (n + 1)

end A392537

/-! ## A392537.P2209371344966561448

`filter[A390055(n+1), A307430(#)]`
-/

namespace A392537.P2209371344966561448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307430 (f1 j).toNat = 1) n)

end

end A392537.P2209371344966561448

namespace A392537

/-- `filter[A390055(n+1), A307430(#)]` -/
def P2209371344966561448.Spec : Prop :=
  ∀ n, P2209371344966561448.a n = A392537 (n + 1)

end A392537

/-!
# A392538: G.f. A(x) satisfies: A(x) = 1 + x * A(x/(1 - 2*x)^2) / (1 - 2*x)^2.

The programs for A392538, there is no canonical definition to state claims against.
-/

/-! ## A392538.P2228817295791423912

`A335627(n)+A183094(A296975(n+1))`
-/

namespace A392538.P2228817295791423912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335627 n + A183094 (A296975 (n + 1)).toNat

end

end A392538.P2228817295791423912

/-! ## A392538.P6360020996380379351

`A313386(A088792(n)-A299924(n+1))`
-/

namespace A392538.P6360020996380379351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313386 (A088792 n - A299924 (n + 1)).toNat

end

end A392538.P6360020996380379351

/-!
# A392539: a(n) = the least common multiple of all natural numbers k such that phi(k) <= n.

The programs for A392539, there is no canonical definition to state claims against.
-/

/-! ## A392539.P11843625248214990152

`a(n-1)*A381887(n)` with `a(0)=1`
-/

namespace A392539.P11843625248214990152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A381887 n

end

end A392539.P11843625248214990152

/-! ## A392539.P9555642551791111696

`lcm(a(n-1), A185633(n))` with `a(0)=1`
-/

namespace A392539.P9555642551791111696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A185633 n)

end

end A392539.P9555642551791111696

/-! ## A392539.P1824123043379624344

`A053657(n+1)/A212429(n+1)`
-/

namespace A392539.P1824123043379624344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053657 (n + 1) : ℚ) / (A212429 (n + 1) : ℚ)

end

end A392539.P1824123043379624344

/-! ## A392539.P4798741963940427680

`A253139(A001792(n))`
-/

namespace A392539.P4798741963940427680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253139 (A001792 n).toNat

end

end A392539.P4798741963940427680

/-!
# A392540: Expansion of 1 / ((1-x)^2 - x^5).

The programs for A392540, the canonical program `A392540.P278826574860282482` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392540 has offset 0).

The definition of A392540 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^5))` (program `A392540.P278826574860282482`, by `A392540.P278826574860282482.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392540.P278826574860282482

`ogf(1/(1-2x+x^2-x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392540

/-- `ogf(1/(1-2x+x^2-x^5))` -/
def P278826574860282482.Spec : Prop :=
  ∀ n, P278826574860282482.a n = A392540 n

theorem P278826574860282482.correct : P278826574860282482.Spec := by
  intro n
  simp only [A392540]

end A392540

/-! ## A392540.P7570308741182241746

`2*a(n-1)-a(n-2)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A392540.P7570308741182241746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5)

end

end A392540.P7570308741182241746

namespace A392540

/-- `2*a(n-1)-a(n-2)+a(n-5)` -/
def P7570308741182241746.Spec : Prop :=
  ∀ n, P7570308741182241746.a n = A392540 n

/-- Found by the tactic `generating_function`. -/
theorem P7570308741182241746.correct : P7570308741182241746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392540, Nat.add_sub_cancel, A392540.P7570308741182241746.a, A392540.P278826574860282482.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392540

/-! ## A392540.P7712117454030512283

`∑{#}[floor(n/5), C(n-3*#+1, n-5*#)]`
-/

namespace A392540.P7712117454030512283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (3 * k : ℤ) + 1).toNat ((n : ℤ) - (5 * k : ℤ)).toNat

end

end A392540.P7712117454030512283

namespace A392540

/-- `∑{#}[floor(n/5), C(n-3*#+1, n-5*#)]` -/
def P7712117454030512283.Spec : Prop :=
  ∀ n, (P7712117454030512283.a n : ℤ) = A392540 n

end A392540

/-! ## A392540.P7947265686529793745

`A001687(2*(n+3))`
-/

namespace A392540.P7947265686529793745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001687 (2 * (n + 3))

end

end A392540.P7947265686529793745

namespace A392540

/-- `A001687(2*(n+3))` -/
def P7947265686529793745.Spec : Prop :=
  ∀ n, P7947265686529793745.a n = A392540 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7947265686529793745.correct : P7947265686529793745.Spec := by
  sequence_tactic Tactics.window7_closers_references [A392540] [A392540.P7947265686529793745.a, A392540.P278826574860282482.a] [A001687, A001687.P6224052007800832515.a]

end A392540

/-! ## A392540.P12561191292065104676

`∑[A005253(abs(1-n))]`
-/

namespace A392540.P12561191292065104676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005253 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392540.P12561191292065104676

namespace A392540

/-- `∑[A005253(abs(1-n))]` -/
def P12561191292065104676.Spec : Prop :=
  ∀ n, P12561191292065104676.a n = A392540 n

end A392540

/-! ## A392540.P1801283581838819681

`∑[A001687(n+1+n)]`
-/

namespace A392540.P1801283581838819681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001687 (n + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392540.P1801283581838819681

namespace A392540

/-- `∑[A001687(n+1+n)]` -/
def P1801283581838819681.Spec : Prop :=
  ∀ n, P1801283581838819681.a n = A392540 n

end A392540

/-! ## A392540.P703066651784779751

`Δ[A005253(n+3)]`
-/

namespace A392540.P703066651784779751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005253 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392540.P703066651784779751

namespace A392540

/-- `Δ[A005253(n+3)]` -/
def P703066651784779751.Spec : Prop :=
  ∀ n, P703066651784779751.a n = A392540 n

/-- Found by the tactic `common_recurrence`. -/
theorem P703066651784779751.correct : P703066651784779751.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392540, Nat.add_sub_cancel, A392540.P703066651784779751.f1, A392540.P703066651784779751.a, A392540.P278826574860282482.a, A005253, A005253.P9062271578962615098.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -2, 1, 0, 0, -1] [1] [1, -2, 1, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -1, 0, 0, 1] [1, -2, 1, 0, 0, -1] [1] [1, -2, 1, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, 0, -1] [1] [1, -2, 1, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A392540

/-! ## A392540.P2765336637550305844

`Δ[A209231(n+3)]`
-/

namespace A392540.P2765336637550305844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209231 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392540.P2765336637550305844

namespace A392540

/-- `Δ[A209231(n+3)]` -/
def P2765336637550305844.Spec : Prop :=
  ∀ n, P2765336637550305844.a n = A392540 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2765336637550305844.correct : P2765336637550305844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392540, Nat.add_sub_cancel, A392540.P2765336637550305844.f1, A392540.P2765336637550305844.a, A392540.P278826574860282482.a, A209231, A209231.P7043330716795040476.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, -2, 1, 0, 0, -1] [1, -3, 3, -1, 0, -1, 1] [1, -5, 10, -10, 5, -3, 6, -6, 2, 0, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 0, 0, 1] [1, -3, 3, -1, 0, -1, 1] [1, -2, 1, 0, 0, -1] [1, -5, 10, -10, 5, -3, 6, -6, 2, 0, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 1] [1, -3, 3, -1, 0, -1, 1] [1, -2, 1, 0, 0, -1] [1, -5, 10, -10, 5, -3, 6, -6, 2, 0, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A392540

/-!
# A392541: Expansion of 1 / ((1-x)^2 - x^6).

The programs for A392541, the canonical program `A392541.P3744005679357272477` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392541 has offset 0).

The definition of A392541 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^6))` (program `A392541.P3744005679357272477`, by `A392541.P3744005679357272477.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392541.P3744005679357272477

`ogf(1/(1-2x+x^2-x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392541

/-- `ogf(1/(1-2x+x^2-x^6))` -/
def P3744005679357272477.Spec : Prop :=
  ∀ n, P3744005679357272477.a n = A392541 n

theorem P3744005679357272477.correct : P3744005679357272477.Spec := by
  intro n
  simp only [A392541]

end A392541

/-! ## A392541.P15112023792059150852

`2*a(n-1)-a(n-2)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6`
-/

namespace A392541.P15112023792059150852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 6] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6)

end

end A392541.P15112023792059150852

namespace A392541

/-- `2*a(n-1)-a(n-2)+a(n-6)` -/
def P15112023792059150852.Spec : Prop :=
  ∀ n, P15112023792059150852.a n = A392541 n

/-- Found by the tactic `generating_function`. -/
theorem P15112023792059150852.correct : P15112023792059150852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392541, Nat.add_sub_cancel, A392541.P15112023792059150852.a, A392541.P3744005679357272477.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392541

/-! ## A392541.P9867260452099922685

`∑{#}[floor(n/6), C(n-4*#+1, n-6*#)]`
-/

namespace A392541.P9867260452099922685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (4 * k : ℤ) + 1).toNat ((n : ℤ) - (6 * k : ℤ)).toNat

end

end A392541.P9867260452099922685

namespace A392541

/-- `∑{#}[floor(n/6), C(n-4*#+1, n-6*#)]` -/
def P9867260452099922685.Spec : Prop :=
  ∀ n, (P9867260452099922685.a n : ℤ) = A392541 n

end A392541

/-! ## A392541.P7464430235862585503

`Δ[A005689(n+6)]`
-/

namespace A392541.P7464430235862585503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005689 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392541.P7464430235862585503

namespace A392541

/-- `Δ[A005689(n+6)]` -/
def P7464430235862585503.Spec : Prop :=
  ∀ n, P7464430235862585503.a n = A392541 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7464430235862585503.correct : P7464430235862585503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392541, Nat.add_sub_cancel, A392541.P7464430235862585503.f1, A392541.P7464430235862585503.a, A392541.P3744005679357272477.a, A005689, A005689.P10645849384105841047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 6 - 6 = m by omega, show m + 7 - 6 = m + 1 by omega, show m + 8 - 6 = m + 2 by omega, show m + 9 - 6 = m + 3 by omega, show m + 10 - 6 = m + 4 by omega, show m + 11 - 6 = m + 5 by omega, show m + 12 - 6 = m + 6 by omega, show m + 13 - 6 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1, 1, 1, 1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, 1, 1, 1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A392541

/-! ## A392541.P2614587632773864842

`A005689(n+7)-A005689(n+6)`
-/

namespace A392541.P2614587632773864842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005689 (n + 7) - A005689 (n + 6)

end

end A392541.P2614587632773864842

namespace A392541

/-- `A005689(n+7)-A005689(n+6)` -/
def P2614587632773864842.Spec : Prop :=
  ∀ n, P2614587632773864842.a n = A392541 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2614587632773864842.correct : P2614587632773864842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392541, Nat.add_sub_cancel, A392541.P2614587632773864842.a, A392541.P3744005679357272477.a, A005689, A005689.P10645849384105841047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 6 - 6 = m by omega, show m + 7 - 6 = m + 1 by omega, show m + 8 - 6 = m + 2 by omega, show m + 9 - 6 = m + 3 by omega, show m + 10 - 6 = m + 4 by omega, show m + 11 - 6 = m + 5 by omega, show m + 12 - 6 = m + 6 by omega, show m + 13 - 6 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1, 1, 1, 1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, 1, 1, 1] [1, -2, 1, 0, 0, 0, -1] [1] [1, -2, 1, 0, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A392541

/-!
# A392542: Expansion of 1 / ((1-x)^4 - x^6).

The programs for A392542, the canonical program `A392542.P6245958975022901070` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392542 has offset 0).

The definition of A392542 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))` (program `A392542.P6245958975022901070`, by `A392542.P6245958975022901070.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392542.P6245958975022901070

`ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392542

/-- `ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))` -/
def P6245958975022901070.Spec : Prop :=
  ∀ n, P6245958975022901070.a n = A392542 n

theorem P6245958975022901070.correct : P6245958975022901070.Spec := by
  intro n
  simp only [A392542]

end A392542

/-! ## A392542.P13229108704363111603

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+a(n-6)` with `a(0)=1, a(1)=4, a(2)=10, a(3)=20, a(4)=35, a(5)=56`
-/

namespace A392542.P13229108704363111603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10, 20, 35, 56] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) + a (n - 6)

end

end A392542.P13229108704363111603

namespace A392542

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+a(n-6)` -/
def P13229108704363111603.Spec : Prop :=
  ∀ n, P13229108704363111603.a n = A392542 n

/-- Found by the tactic `generating_function`. -/
theorem P13229108704363111603.correct : P13229108704363111603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392542, Nat.add_sub_cancel, A392542.P13229108704363111603.a, A392542.P6245958975022901070.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392542

/-! ## A392542.P852369462801499477

`∑{#}[floor(n/6), C(n-2*#+3, n-6*#)]`
-/

namespace A392542.P852369462801499477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (2 * k : ℤ) + 3).toNat ((n : ℤ) - (6 * k : ℤ)).toNat

end

end A392542.P852369462801499477

namespace A392542

/-- `∑{#}[floor(n/6), C(n-2*#+3, n-6*#)]` -/
def P852369462801499477.Spec : Prop :=
  ∀ n, (P852369462801499477.a n : ℤ) = A392542 n

end A392542

/-! ## A392542.P12572778220978374635

`A238935(2*(n+1))+A119968(n+1)-1+n²+n`
-/

namespace A392542.P12572778220978374635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238935 (2 * (n + 1)) + (A119968 (n + 1) - 1) + (n ^ 2 + n : ℤ)

end

end A392542.P12572778220978374635

namespace A392542

/-- `A238935(2*(n+1))+A119968(n+1)-1+n²+n` -/
def P12572778220978374635.Spec : Prop :=
  ∀ n, P12572778220978374635.a n = A392542 n

end A392542

/-! ## A392542.P14670070553501048529

`A306607(A076972(2*(n+1)))+A005843(∑[n])`
-/

namespace A392542.P14670070553501048529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306607 (A076972 (2 * (n + 1))).toNat + A005843 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A392542.P14670070553501048529

namespace A392542

/-- `A306607(A076972(2*(n+1)))+A005843(∑[n])` -/
def P14670070553501048529.Spec : Prop :=
  ∀ n, P14670070553501048529.a n = A392542 n

end A392542

/-!
# A392543: Expansion of 1 / ((1-x)^2 - x^7).

The programs for A392543, the canonical program `A392543.P4168456153235537033` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392543 has offset 0).

The definition of A392543 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^7))` (program `A392543.P4168456153235537033`, by `A392543.P4168456153235537033.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392543.P4168456153235537033

`ogf(1/(1-2x+x^2-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392543

/-- `ogf(1/(1-2x+x^2-x^7))` -/
def P4168456153235537033.Spec : Prop :=
  ∀ n, P4168456153235537033.a n = A392543 n

theorem P4168456153235537033.correct : P4168456153235537033.Spec := by
  intro n
  simp only [A392543]

end A392543

/-! ## A392543.P6815897204202962049

`2*a(n-1)-a(n-2)+a(n-7)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7`
-/

namespace A392543.P6815897204202962049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 5, 6, 7] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 7)

end

end A392543.P6815897204202962049

namespace A392543

/-- `2*a(n-1)-a(n-2)+a(n-7)` -/
def P6815897204202962049.Spec : Prop :=
  ∀ n, P6815897204202962049.a n = A392543 n

/-- Found by the tactic `generating_function`. -/
theorem P6815897204202962049.correct : P6815897204202962049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392543, Nat.add_sub_cancel, A392543.P6815897204202962049.a, A392543.P4168456153235537033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392543

/-! ## A392543.P994171678695356294

`∑{#}[floor(n/7), C(n-5*#+1, n-7*#)]`
-/

namespace A392543.P994171678695356294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (5 * k : ℤ) + 1).toNat ((n : ℤ) - (7 * k : ℤ)).toNat

end

end A392543.P994171678695356294

namespace A392543

/-- `∑{#}[floor(n/7), C(n-5*#+1, n-7*#)]` -/
def P994171678695356294.Spec : Prop :=
  ∀ n, (P994171678695356294.a n : ℤ) = A392543 n

end A392543

/-! ## A392543.P10067673141413724616

`∑[A098574(n)]`
-/

namespace A392543.P10067673141413724616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392543.P10067673141413724616

namespace A392543

/-- `∑[A098574(n)]` -/
def P10067673141413724616.Spec : Prop :=
  ∀ n, P10067673141413724616.a n = A392543 n

end A392543

/-! ## A392543.P12101758951402810123

`∑[A369813(2*n)]`
-/

namespace A392543.P12101758951402810123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369813 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392543.P12101758951402810123

namespace A392543

/-- `∑[A369813(2*n)]` -/
def P12101758951402810123.Spec : Prop :=
  ∀ n, P12101758951402810123.a n = A392543 n

end A392543

/-! ## A392543.P11265762672107662415

`A369813(2*n+7)`
-/

namespace A392543.P11265762672107662415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369813 (2 * n + 7)

end

end A392543.P11265762672107662415

namespace A392543

/-- `A369813(2*n+7)` -/
def P11265762672107662415.Spec : Prop :=
  ∀ n, P11265762672107662415.a n = A392543 n

end A392543

/-! ## A392543.P14439405784069999816

`A007380(A004277(n))`
-/

namespace A392543.P14439405784069999816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007380 (A004277 n).toNat

end

end A392543.P14439405784069999816

namespace A392543

/-- `A007380(A004277(n))` -/
def P14439405784069999816.Spec : Prop :=
  ∀ n, P14439405784069999816.a n = A392543 n

end A392543

/-!
# A392544: Expansion of 1 / ((1-x)^3 - x^7).

The programs for A392544, the canonical program `A392544.P3085749570705167695` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392544 has offset 0).

The definition of A392544 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x+3x^2-x^3-x^7))` (program `A392544.P3085749570705167695`, by `A392544.P3085749570705167695.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392544.P3085749570705167695

`ogf(1/(1-3x+3x^2-x^3-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392544

/-- `ogf(1/(1-3x+3x^2-x^3-x^7))` -/
def P3085749570705167695.Spec : Prop :=
  ∀ n, P3085749570705167695.a n = A392544 n

theorem P3085749570705167695.correct : P3085749570705167695.Spec := by
  intro n
  simp only [A392544]

end A392544

/-! ## A392544.P5473336932776811811

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-7)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=10, a(4)=15, a(5)=21, a(6)=28`
-/

namespace A392544.P5473336932776811811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6, 10, 15, 21, 28] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 7)

end

end A392544.P5473336932776811811

namespace A392544

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-7)` -/
def P5473336932776811811.Spec : Prop :=
  ∀ n, P5473336932776811811.a n = A392544 n

/-- Found by the tactic `generating_function`. -/
theorem P5473336932776811811.correct : P5473336932776811811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392544, Nat.add_sub_cancel, A392544.P5473336932776811811.a, A392544.P3085749570705167695.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392544

/-! ## A392544.P14058253288984310451

`∑{#}[floor(n/7), C(n-4*#+2, n-7*#)]`
-/

namespace A392544.P14058253288984310451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (4 * k : ℤ) + 2).toNat ((n : ℤ) - (7 * k : ℤ)).toNat

end

end A392544.P14058253288984310451

namespace A392544

/-- `∑{#}[floor(n/7), C(n-4*#+2, n-7*#)]` -/
def P14058253288984310451.Spec : Prop :=
  ∀ n, (P14058253288984310451.a n : ℤ) = A392544 n

end A392544

/-! ## A392544.P11274156054451358932

`∑[∑[A370722(n)]]`
-/

namespace A392544.P11274156054451358932
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370722 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392544.P11274156054451358932

namespace A392544

/-- `∑[∑[A370722(n)]]` -/
def P11274156054451358932.Spec : Prop :=
  ∀ n, P11274156054451358932.a n = A392544 n

end A392544

/-! ## A392544.P6986807204610614362

`∑[∑[A369814(3*n)]]`
-/

namespace A392544.P6986807204610614362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369814 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392544.P6986807204610614362

namespace A392544

/-- `∑[∑[A369814(3*n)]]` -/
def P6986807204610614362.Spec : Prop :=
  ∀ n, P6986807204610614362.a n = A392544 n

end A392544

/-! ## A392544.P1473979464908296109

`record[A369814(3*n+2)+A000007(n)]`
-/

namespace A392544.P1473979464908296109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369814 (3 * n + 2) + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392544.P1473979464908296109

namespace A392544

/-- `record[A369814(3*n+2)+A000007(n)]` -/
def P1473979464908296109.Spec : Prop :=
  ∀ n, P1473979464908296109.a n = A392544 n

end A392544

/-!
# A392545: Expansion of 1 / ((1-x)^4 - x^7).

The programs for A392545, the canonical program `A392545.P16982425835040831362` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392545 has offset 0).

The definition of A392545 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))` (program `A392545.P16982425835040831362`, by `A392545.P16982425835040831362.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392545.P16982425835040831362

`ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392545

/-- `ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))` -/
def P16982425835040831362.Spec : Prop :=
  ∀ n, P16982425835040831362.a n = A392545 n

theorem P16982425835040831362.correct : P16982425835040831362.Spec := by
  intro n
  simp only [A392545]

end A392545

/-! ## A392545.P2137315405785307038

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+a(n-7)` with `a(0)=1, a(1)=4, a(2)=10, a(3)=20, a(4)=35, a(5)=56, a(6)=84`
-/

namespace A392545.P2137315405785307038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10, 20, 35, 56, 84] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) + a (n - 7)

end

end A392545.P2137315405785307038

namespace A392545

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+a(n-7)` -/
def P2137315405785307038.Spec : Prop :=
  ∀ n, P2137315405785307038.a n = A392545 n

/-- Found by the tactic `generating_function`. -/
theorem P2137315405785307038.correct : P2137315405785307038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392545, Nat.add_sub_cancel, A392545.P2137315405785307038.a, A392545.P16982425835040831362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392545

/-! ## A392545.P1194280199266426656

`∑{#}[floor(n/7), C(n-3*#+3, n-7*#)]`
-/

namespace A392545.P1194280199266426656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (3 * k : ℤ) + 3).toNat ((n : ℤ) - (7 * k : ℤ)).toNat

end

end A392545.P1194280199266426656

namespace A392545

/-- `∑{#}[floor(n/7), C(n-3*#+3, n-7*#)]` -/
def P1194280199266426656.Spec : Prop :=
  ∀ n, (P1194280199266426656.a n : ℤ) = A392545 n

end A392545

/-! ## A392545.P11716799844978354545

`∑[∑[A369815(A005818(2*(n+1)))]]`
-/

namespace A392545.P11716799844978354545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369815 (A005818 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392545.P11716799844978354545

namespace A392545

/-- `∑[∑[A369815(A005818(2*(n+1)))]]` -/
def P11716799844978354545.Spec : Prop :=
  ∀ n, P11716799844978354545.a n = A392545 n

end A392545

/-! ## A392545.P4643113558918856642

`A185254(A108917(n))+A000292(n+1)`
-/

namespace A392545.P4643113558918856642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185254 (A108917 n).toNat + A000292 (n + 1)

end

end A392545.P4643113558918856642

namespace A392545

/-- `A185254(A108917(n))+A000292(n+1)` -/
def P4643113558918856642.Spec : Prop :=
  ∀ n, P4643113558918856642.a n = A392545 n

end A392545

/-!
# A392546: Expansion of 1 / ((1-x)^5 - x^7).

The programs for A392546, the canonical program `A392546.P14662061870023942434` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392546 has offset 0).

The definition of A392546 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))` (program `A392546.P14662061870023942434`, by `A392546.P14662061870023942434.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392546.P14662061870023942434

`ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392546

/-- `ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))` -/
def P14662061870023942434.Spec : Prop :=
  ∀ n, P14662061870023942434.a n = A392546 n

theorem P14662061870023942434.correct : P14662061870023942434.Spec := by
  intro n
  simp only [A392546]

end A392546

/-! ## A392546.P15424845936961737778

`∑{#}[floor(n/7), C(n-2*#+4, n-7*#)]`
-/

namespace A392546.P15424845936961737778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (2 * k : ℤ) + 4).toNat ((n : ℤ) - (7 * k : ℤ)).toNat

end

end A392546.P15424845936961737778

namespace A392546

/-- `∑{#}[floor(n/7), C(n-2*#+4, n-7*#)]` -/
def P15424845936961737778.Spec : Prop :=
  ∀ n, (P15424845936961737778.a n : ℤ) = A392546 n

end A392546

/-! ## A392546.P12472916478323856015

`C(val(n+1, 2), A275484(2*n+1))+C(n+4, 4)`
-/

namespace A392546.P12472916478323856015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (n + 1) 2) (A275484 (2 * n + 1)).toNat + Nat.choose (n + 4) 4

end

end A392546.P12472916478323856015

namespace A392546

/-- `C(val(n+1, 2), A275484(2*n+1))+C(n+4, 4)` -/
def P12472916478323856015.Spec : Prop :=
  ∀ n, (P12472916478323856015.a n : ℤ) = A392546 n

end A392546

/-! ## A392546.P4691756113713501502

`∑[A392545(n)%A321640(n)]`
-/

namespace A392546.P4691756113713501502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A392545 n) (A321640 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392546.P4691756113713501502

namespace A392546

/-- `∑[A392545(n)%A321640(n)]` -/
def P4691756113713501502.Spec : Prop :=
  ∀ n, P4691756113713501502.a n = A392546 n

end A392546

/-!
# A392547: Expansion of 1 / ((1-x)^6 - x^7).

The programs for A392547, the canonical program `A392547.P5007982579981245019` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392547 has offset 0).

The definition of A392547 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))` (program `A392547.P5007982579981245019`, by `A392547.P5007982579981245019.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392547.P5007982579981245019

`ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392547

/-- `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))` -/
def P5007982579981245019.Spec : Prop :=
  ∀ n, P5007982579981245019.a n = A392547 n

theorem P5007982579981245019.correct : P5007982579981245019.Spec := by
  intro n
  simp only [A392547]

end A392547

/-! ## A392547.P11682927806505498433

`∑{#}[floor(n/7), C(n-#+5, n-7*#)]`
-/

namespace A392547.P11682927806505498433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ) + 5).toNat ((n : ℤ) - (7 * k : ℤ)).toNat

end

end A392547.P11682927806505498433

namespace A392547

/-- `∑{#}[floor(n/7), C(n-#+5, n-7*#)]` -/
def P11682927806505498433.Spec : Prop :=
  ∀ n, (P11682927806505498433.a n : ℤ) = A392547 n

end A392547

/-! ## A392547.P3635859238195614292

`A390035(2*n+7)`
-/

namespace A392547.P3635859238195614292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390035 (2 * n + 7)

end

end A392547.P3635859238195614292

namespace A392547

/-- `A390035(2*n+7)` -/
def P3635859238195614292.Spec : Prop :=
  ∀ n, P3635859238195614292.a n = A392547 n

end A392547

/-! ## A392547.P2134755433571761060

`∑[∑[∑[A390035(2*n)]]]`
-/

namespace A392547.P2134755433571761060
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390035 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392547.P2134755433571761060

namespace A392547

/-- `∑[∑[∑[A390035(2*n)]]]` -/
def P2134755433571761060.Spec : Prop :=
  ∀ n, P2134755433571761060.a n = A392547 n

end A392547

/-! ## A392547.P13606252653433022808

`Δ[A293169(n+6)]`
-/

namespace A392547.P13606252653433022808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293169 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392547.P13606252653433022808

namespace A392547

/-- `Δ[A293169(n+6)]` -/
def P13606252653433022808.Spec : Prop :=
  ∀ n, P13606252653433022808.a n = A392547 n

end A392547

/-! ## A392547.P1067799091319341364

`Δ[record[A293169(A051340(n))]]`
-/

namespace A392547.P1067799091319341364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293169 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392547.P1067799091319341364

namespace A392547

/-- `Δ[record[A293169(A051340(n))]]` -/
def P1067799091319341364.Spec : Prop :=
  ∀ n, P1067799091319341364.a n = A392547 n

end A392547

/-!
# A392551: Number of words of length n over an infinite alphabet such that all prefixes satisfy c(3*k + 1) >= c(3*k + 2), c(3*k + 1) >= c(3*k), c(3*k + 2) >= c(3*j + 1), and c(3*k) >= c(3*j + 1) for 0 <= k < j, where c(i) is the number of occurrences of the letter i.

The programs for A392551, there is no canonical definition to state claims against.
-/

/-! ## A392551.P4195678813321581093

`A082226(A148159(n))`
-/

namespace A392551.P4195678813321581093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082226 (A148159 n).toNat

end

end A392551.P4195678813321581093

/-! ## A392551.P6490046217362047788

`A294107(A150769(n))+1`
-/

namespace A392551.P6490046217362047788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294107 (A150769 n).toNat + 1

end

end A392551.P6490046217362047788

/-! ## A392551.P1280271850209508336

`A356065(A172383(n+1))`
-/

namespace A392551.P1280271850209508336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356065 (A172383 (n + 1)).toNat

end

end A392551.P1280271850209508336

/-!
# A392552: Expansion of 1 / ((1-x)^2 - x^4)^2.

The programs for A392552, the canonical program `A392552.P10664071544742040902` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392552 has offset 0).

The definition of A392552 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))` (program `A392552.P10664071544742040902`, by `A392552.P10664071544742040902.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392552.P10664071544742040902

`ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392552

/-- `ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))` -/
def P10664071544742040902.Spec : Prop :=
  ∀ n, P10664071544742040902.a n = A392552 n

theorem P10664071544742040902.correct : P10664071544742040902.Spec := by
  intro n
  simp only [A392552]

end A392552

/-! ## A392552.P3400175484686977929

`∑{#}[floor(n/4), (#+1)*C(n-2*#+3, n-4*#)]`
-/

namespace A392552.P3400175484686977929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose ((n : ℤ) - (2 * k : ℤ) + 3).toNat ((n : ℤ) - (4 * k : ℤ)).toNat

end

end A392552.P3400175484686977929

namespace A392552

/-- `∑{#}[floor(n/4), (#+1)*C(n-2*#+3, n-4*#)]` -/
def P3400175484686977929.Spec : Prop :=
  ∀ n, (P3400175484686977929.a n : ℤ) = A392552 n

end A392552

/-! ## A392552.P5737819610666852901

`∑[A387573(3+n)]`
-/

namespace A392552.P5737819610666852901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387573 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392552.P5737819610666852901

namespace A392552

/-- `∑[A387573(3+n)]` -/
def P5737819610666852901.Spec : Prop :=
  ∀ n, P5737819610666852901.a n = A392552 n

end A392552

/-! ## A392552.P7024552716917471074

`∑{#}[n, A024490(#+2)*A024490(n-#+2)]`
-/

namespace A392552.P7024552716917471074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A024490 (k + 2) * A024490 ((n : ℤ) - (k : ℤ) + 2).toNat

end

end A392552.P7024552716917471074

namespace A392552

/-- `∑{#}[n, A024490(#+2)*A024490(n-#+2)]` -/
def P7024552716917471074.Spec : Prop :=
  ∀ n, P7024552716917471074.a n = A392552 n

end A392552

/-! ## A392552.P17871303833915954665

`∑[A388717(A238531(n+3)+1)]`
-/

namespace A392552.P17871303833915954665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388717 (A238531 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392552.P17871303833915954665

namespace A392552

/-- `∑[A388717(A238531(n+3)+1)]` -/
def P17871303833915954665.Spec : Prop :=
  ∀ n, P17871303833915954665.a n = A392552 n

end A392552

/-!
# A392553: Expansion of 1 / ((1-x)^2 - x^5)^2.

The programs for A392553, the canonical program `A392553.P4453686680860327887` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392553 has offset 0).

The definition of A392553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))` (program `A392553.P4453686680860327887`, by `A392553.P4453686680860327887.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392553.P4453686680860327887

`ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392553

/-- `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))` -/
def P4453686680860327887.Spec : Prop :=
  ∀ n, P4453686680860327887.a n = A392553 n

theorem P4453686680860327887.correct : P4453686680860327887.Spec := by
  intro n
  simp only [A392553]

end A392553

/-! ## A392553.P6456729561028993219

`∑{#}[floor(n/5), (#+1)*C(n-3*#+3, n-5*#)]`
-/

namespace A392553.P6456729561028993219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose ((n : ℤ) - (3 * k : ℤ) + 3).toNat ((n : ℤ) - (5 * k : ℤ)).toNat

end

end A392553.P6456729561028993219

namespace A392553

/-- `∑{#}[floor(n/5), (#+1)*C(n-3*#+3, n-5*#)]` -/
def P6456729561028993219.Spec : Prop :=
  ∀ n, (P6456729561028993219.a n : ℤ) = A392553 n

end A392553

/-! ## A392553.P14548581263514528891

`∑{#}[n, A392540(#)*A392540(n-#)]`
-/

namespace A392553.P14548581263514528891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A392540 k * A392540 (n - k)

end

end A392553.P14548581263514528891

namespace A392553

/-- `∑{#}[n, A392540(#)*A392540(n-#)]` -/
def P14548581263514528891.Spec : Prop :=
  ∀ n, P14548581263514528891.a n = A392553 n

end A392553

/-! ## A392553.P7991774442403873470

`A202304(A007717(n))+A002378(n)`
-/

namespace A392553.P7991774442403873470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A007717 n).toNat + A002378 n

end

end A392553.P7991774442403873470

namespace A392553

/-- `A202304(A007717(n))+A002378(n)` -/
def P7991774442403873470.Spec : Prop :=
  ∀ n, P7991774442403873470.a n = A392553 n

end A392553

/-!
# A392554: Expansion of 1 / ((1-x)^2 - x^6)^2.

The programs for A392554, the canonical program `A392554.P17253667815891835020` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392554 has offset 0).

The definition of A392554 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))` (program `A392554.P17253667815891835020`, by `A392554.P17253667815891835020.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392554.P17253667815891835020

`ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392554

/-- `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))` -/
def P17253667815891835020.Spec : Prop :=
  ∀ n, P17253667815891835020.a n = A392554 n

theorem P17253667815891835020.correct : P17253667815891835020.Spec := by
  intro n
  simp only [A392554]

end A392554

/-! ## A392554.P6316137776098263358

`∑{#}[floor(n/6), (#+1)*C(n-4*#+3, n-6*#)]`
-/

namespace A392554.P6316137776098263358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose ((n : ℤ) - (4 * k : ℤ) + 3).toNat ((n : ℤ) - (6 * k : ℤ)).toNat

end

end A392554.P6316137776098263358

namespace A392554

/-- `∑{#}[floor(n/6), (#+1)*C(n-4*#+3, n-6*#)]` -/
def P6316137776098263358.Spec : Prop :=
  ∀ n, (P6316137776098263358.a n : ℤ) = A392554 n

end A392554

/-! ## A392554.P12824829721439399031

`∑{#}[n, A392541(#)*A392541(n-#)]`
-/

namespace A392554.P12824829721439399031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A392541 k * A392541 (n - k)

end

end A392554.P12824829721439399031

namespace A392554

/-- `∑{#}[n, A392541(#)*A392541(n-#)]` -/
def P12824829721439399031.Spec : Prop :=
  ∀ n, P12824829721439399031.a n = A392554 n

end A392554

/-! ## A392554.P2968109277311330823

`∑[∑[comp[5+A204913(n+1)]+1]]`
-/

namespace A392554.P2968109277311330823
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + A204913 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392554.P2968109277311330823

namespace A392554

/-- `∑[∑[comp[5+A204913(n+1)]+1]]` -/
def P2968109277311330823.Spec : Prop :=
  ∀ n, (P2968109277311330823.a n : ℤ) = A392554 n

end A392554

/-!
# A392559: Numbers x such that for some y, a divisor of x such that 1<y<x, the following four numbers are prime: x*y+1, x*y-1, x/y+1, x/y-1.

The programs for A392559, there is no canonical definition to state claims against.
-/

/-! ## A392559.P1096594442790893555

`3*A220478(A029970(n+5))`
-/

namespace A392559.P1096594442790893555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A220478 (A029970 (n + 5)).toNat

end

end A392559.P1096594442790893555

/-!
# A392561: Euler transform of A016116 = 2^floor(n/2).

The programs for A392561, there is no canonical definition to state claims against.
-/

/-! ## A392561.P3642986063778777473

`A399941(A191828(n))`
-/

namespace A392561.P3642986063778777473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399941 (A191828 n).toNat

end

end A392561.P3642986063778777473

/-! ## A392561.P629517869668737065

`A003056(A017985(n)*A318248(n)+1)`
-/

namespace A392561.P629517869668737065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A017985 n * A318248 n + 1).toNat

end

end A392561.P629517869668737065

/-! ## A392561.P438921832018271014

`A003116(n)-A147166(2*n+3)%A147166(n+1)`
-/

namespace A392561.P438921832018271014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003116 n - Int.tmod (A147166 (2 * n + 3)) (A147166 (n + 1))

end

end A392561.P438921832018271014

/-! ## A392561.P1481769254427364137

`A135660(floor(exp(n+1)))`
-/

namespace A392561.P1481769254427364137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135660 ⌊Real.exp (n + 1 : ℝ)⌋.toNat

end

end A392561.P1481769254427364137

/-! ## A392561.P12608501572124768011

`A167520(A026713(n))`
-/

namespace A392561.P12608501572124768011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167520 (A026713 n).toNat

end

end A392561.P12608501572124768011

/-!
# A392564: Cubes of numbers that are neither squarefree nor squareful.

The programs for A392564, the canonical program `A392564.P9319350472348829098` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392564 has offset 1).

The definition of A392564 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A332785, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392564.P9319350472348829098

`A332785(n+1)^3`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392564

/-- `A332785(n+1)^3` -/
def P9319350472348829098.Spec : Prop :=
  ∀ n, P9319350472348829098.a n = A392564 (n + 1)

theorem P9319350472348829098.correct : P9319350472348829098.Spec := by
  intro n
  simp only [A392564, Nat.add_sub_cancel]

end A392564

/-! ## A392564.P14801278702567389476

`sqrt(A389947(n+1)^3)`
-/

namespace A392564.P14801278702567389476
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A389947 (n + 1) ^ 3 : ℝ)

end

end A392564.P14801278702567389476

namespace A392564

/-- `sqrt(A389947(n+1)^3)` -/
def P14801278702567389476.Spec : Prop :=
  ∀ n, P14801278702567389476.a n = (A392564 (n + 1) : ℝ)

end A392564

/-! ## A392564.P7428735786754579441

`(lt[0, A389905(n+1)]+1)^3`
-/

namespace A392564.P7428735786754579441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389905 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 3

end

end A392564.P7428735786754579441

namespace A392564

/-- `(lt[0, A389905(n+1)]+1)^3` -/
def P7428735786754579441.Spec : Prop :=
  ∀ n, (P7428735786754579441.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P17368897213197086591

`A332785(n+1)*A389947(n+1)`
-/

namespace A392564.P17368897213197086591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1) * A389947 (n + 1)

end

end A392564.P17368897213197086591

namespace A392564

/-- `A332785(n+1)*A389947(n+1)` -/
def P17368897213197086591.Spec : Prop :=
  ∀ n, P17368897213197086591.a n = A392564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17368897213197086591.correct : P17368897213197086591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392564] [A392564.P17368897213197086591.a, A392564.P9319350472348829098.a] [A332785, A332785.P15938896357927830426.f1, A332785.P15938896357927830426.f2, A332785.P15938896357927830426.a, A389947, A389947.P487126535237801923.a, A326186, A326186.P460460233906349811.a, A057521, A057521.P7284310941140114823.a, A003557, A003557.P6364735403900941810.a, A064549, A064549.P18019400484953624932.a]

end A392564

/-! ## A392564.P7283523997861563145

`(lt[gcd(n, A326186(n+1)), n]+1)^3`
-/

namespace A392564.P7283523997861563145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A326186 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1) ^ 3

end

end A392564.P7283523997861563145

namespace A392564

/-- `(lt[gcd(n, A326186(n+1)), n]+1)^3` -/
def P7283523997861563145.Spec : Prop :=
  ∀ n, (P7283523997861563145.a n : ℤ) = A392564 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7283523997861563145.correct : P7283523997861563145.Spec := by
  intro n
  simp only [A392564, Nat.add_sub_cancel, A392564.P7283523997861563145.f1, A392564.P7283523997861563145.f2, A392564.P7283523997861563145.a, A392564.P9319350472348829098.a, A326186, A326186.P460460233906349811.a, A332785, A332785.P15938896357927830426.f1, A332785.P15938896357927830426.f2, A332785.P15938896357927830426.a, A057521, A057521.P7284310941140114823.a, A003557, A003557.P6364735403900941810.a, A064549, A064549.P18019400484953624932.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392564

/-! ## A392564.P17941279434130860272

`∩[A153147(n+1), A388549(n+1)]`
-/

namespace A392564.P17941279434130860272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P17941279434130860272

namespace A392564

/-- `∩[A153147(n+1), A388549(n+1)]` -/
def P17941279434130860272.Spec : Prop :=
  ∀ n, (P17941279434130860272.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P11595108964204213855

`A000578(A332785(1+n))`
-/

namespace A392564.P11595108964204213855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A332785 (1 + n)).toNat

end

end A392564.P11595108964204213855

namespace A392564

/-- `A000578(A332785(1+n))` -/
def P11595108964204213855.Spec : Prop :=
  ∀ n, P11595108964204213855.a n = A392564 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11595108964204213855.correct : P11595108964204213855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392564] [A392564.P11595108964204213855.a, A392564.P9319350472348829098.a] [A000578, A000578.P12162961755414704816.a, A332785, A332785.P15938896357927830426.f1, A332785.P15938896357927830426.f2, A332785.P15938896357927830426.a, A326186, A326186.P460460233906349811.a, A057521, A057521.P7284310941140114823.a, A003557, A003557.P6364735403900941810.a, A064549, A064549.P18019400484953624932.a]

end A392564

/-! ## A392564.P12062975661394110262

`A034828(2*A332785(n+1))`
-/

namespace A392564.P12062975661394110262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 (2 * A332785 (n + 1)).toNat

end

end A392564.P12062975661394110262

namespace A392564

/-- `A034828(2*A332785(n+1))` -/
def P12062975661394110262.Spec : Prop :=
  ∀ n, P12062975661394110262.a n = A392564 (n + 1)

end A392564

/-! ## A392564.P10443702487761270772

`∩[A391593(n+1), A000578(n)]`
-/

namespace A392564.P10443702487761270772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P10443702487761270772

namespace A392564

/-- `∩[A391593(n+1), A000578(n)]` -/
def P10443702487761270772.Spec : Prop :=
  ∀ n, (P10443702487761270772.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P2456807901408258313

`∩[A391593(n+1), A109900(n)]`
-/

namespace A392564.P2456807901408258313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109900 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P2456807901408258313

namespace A392564

/-- `∩[A391593(n+1), A109900(n)]` -/
def P2456807901408258313.Spec : Prop :=
  ∀ n, (P2456807901408258313.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P17250736391313505586

`∩[A070265(n+1), A391593(n+1)]`
-/

namespace A392564.P17250736391313505586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P17250736391313505586

namespace A392564

/-- `∩[A070265(n+1), A391593(n+1)]` -/
def P17250736391313505586.Spec : Prop :=
  ∀ n, (P17250736391313505586.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P2031179952189499248

`∩[A076467(n+1), A391593(n+1)]`
-/

namespace A392564.P2031179952189499248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P2031179952189499248

namespace A392564

/-- `∩[A076467(n+1), A391593(n+1)]` -/
def P2031179952189499248.Spec : Prop :=
  ∀ n, (P2031179952189499248.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P18219638129525391808

`∩[A097054(n+1), A391593(n+1)]`
-/

namespace A392564.P18219638129525391808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P18219638129525391808

namespace A392564

/-- `∩[A097054(n+1), A391593(n+1)]` -/
def P18219638129525391808.Spec : Prop :=
  ∀ n, (P18219638129525391808.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P9676840682438680271

`∩[A153147(n+1), A391593(n+1)]`
-/

namespace A392564.P9676840682438680271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P9676840682438680271

namespace A392564

/-- `∩[A153147(n+1), A391593(n+1)]` -/
def P9676840682438680271.Spec : Prop :=
  ∀ n, (P9676840682438680271.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P15536658810602390684

`∩[A179125(n+1), A391593(n+1)]`
-/

namespace A392564.P15536658810602390684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P15536658810602390684

namespace A392564

/-- `∩[A179125(n+1), A391593(n+1)]` -/
def P15536658810602390684.Spec : Prop :=
  ∀ n, (P15536658810602390684.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P17349262544136294261

`∩[A184628(n+1), A391593(n+1)]`
-/

namespace A392564.P17349262544136294261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P17349262544136294261

namespace A392564

/-- `∩[A184628(n+1), A391593(n+1)]` -/
def P17349262544136294261.Spec : Prop :=
  ∀ n, (P17349262544136294261.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P11075099565942360328

`∩[A349201(n+1), A391593(n+1)]`
-/

namespace A392564.P11075099565942360328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P11075099565942360328

namespace A392564

/-- `∩[A349201(n+1), A391593(n+1)]` -/
def P11075099565942360328.Spec : Prop :=
  ∀ n, (P11075099565942360328.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P139606542212513250

`∩[A387255(n+1), A391593(n+1)]`
-/

namespace A392564.P139606542212513250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387255 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P139606542212513250

namespace A392564

/-- `∩[A387255(n+1), A391593(n+1)]` -/
def P139606542212513250.Spec : Prop :=
  ∀ n, (P139606542212513250.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P12519724654839501590

`∩[A387257(n+1), A391593(n+1)]`
-/

namespace A392564.P12519724654839501590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P12519724654839501590

namespace A392564

/-- `∩[A387257(n+1), A391593(n+1)]` -/
def P12519724654839501590.Spec : Prop :=
  ∀ n, (P12519724654839501590.a n : ℤ) = A392564 (n + 1)

end A392564

/-! ## A392564.P12741992995040829134

`∩[A388549(n+1), A391593(n+1)]`
-/

namespace A392564.P12741992995040829134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392564.P12741992995040829134

namespace A392564

/-- `∩[A388549(n+1), A391593(n+1)]` -/
def P12741992995040829134.Spec : Prop :=
  ∀ n, (P12741992995040829134.a n : ℤ) = A392564 (n + 1)

end A392564

/-!
# A392567: Sum of the smallest parts in the partitions of n into 3 parts whose middle part is even.

The programs for A392567, there is no canonical definition to state claims against.
-/

/-! ## A392567.P2347846600694320237

`A393403(n+1)-Δ[A309684(n)]`
-/

namespace A392567.P2347846600694320237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309684 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393403 (n + 1) - (f1 (n + 1) - f1 n)

end

end A392567.P2347846600694320237

/-! ## A392567.P16111718175017537367

`A393403(n+1)+A309684(n)-A309684(n+1)`
-/

namespace A392567.P16111718175017537367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393403 (n + 1) + (A309684 n - A309684 (n + 1))

end

end A392567.P16111718175017537367

/-!
# A392568: Numbers k such that there is a smaller number m > 1 such that k*m equals the concatenation of digit-wise multiplication, keeping the leading digits of k when m has fewer digits.

The programs for A392568, there is no canonical definition to state claims against.
-/

/-! ## A392568.P14589058891723334224

`A316530(A083477(n+2))`
-/

namespace A392568.P14589058891723334224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316530 (A083477 (n + 2)).toNat

end

end A392568.P14589058891723334224

/-! ## A392568.P10132686112855840340

`A342157(A342157(n+3)+2)`
-/

namespace A392568.P10132686112855840340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342157 (A342157 (n + 3) + 2).toNat

end

end A392568.P10132686112855840340

/-! ## A392568.P7833309382077931342

`A340475(A187618(n))+n+2`
-/

namespace A392568.P7833309382077931342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340475 (A187618 n).toNat + (n + 2 : ℤ)

end

end A392568.P7833309382077931342

/-! ## A392568.P3592754503606124031

`A046082(A028246(n+1))+n+2`
-/

namespace A392568.P3592754503606124031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046082 (A028246 (n + 1)).toNat + (n + 2 : ℤ)

end

end A392568.P3592754503606124031

/-!
# A392569: Partial sums of A000788.

The programs for A392569, the canonical program `A392569.P15058182535622603523` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392569 has offset 0).

The definition of A392569 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000788, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392569.P15058182535622603523

`a(n-1)+A000788(n)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392569

/-- `a(n-1)+A000788(n)` -/
def P15058182535622603523.Spec : Prop :=
  ∀ n, P15058182535622603523.a n = A392569 n

theorem P15058182535622603523.correct : P15058182535622603523.Spec := by
  intro n
  simp only [A392569]

end A392569

/-! ## A392569.P16583130268540448287

`∑{#}[n-1, (#+1)*A000120(n-#)]`
-/

namespace A392569.P16583130268540448287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * A000120 (n - k)

end

end A392569.P16583130268540448287

namespace A392569

/-- `∑{#}[n-1, (#+1)*A000120(n-#)]` -/
def P16583130268540448287.Spec : Prop :=
  ∀ n, P16583130268540448287.a n = A392569 n

end A392569

/-! ## A392569.P9241169754010201059

`∑[∑[a(and(n-1, n))+1]]` with `a(0)=0`
-/

namespace A392569.P9241169754010201059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P9241169754010201059

namespace A392569

/-- `∑[∑[a(and(n-1, n))+1]]` -/
def P9241169754010201059.Spec : Prop :=
  ∀ n, (P9241169754010201059.a n : ℤ) = A392569 n

end A392569

/-! ## A392569.P7549421822956798096

`∑[∑[a(floor(n/2))+n%2]]` with `a(0)=0`
-/

namespace A392569.P7549421822956798096
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat + n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P7549421822956798096

namespace A392569

/-- `∑[∑[a(floor(n/2))+n%2]]` -/
def P7549421822956798096.Spec : Prop :=
  ∀ n, (P7549421822956798096.a n : ℤ) = A392569 n

end A392569

/-! ## A392569.P15218457477175559022

`∑[∑[a(n-1)+1-val(n, 2)]]` with `a(0)=0`
-/

namespace A392569.P15218457477175559022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) + 1 - (SequenceMachineLib.valuation n 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P15218457477175559022

namespace A392569

/-- `∑[∑[a(n-1)+1-val(n, 2)]]` -/
def P15218457477175559022.Spec : Prop :=
  ∀ n, P15218457477175559022.a n = A392569 n

end A392569

/-! ## A392569.P4593487759913844168

`∑[∑[1-(val(n, 2)-a(n-1))]]` with `a(0)=0`
-/

namespace A392569.P4593487759913844168
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - ((SequenceMachineLib.valuation n 2 : ℤ) - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P4593487759913844168

namespace A392569

/-- `∑[∑[1-(val(n, 2)-a(n-1))]]` -/
def P4593487759913844168.Spec : Prop :=
  ∀ n, P4593487759913844168.a n = A392569 n

end A392569

/-! ## A392569.P11933673696345186064

`∑[A000788(n)]`
-/

namespace A392569.P11933673696345186064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P11933673696345186064

namespace A392569

/-- `∑[A000788(n)]` -/
def P11933673696345186064.Spec : Prop :=
  ∀ n, P11933673696345186064.a n = A392569 n

end A392569

/-! ## A392569.P10614200335069736294

`∑[sqrt(A163095(n))]`
-/

namespace A392569.P10614200335069736294
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A163095 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P10614200335069736294

namespace A392569

/-- `∑[sqrt(A163095(n))]` -/
def P10614200335069736294.Spec : Prop :=
  ∀ n, P10614200335069736294.a n = (A392569 n : ℝ)

end A392569

/-! ## A392569.P7161096463668452600

`∑[∑[A000120(n)]]`
-/

namespace A392569.P7161096463668452600
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P7161096463668452600

namespace A392569

/-- `∑[∑[A000120(n)]]` -/
def P7161096463668452600.Spec : Prop :=
  ∀ n, P7161096463668452600.a n = A392569 n

end A392569

/-! ## A392569.P9487694513447452888

`∑[A330038(n+1)-(n+1)]`
-/

namespace A392569.P9487694513447452888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330038 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P9487694513447452888

namespace A392569

/-- `∑[A330038(n+1)-(n+1)]` -/
def P9487694513447452888.Spec : Prop :=
  ∀ n, P9487694513447452888.a n = A392569 n

end A392569

/-! ## A392569.P5530248993945244247

`∑[∑[A048881(2*n)]]`
-/

namespace A392569.P5530248993945244247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P5530248993945244247

namespace A392569

/-- `∑[∑[A048881(2*n)]]` -/
def P5530248993945244247.Spec : Prop :=
  ∀ n, P5530248993945244247.a n = A392569 n

end A392569

/-! ## A392569.P4464313916235024543

`∑[∑[A274009(2*n+1)]]`
-/

namespace A392569.P4464313916235024543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274009 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P4464313916235024543

namespace A392569

/-- `∑[∑[A274009(2*n+1)]]` -/
def P4464313916235024543.Spec : Prop :=
  ∀ n, P4464313916235024543.a n = A392569 n

end A392569

/-! ## A392569.P14494237525351218836

`∑[fp[A100922(n)]]`
-/

namespace A392569.P14494237525351218836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100922 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P14494237525351218836

namespace A392569

/-- `∑[fp[A100922(n)]]` -/
def P14494237525351218836.Spec : Prop :=
  ∀ n, (P14494237525351218836.a n : ℤ) = A392569 n

end A392569

/-! ## A392569.P16398827054336182815

`∑[fp[A343934(n+1)]]`
-/

namespace A392569.P16398827054336182815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343934 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392569.P16398827054336182815

namespace A392569

/-- `∑[fp[A343934(n+1)]]` -/
def P16398827054336182815.Spec : Prop :=
  ∀ n, (P16398827054336182815.a n : ℤ) = A392569 n

end A392569

/-!
# A392570: a(n) = numerator(b(n)), where b(n) = b(n-1) + n if n is odd and b(n-1)*n/(b(n-1) + n) if n is even, with b(0) = 0.

The programs for A392570, there is no canonical definition to state claims against.
-/

/-! ## A392570.P1570846944313005399

`A068307(lcm(3, (10^n+8)/9))`
-/

namespace A392570.P1570846944313005399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068307 (Int.lcm 3 (SequenceMachineLib.roundAway ((10 ^ n + 8 : ℚ) / 9)))

end

end A392570.P1570846944313005399

/-! ## A392570.P17849742745077961955

`A348526(A283379(n))`
-/

namespace A392570.P17849742745077961955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348526 (A283379 n).toNat

end

end A392570.P17849742745077961955

/-!
# A392574: Number of n X n Hankel matrices with entries in {-1,1} with nonzero determinant.

The programs for A392574, there is no canonical definition to state claims against.
-/

/-! ## A392574.P12139473838625664077

`A076707(A098588(n))`
-/

namespace A392574.P12139473838625664077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076707 (A098588 n).toNat

end

end A392574.P12139473838625664077

/-!
# A392578: Expansion of 1 / ((1-x)^3 - x)^2.

The programs for A392578, the canonical program `A392578.P10088105604886602802` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392578 has offset 0).

The definition of A392578 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` (program `A392578.P10088105604886602802`, by `A392578.P10088105604886602802.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392578.P10088105604886602802

`ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392578

/-- `ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` -/
def P10088105604886602802.Spec : Prop :=
  ∀ n, P10088105604886602802.a n = A392578 n

theorem P10088105604886602802.correct : P10088105604886602802.Spec := by
  intro n
  simp only [A392578]

end A392578

/-! ## A392578.P15546021699940885560

`∑{#}[n, (#+1)*C(n+2*#+5, n-#)]`
-/

namespace A392578.P15546021699940885560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * Nat.choose (n + 2 * k + 5) ((n : ℤ) - (k : ℤ)).toNat

end

end A392578.P15546021699940885560

namespace A392578

/-- `∑{#}[n, (#+1)*C(n+2*#+5, n-#)]` -/
def P15546021699940885560.Spec : Prop :=
  ∀ n, (P15546021699940885560.a n : ℤ) = A392578 n

end A392578

/-!
# A392579: Expansion of 1 / ((1-x)^4 - x)^2.

The programs for A392579, the canonical program `A392579.P9642938909060208145` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392579 has offset 0).

The definition of A392579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))` (program `A392579.P9642938909060208145`, by `A392579.P9642938909060208145.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392579.P9642938909060208145

`ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392579

/-- `ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))` -/
def P9642938909060208145.Spec : Prop :=
  ∀ n, P9642938909060208145.a n = A392579 n

theorem P9642938909060208145.correct : P9642938909060208145.Spec := by
  intro n
  simp only [A392579]

end A392579

/-! ## A392579.P8364928741963931066

`∑{#}[n, (#+1)*C(n+3*#+7, n-#)]`
-/

namespace A392579.P8364928741963931066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * Nat.choose (n + 3 * k + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A392579.P8364928741963931066

namespace A392579

/-- `∑{#}[n, (#+1)*C(n+3*#+7, n-#)]` -/
def P8364928741963931066.Spec : Prop :=
  ∀ n, (P8364928741963931066.a n : ℤ) = A392579 n

end A392579

/-! ## A392579.P12867035954512883172

`∑{#}[n, A055991(#+1)*A055991(n-#+1)]`
-/

namespace A392579.P12867035954512883172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055991 (k + 1) * A055991 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A392579.P12867035954512883172

namespace A392579

/-- `∑{#}[n, A055991(#+1)*A055991(n-#+1)]` -/
def P12867035954512883172.Spec : Prop :=
  ∀ n, P12867035954512883172.a n = A392579 n

end A392579

/-!
# A392580: Expansion of 1 / ((1-x)^5 - x)^2.

The programs for A392580, the canonical program `A392580.P5845465751003165394` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392580 has offset 0).

The definition of A392580 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))` (program `A392580.P5845465751003165394`, by `A392580.P5845465751003165394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392580.P5845465751003165394

`ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392580

/-- `ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))` -/
def P5845465751003165394.Spec : Prop :=
  ∀ n, P5845465751003165394.a n = A392580 n

theorem P5845465751003165394.correct : P5845465751003165394.Spec := by
  intro n
  simp only [A392580]

end A392580

/-! ## A392580.P11204957674844056293

`∑{#}[n, (#+1)*C(n+4*#+9, n-#)]`
-/

namespace A392580.P11204957674844056293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * Nat.choose (n + 4 * k + 9) ((n : ℤ) - (k : ℤ)).toNat

end

end A392580.P11204957674844056293

namespace A392580

/-- `∑{#}[n, (#+1)*C(n+4*#+9, n-#)]` -/
def P11204957674844056293.Spec : Prop :=
  ∀ n, (P11204957674844056293.a n : ℤ) = A392580 n

end A392580

/-!
# A392581: Expansion of 1 / ((1-x)^3 - x^2)^2.

The programs for A392581, the canonical program `A392581.P7704139350939474602` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392581 has offset 0).

The definition of A392581 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))` (program `A392581.P7704139350939474602`, by `A392581.P7704139350939474602.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392581.P7704139350939474602

`ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392581

/-- `ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))` -/
def P7704139350939474602.Spec : Prop :=
  ∀ n, P7704139350939474602.a n = A392581 n

theorem P7704139350939474602.correct : P7704139350939474602.Spec := by
  intro n
  simp only [A392581]

end A392581

/-! ## A392581.P17021676120234777383

`∑{#}[floor(n/2), (#+1)*C(n+#+5, n-2*#)]`
-/

namespace A392581.P17021676120234777383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + k + 5) ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A392581.P17021676120234777383

namespace A392581

/-- `∑{#}[floor(n/2), (#+1)*C(n+#+5, n-2*#)]` -/
def P17021676120234777383.Spec : Prop :=
  ∀ n, (P17021676120234777383.a n : ℤ) = A392581 n

end A392581

/-! ## A392581.P6757599730229490730

`∑{#}[n, A095263(#+1)*A095263(n-#+1)]`
-/

namespace A392581.P6757599730229490730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A095263 (k + 1) * A095263 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A392581.P6757599730229490730

namespace A392581

/-- `∑{#}[n, A095263(#+1)*A095263(n-#+1)]` -/
def P6757599730229490730.Spec : Prop :=
  ∀ n, P6757599730229490730.a n = A392581 n

end A392581

/-!
# A392582: Expansion of 1 / ((1-x)^4 - x^2)^2.

The programs for A392582, the canonical program `A392582.P8391907930882077202` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392582 has offset 0).

The definition of A392582 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))` (program `A392582.P8391907930882077202`, by `A392582.P8391907930882077202.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392582.P8391907930882077202

`ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392582

/-- `ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))` -/
def P8391907930882077202.Spec : Prop :=
  ∀ n, P8391907930882077202.a n = A392582 n

theorem P8391907930882077202.correct : P8391907930882077202.Spec := by
  intro n
  simp only [A392582]

end A392582

/-! ## A392582.P12686992283834270638

`∑{#}[floor(n/2), (#+1)*C(n+2*#+7, n-2*#)]`
-/

namespace A392582.P12686992283834270638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + 2 * k + 7) ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A392582.P12686992283834270638

namespace A392582

/-- `∑{#}[floor(n/2), (#+1)*C(n+2*#+7, n-2*#)]` -/
def P12686992283834270638.Spec : Prop :=
  ∀ n, (P12686992283834270638.a n : ℤ) = A392582 n

end A392582

/-!
# A392583: Expansion of 1 / ((1-x)^5 - x^2)^2.

The programs for A392583, the canonical program `A392583.P834270837682681426` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392583 has offset 0).

The definition of A392583 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))` (program `A392583.P834270837682681426`, by `A392583.P834270837682681426.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392583.P834270837682681426

`ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392583

/-- `ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))` -/
def P834270837682681426.Spec : Prop :=
  ∀ n, P834270837682681426.a n = A392583 n

theorem P834270837682681426.correct : P834270837682681426.Spec := by
  intro n
  simp only [A392583]

end A392583

/-! ## A392583.P6390863534803719590

`∑{#}[floor(n/2), (#+1)*C(n+3*#+9, n-2*#)]`
-/

namespace A392583.P6390863534803719590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + 3 * k + 9) ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A392583.P6390863534803719590

namespace A392583

/-- `∑{#}[floor(n/2), (#+1)*C(n+3*#+9, n-2*#)]` -/
def P6390863534803719590.Spec : Prop :=
  ∀ n, (P6390863534803719590.a n : ℤ) = A392583 n

end A392583

/-!
# A392584: Expansion of 1 / ((1-x)^3 - x^3)^2.

The programs for A392584, the canonical program `A392584.P100911584461057635` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392584 has offset 0).

The definition of A392584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))` (program `A392584.P100911584461057635`, by `A392584.P100911584461057635.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392584.P100911584461057635

`ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392584

/-- `ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))` -/
def P100911584461057635.Spec : Prop :=
  ∀ n, P100911584461057635.a n = A392584 n

theorem P100911584461057635.correct : P100911584461057635.Spec := by
  intro n
  simp only [A392584]

end A392584

/-! ## A392584.P278035837129952323

`∑{#}[floor(n/3), (#+1)*C(n+5, n-3*#)]`
-/

namespace A392584.P278035837129952323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + 5) ((n : ℤ) - (3 * k : ℤ)).toNat

end

end A392584.P278035837129952323

namespace A392584

/-- `∑{#}[floor(n/3), (#+1)*C(n+5, n-3*#)]` -/
def P278035837129952323.Spec : Prop :=
  ∀ n, (P278035837129952323.a n : ℤ) = A392584 n

end A392584

/-!
# A392585: Expansion of 1 / ((1-x)^4 - x^3)^2.

The programs for A392585, the canonical program `A392585.P12874651179010104792` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392585 has offset 0).

The definition of A392585 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))` (program `A392585.P12874651179010104792`, by `A392585.P12874651179010104792.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392585.P12874651179010104792

`ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392585

/-- `ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))` -/
def P12874651179010104792.Spec : Prop :=
  ∀ n, P12874651179010104792.a n = A392585 n

theorem P12874651179010104792.correct : P12874651179010104792.Spec := by
  intro n
  simp only [A392585]

end A392585

/-! ## A392585.P4701044624864163038

`∑{#}[floor(n/3), (#+1)*C(n+#+7, n-3*#)]`
-/

namespace A392585.P4701044624864163038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + k + 7) ((n : ℤ) - (3 * k : ℤ)).toNat

end

end A392585.P4701044624864163038

namespace A392585

/-- `∑{#}[floor(n/3), (#+1)*C(n+#+7, n-3*#)]` -/
def P4701044624864163038.Spec : Prop :=
  ∀ n, (P4701044624864163038.a n : ℤ) = A392585 n

end A392585

/-!
# A392586: Expansion of 1 / ((1-x)^5 - x^3)^2.

The programs for A392586, the canonical program `A392586.P7883438206626576855` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392586 has offset 0).

The definition of A392586 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))` (program `A392586.P7883438206626576855`, by `A392586.P7883438206626576855.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392586.P7883438206626576855

`ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392586

/-- `ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))` -/
def P7883438206626576855.Spec : Prop :=
  ∀ n, P7883438206626576855.a n = A392586 n

theorem P7883438206626576855.correct : P7883438206626576855.Spec := by
  intro n
  simp only [A392586]

end A392586

/-! ## A392586.P13774011378509700553

`∑{#}[floor(n/3), (#+1)*C(n+2*#+9, n-3*#)]`
-/

namespace A392586.P13774011378509700553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + 2 * k + 9) ((n : ℤ) - (3 * k : ℤ)).toNat

end

end A392586.P13774011378509700553

namespace A392586

/-- `∑{#}[floor(n/3), (#+1)*C(n+2*#+9, n-3*#)]` -/
def P13774011378509700553.Spec : Prop :=
  ∀ n, (P13774011378509700553.a n : ℤ) = A392586 n

end A392586

/-!
# A392587: Expansion of 1 / ((1-x)^3 - x^4)^2.

The programs for A392587, the canonical program `A392587.P7012137870044200979` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392587 has offset 0).

The definition of A392587 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))` (program `A392587.P7012137870044200979`, by `A392587.P7012137870044200979.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392587.P7012137870044200979

`ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392587

/-- `ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))` -/
def P7012137870044200979.Spec : Prop :=
  ∀ n, P7012137870044200979.a n = A392587 n

theorem P7012137870044200979.correct : P7012137870044200979.Spec := by
  intro n
  simp only [A392587]

end A392587

/-! ## A392587.P11318944322222705712

`∑{#}[floor(n/4), (#+1)*C(n-#+5, n-4*#)]`
-/

namespace A392587.P11318944322222705712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose ((n : ℤ) - (k : ℤ) + 5).toNat ((n : ℤ) - (4 * k : ℤ)).toNat

end

end A392587.P11318944322222705712

namespace A392587

/-- `∑{#}[floor(n/4), (#+1)*C(n-#+5, n-4*#)]` -/
def P11318944322222705712.Spec : Prop :=
  ∀ n, (P11318944322222705712.a n : ℤ) = A392587 n

end A392587

/-!
# A392588: Expansion of 1 / ((1-x)^4 - x^4)^2.

The programs for A392588, the canonical program `A392588.P73157773485409300` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392588 has offset 0).

The definition of A392588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))` (program `A392588.P73157773485409300`, by `A392588.P73157773485409300.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392588.P73157773485409300

`ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392588

/-- `ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))` -/
def P73157773485409300.Spec : Prop :=
  ∀ n, P73157773485409300.a n = A392588 n

theorem P73157773485409300.correct : P73157773485409300.Spec := by
  intro n
  simp only [A392588]

end A392588

/-! ## A392588.P7797297750511188933

`∑{#}[floor(n/4), (#+1)*C(n+7, n-4*#)]`
-/

namespace A392588.P7797297750511188933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + 7) ((n : ℤ) - (4 * k : ℤ)).toNat

end

end A392588.P7797297750511188933

namespace A392588

/-- `∑{#}[floor(n/4), (#+1)*C(n+7, n-4*#)]` -/
def P7797297750511188933.Spec : Prop :=
  ∀ n, (P7797297750511188933.a n : ℤ) = A392588 n

end A392588

/-!
# A392589: Expansion of 1 / ((1-x)^5 - x^4)^2.

The programs for A392589, the canonical program `A392589.P6337177248237213265` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392589 has offset 0).

The definition of A392589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))` (program `A392589.P6337177248237213265`, by `A392589.P6337177248237213265.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392589.P6337177248237213265

`ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392589

/-- `ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))` -/
def P6337177248237213265.Spec : Prop :=
  ∀ n, P6337177248237213265.a n = A392589 n

theorem P6337177248237213265.correct : P6337177248237213265.Spec := by
  intro n
  simp only [A392589]

end A392589

/-! ## A392589.P18362674861649339927

`∑{#}[floor(n/4), (#+1)*C(n+#+9, n-4*#)]`
-/

namespace A392589.P18362674861649339927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose (n + k + 9) ((n : ℤ) - (4 * k : ℤ)).toNat

end

end A392589.P18362674861649339927

namespace A392589

/-- `∑{#}[floor(n/4), (#+1)*C(n+#+9, n-4*#)]` -/
def P18362674861649339927.Spec : Prop :=
  ∀ n, (P18362674861649339927.a n : ℤ) = A392589 n

end A392589

/-!
# A392590: Upper irredundance and domination number of the n-Moebius ladder.

The programs for A392590, the canonical program `A392590.P11969927368070026159` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392590 has offset 1).

The definition of A392590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392590.P8136636966120272401

`ogf((1+2x^2+x^3)/(1-x-x^4+x^5))`
-/

namespace A392590.P8136636966120272401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, 1] [1, -1, 0, 0, -1, 1] n

end

end A392590.P8136636966120272401

namespace A392590

/-- `ogf((1+2x^2+x^3)/(1-x-x^4+x^5))` -/
def P8136636966120272401.Spec : Prop :=
  ∀ n, P8136636966120272401.a n = A392590 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8136636966120272401.correct : P8136636966120272401.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392590, Nat.add_sub_cancel, A392590.P8136636966120272401.a, A392590.P11969927368070026159.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392590

/-! ## A392590.P11969927368070026159

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392590

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P11969927368070026159.Spec : Prop :=
  ∀ n, P11969927368070026159.a n = A392590 (n + 1)

theorem P11969927368070026159.correct : P11969927368070026159.Spec := by
  intro n
  simp only [A392590, Nat.add_sub_cancel]

end A392590

/-! ## A392590.P1563840136908132311

`4+floor((n-4)/4)+2*floor((n-2)/4)+floor((n+1)/4)`
-/

namespace A392590.P1563840136908132311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 + ⌊((n : ℤ) - 4 : ℚ) / 4⌋ + 2 * ⌊((n : ℤ) - 2 : ℚ) / 4⌋ + ⌊(n + 1 : ℚ) / 4⌋

end

end A392590.P1563840136908132311

namespace A392590

/-- `4+floor((n-4)/4)+2*floor((n-2)/4)+floor((n+1)/4)` -/
def P1563840136908132311.Spec : Prop :=
  ∀ n, P1563840136908132311.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P14156293536539085956

`(4*(n+1)+2*cos((n+1)*π/2)-1-(-1)^(n+1))/4`
-/

namespace A392590.P14156293536539085956
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 * (n + 1) : ℝ) + 2 * Real.cos ((n + 1 : ℝ) * Real.pi / 2) - 1 - ((-1) ^ (n + 1) : ℝ)) / 4

end

end A392590.P14156293536539085956

namespace A392590

/-- `(4*(n+1)+2*cos((n+1)*π/2)-1-(-1)^(n+1))/4` -/
def P14156293536539085956.Spec : Prop :=
  ∀ n, P14156293536539085956.a n = (A392590 (n + 1) : ℝ)

end A392590

/-! ## A392590.P7425826552619368001

`ceil(or(3, 3*n)/3)`
-/

namespace A392590.P7425826552619368001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 3 (3 * n) : ℚ) / 3⌉

end

end A392590.P7425826552619368001

namespace A392590

/-- `ceil(or(3, 3*n)/3)` -/
def P7425826552619368001.Spec : Prop :=
  ∀ n, P7425826552619368001.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P13021586534702308480

`char[or(3, n)]+or(1, n)`
-/

namespace A392590.P13021586534702308480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + Nat.lor 1 n

end

end A392590.P13021586534702308480

namespace A392590

/-- `char[or(3, n)]+or(1, n)` -/
def P13021586534702308480.Spec : Prop :=
  ∀ n, (P13021586534702308480.a n : ℤ) = A392590 (n + 1)

end A392590

/-! ## A392590.P5464729913034628115

`log2(gcd(2, ∑[∑[n]]))+n`
-/

namespace A392590.P5464729913034628115
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ) + (n : ℝ)

end

end A392590.P5464729913034628115

namespace A392590

/-- `log2(gcd(2, ∑[∑[n]]))+n` -/
def P5464729913034628115.Spec : Prop :=
  ∀ n, P5464729913034628115.a n = (A392590 (n + 1) : ℝ)

end A392590

/-! ## A392590.P12197231173571189468

`floor(sqrt((n+3)%4)+n)`
-/

namespace A392590.P12197231173571189468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (((n + 3) % 4 : ℕ) : ℝ) + (n : ℝ)⌋

end

end A392590.P12197231173571189468

namespace A392590

/-- `floor(sqrt((n+3)%4)+n)` -/
def P12197231173571189468.Spec : Prop :=
  ∀ n, P12197231173571189468.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P3201671324629271572

`n+1-∑[∑[n]]%2`
-/

namespace A392590.P3201671324629271572
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ)

end

end A392590.P3201671324629271572

namespace A392590

/-- `n+1-∑[∑[n]]%2` -/
def P3201671324629271572.Spec : Prop :=
  ∀ n, P3201671324629271572.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P18296117355160944040

`n+1-and(1, ∑[∑[n]])`
-/

namespace A392590.P18296117355160944040
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A392590.P18296117355160944040

namespace A392590

/-- `n+1-and(1, ∑[∑[n]])` -/
def P18296117355160944040.Spec : Prop :=
  ∀ n, P18296117355160944040.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P6981988777523120945

`fp[sin(2*n%4)+n]`
-/

namespace A392590.P6981988777523120945
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin ((2 * (n % 4) : ℕ) : ℝ) + (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A392590.P6981988777523120945

namespace A392590

/-- `fp[sin(2*n%4)+n]` -/
def P6981988777523120945.Spec : Prop :=
  ∀ n, (P6981988777523120945.a n : ℤ) = A392590 (n + 1)

end A392590

/-! ## A392590.P13236434984805363324

`a(n-4)+4` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4`
-/

namespace A392590.P13236434984805363324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3, 4] fun n a =>
  a (n - 4) + 4

end

end A392590.P13236434984805363324

namespace A392590

/-- `a(n-4)+4` -/
def P13236434984805363324.Spec : Prop :=
  ∀ n, (P13236434984805363324.a n : ℤ) = A392590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13236434984805363324.correct : P13236434984805363324.Spec := by
  sequence_tactic Tactics.keepers_merged [A392590] [A392590.P13236434984805363324.a, A392590.P11969927368070026159.a] []

end A392590

/-! ## A392590.P11388894333114155948

`∑[abs(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`
-/

namespace A392590.P11388894333114155948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P11388894333114155948

namespace A392590

/-- `∑[abs(a(n-4))]` -/
def P11388894333114155948.Spec : Prop :=
  ∀ n, (P11388894333114155948.a n : ℤ) = A392590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11388894333114155948.correct : P11388894333114155948.Spec := by
  sequence_tactic Tactics.keepers_merged [A392590] [A392590.P11388894333114155948.f1, A392590.P11388894333114155948.a, A392590.P11969927368070026159.a] []

end A392590

/-! ## A392590.P6146712615244581301

`∑[dr(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`
-/

namespace A392590.P6146712615244581301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P6146712615244581301

namespace A392590

/-- `∑[dr(a(n-4))]` -/
def P6146712615244581301.Spec : Prop :=
  ∀ n, (P6146712615244581301.a n : ℤ) = A392590 (n + 1)

end A392590

/-! ## A392590.P11950619866694243620

`∑[floor(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A392590.P11950619866694243620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P11950619866694243620

namespace A392590

/-- `∑[floor(a(n-4))]` -/
def P11950619866694243620.Spec : Prop :=
  ∀ n, (P11950619866694243620.a n : ℤ) = A392590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11950619866694243620.correct : P11950619866694243620.Spec := by
  sequence_tactic Tactics.keepers_merged [A392590] [A392590.P11950619866694243620.f1, A392590.P11950619866694243620.a, A392590.P11969927368070026159.a] []

end A392590

/-! ## A392590.P8182828895917497701

`∑[ceil(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A392590.P8182828895917497701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P8182828895917497701

namespace A392590

/-- `∑[ceil(a(n-4))]` -/
def P8182828895917497701.Spec : Prop :=
  ∀ n, (P8182828895917497701.a n : ℤ) = A392590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8182828895917497701.correct : P8182828895917497701.Spec := by
  sequence_tactic Tactics.keepers_merged [A392590] [A392590.P8182828895917497701.f1, A392590.P8182828895917497701.a, A392590.P11969927368070026159.a] []

end A392590

/-! ## A392590.P6442781017124905440

`∑[round(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1`

`round` is left out, it is the identity on integers.
-/

namespace A392590.P6442781017124905440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P6442781017124905440

namespace A392590

/-- `∑[round(a(n-4))]` -/
def P6442781017124905440.Spec : Prop :=
  ∀ n, (P6442781017124905440.a n : ℤ) = A392590 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6442781017124905440.correct : P6442781017124905440.Spec := by
  sequence_tactic Tactics.keepers_merged [A392590] [A392590.P6442781017124905440.f1, A392590.P6442781017124905440.a, A392590.P11969927368070026159.a] []

end A392590

/-! ## A392590.P7291160667462096171

`∑[((2*n+1)%8)%3]`
-/

namespace A392590.P7291160667462096171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) % 8 % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392590.P7291160667462096171

namespace A392590

/-- `∑[((2*n+1)%8)%3]` -/
def P7291160667462096171.Spec : Prop :=
  ∀ n, (P7291160667462096171.a n : ℤ) = A392590 (n + 1)

end A392590

/-! ## A392590.P14436717326675959281

`ceil(and(3, n-1)/3+n)`
-/

namespace A392590.P14436717326675959281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.land 3 ((n : ℤ) - 1) : ℚ) / 3 + (n : ℚ)⌉

end

end A392590.P14436717326675959281

namespace A392590

/-- `ceil(and(3, n-1)/3+n)` -/
def P14436717326675959281.Spec : Prop :=
  ∀ n, P14436717326675959281.a n = A392590 (n + 1)

end A392590

/-! ## A392590.P8840579828964539710

`n+1-char[xor(1, n)+n]`
-/

namespace A392590.P8840579828964539710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A392590.P8840579828964539710

namespace A392590

/-- `n+1-char[xor(1, n)+n]` -/
def P8840579828964539710.Spec : Prop :=
  ∀ n, P8840579828964539710.a n = A392590 (n + 1)

end A392590

/-!
# A392591: Number of platypus graphs on n vertices.

The programs for A392591, there is no canonical definition to state claims against.
-/

/-! ## A392591.P9453979567332808839

`floor(floor(A037922(n)/4)/4)`
-/

namespace A392591.P9453979567332808839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A037922 n : ℚ) / 4⌋ : ℚ) / 4⌋

end

end A392591.P9453979567332808839

/-! ## A392591.P14829301346722664291

`and((2-n)², A289324(2*(n+1)))`
-/

namespace A392591.P14829301346722664291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((2 - (n : ℤ)) ^ 2) (A289324 (2 * (n + 1)))

end

end A392591.P14829301346722664291

/-! ## A392591.P17848058667782261660

`∑{d}[C(A037026(n), n+1), 4-and(2, #)]`
-/

namespace A392591.P17848058667782261660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A037026 n).toNat (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (4 - (Nat.land 2 d : ℤ))

end

end A392591.P17848058667782261660

/-! ## A392591.P5547274804165416674

`A025581(A130661(n))`
-/

namespace A392591.P5547274804165416674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A130661 n).toNat

end

end A392591.P5547274804165416674

/-! ## A392591.P92882877682494437

`A054439(A119429(n))`
-/

namespace A392591.P92882877682494437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054439 (A119429 n).toNat

end

end A392591.P92882877682494437

/-!
# A392592: Intersection of A391845 and A391866.

The programs for A392592, there is no canonical definition to state claims against.
-/

/-! ## A392592.P10009512250081031020

`filter[A391866(1+n), A391844(#)]`
-/

namespace A392592.P10009512250081031020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391866 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391844 (f1 j).toNat = 1) n)

end

end A392592.P10009512250081031020

/-! ## A392592.P552244646245801725

`∩[A141757(n+1), A391866(n+1)]`
-/

namespace A392592.P552244646245801725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141757 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391866 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392592.P552244646245801725

/-!
# A392594: Numbers k such that A003415(k) == A276085(k) (mod 4), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A392594, there is no canonical definition to state claims against.
-/

/-! ## A392594.P6291596019567589574

`∪[A017089(n), A368995(n+1)]`
-/

namespace A392594.P6291596019567589574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368995 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392594.P6291596019567589574

/-!
# A392595: a(n) = A324895(n) mod 360, where A324895 gives the largest proper divisor of primorial base exp-function.

The programs for A392595, the canonical program `A392595.P12142057452632450430` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392595 has offset 0).

The definition of A392595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392595.P12142057452632450430

`A324895(n)%360`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392595

/-- `A324895(n)%360` -/
def P12142057452632450430.Spec : Prop :=
  ∀ n, P12142057452632450430.a n = A392595 n

theorem P12142057452632450430.correct : P12142057452632450430.Spec := by
  intro n
  simp only [A392595]

end A392595

/-! ## A392595.P3936936528821808286

`A032742(A276086(n))%360`
-/

namespace A392595.P3936936528821808286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032742 (A276086 n).toNat) 360

end

end A392595.P3936936528821808286

namespace A392595

/-- `A032742(A276086(n))%360` -/
def P3936936528821808286.Spec : Prop :=
  ∀ n, P3936936528821808286.a n = A392595 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3936936528821808286.correct : P3936936528821808286.Spec := by
  sequence_tactic Tactics.offset_window_closers [A392595] [A392595.P3936936528821808286.a, A392595.P12142057452632450430.a] []

end A392595

/-!
# A392596: a(n) = A276086(n) mod 360, where A276086 is the primorial base exp-function.

The programs for A392596, the canonical program `A392596.P4976257997501742737` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392596 has offset 0).

The definition of A392596 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276086(n)%360` (program `A392596.P4976257997501742737`, by `A392596.P4976257997501742737.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392596.P4976257997501742737

`A276086(n)%360`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392596

/-- `A276086(n)%360` -/
def P4976257997501742737.Spec : Prop :=
  ∀ n, P4976257997501742737.a n = A392596 n

theorem P4976257997501742737.correct : P4976257997501742737.Spec := by
  intro n
  simp only [A392596]

end A392596

/-! ## A392596.P1993691089425318561

`(A373849(n)+A003415(n))%360`
-/

namespace A392596.P1993691089425318561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373849 n + A003415 n) 360

end

end A392596.P1993691089425318561

namespace A392596

/-- `(A373849(n)+A003415(n))%360` -/
def P1993691089425318561.Spec : Prop :=
  ∀ n, P1993691089425318561.a n = A392596 n

/-- Found by the tactic `unfold_references`. -/
theorem P1993691089425318561.correct : P1993691089425318561.Spec := by
  intro n
  simp only [A392596, Nat.add_sub_cancel, A392596.P1993691089425318561.a, A392596.P4976257997501742737.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A373849, A373849.P17528066615720663613.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A392596

/-! ## A392596.P10892679750854751218

`(A358764(n)+A324895(n))%360`
-/

namespace A392596.P10892679750854751218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A358764 n + A324895 n) 360

end

end A392596.P10892679750854751218

namespace A392596

/-- `(A358764(n)+A324895(n))%360` -/
def P10892679750854751218.Spec : Prop :=
  ∀ n, P10892679750854751218.a n = A392596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10892679750854751218.correct : P10892679750854751218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392596] [A392596.P10892679750854751218.a, A392596.P4976257997501742737.a] [A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A358764, A358764.P15713081182403681202.a, A002110, A002110.P13704446489392701398.a, A032742, A032742.P14489579072839730134.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a]

end A392596

/-! ## A392596.P16620644760821184916

`(A328571(n)*A328572(n))%360`
-/

namespace A392596.P16620644760821184916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328571 n * A328572 n) 360

end

end A392596.P16620644760821184916

namespace A392596

/-- `(A328571(n)*A328572(n))%360` -/
def P16620644760821184916.Spec : Prop :=
  ∀ n, P16620644760821184916.a n = A392596 n

end A392596

/-! ## A392596.P5041874956460445047

`(A053669(n)*a(A276151(n)))%360` with `a(0)=1`
-/

namespace A392596.P5041874956460445047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A053669 n * a (A276151 n).toNat) 360

end

end A392596.P5041874956460445047

namespace A392596

/-- `(A053669(n)*a(A276151(n)))%360` -/
def P5041874956460445047.Spec : Prop :=
  ∀ n, P5041874956460445047.a n = A392596 n

end A392596

/-! ## A392596.P14024475254752780865

`(A328572(n)*A342002(n)-A342016(n))%360`
-/

namespace A392596.P14024475254752780865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328572 n * A342002 n - A342016 n) 360

end

end A392596.P14024475254752780865

namespace A392596

/-- `(A328572(n)*A342002(n)-A342016(n))%360` -/
def P14024475254752780865.Spec : Prop :=
  ∀ n, P14024475254752780865.a n = A392596 n

end A392596

/-! ## A392596.P7641430049162838980

`(A328572(n)*A328573(n)*A328580(n))%360`
-/

namespace A392596.P7641430049162838980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328572 n * A328573 n * A328580 n) 360

end

end A392596.P7641430049162838980

namespace A392596

/-- `(A328572(n)*A328573(n)*A328580(n))%360` -/
def P7641430049162838980.Spec : Prop :=
  ∀ n, P7641430049162838980.a n = A392596 n

end A392596

/-! ## A392596.P4983924746069969340

`A328627(A328625(n))%360`
-/

namespace A392596.P4983924746069969340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328627 (A328625 n).toNat) 360

end

end A392596.P4983924746069969340

namespace A392596

/-- `A328627(A328625(n))%360` -/
def P4983924746069969340.Spec : Prop :=
  ∀ n, P4983924746069969340.a n = A392596 n

end A392596

/-!
# A392597: The largest 7-smooth divisor of n.

The programs for A392597, the canonical program `A392597.P12125127422441468717` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392597 has offset 1).

The definition of A392597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392597.P12125127422441468717

`A006519(n+1)*A038500(n+1)*A060904(n+1)*A268354(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392597

/-- `A006519(n+1)*A038500(n+1)*A060904(n+1)*A268354(n+1)` -/
def P12125127422441468717.Spec : Prop :=
  ∀ n, P12125127422441468717.a n = A392597 (n + 1)

theorem P12125127422441468717.correct : P12125127422441468717.Spec := by
  intro n
  simp only [A392597, Nat.add_sub_cancel]

end A392597

/-! ## A392597.P13735536121429953744

`2^A007814(n+1)*3^A007949(n+1)*5^A112765(n+1)*7^A214411(n+1)`
-/

namespace A392597.P13735536121429953744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A007814 (n + 1) : ℤ) * (3 : ℚ) ^ (A007949 (n + 1) : ℤ) * (5 : ℚ) ^ (A112765 (n + 1) : ℤ) * (7 : ℚ) ^ (A214411 (n + 1) : ℤ)

end

end A392597.P13735536121429953744

namespace A392597

/-- `2^A007814(n+1)*3^A007949(n+1)*5^A112765(n+1)*7^A214411(n+1)` -/
def P13735536121429953744.Spec : Prop :=
  ∀ n, P13735536121429953744.a n = (A392597 (n + 1) : ℚ)

end A392597

/-! ## A392597.P17740500971708215379

`2^val(n+1, 2)*3^val(n+1, 3)*5^val(n+1, 5)*7^val(n+1, 7)`
-/

namespace A392597.P17740500971708215379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2 * 3 ^ SequenceMachineLib.valuation (n + 1) 3 * 5 ^ SequenceMachineLib.valuation (n + 1) 5 * 7 ^ SequenceMachineLib.valuation (n + 1) 7

end

end A392597.P17740500971708215379

namespace A392597

/-- `2^val(n+1, 2)*3^val(n+1, 3)*5^val(n+1, 5)*7^val(n+1, 7)` -/
def P17740500971708215379.Spec : Prop :=
  ∀ n, (P17740500971708215379.a n : ℤ) = A392597 (n + 1)

end A392597

/-! ## A392597.P2113130066999019190

`gcd(n+1, A085911(n+1))`
-/

namespace A392597.P2113130066999019190
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A085911 (n + 1))

end

end A392597.P2113130066999019190

namespace A392597

/-- `gcd(n+1, A085911(n+1))` -/
def P2113130066999019190.Spec : Prop :=
  ∀ n, (P2113130066999019190.a n : ℤ) = A392597 (n + 1)

end A392597

/-! ## A392597.P14921501313272981308

`A268354(n+1)*A355582(n+1)`
-/

namespace A392597.P14921501313272981308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268354 (n + 1) * A355582 (n + 1)

end

end A392597.P14921501313272981308

namespace A392597

/-- `A268354(n+1)*A355582(n+1)` -/
def P14921501313272981308.Spec : Prop :=
  ∀ n, P14921501313272981308.a n = A392597 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14921501313272981308.correct : P14921501313272981308.Spec := by
  intro n
  simp only [A392597, Nat.add_sub_cancel, A392597.P14921501313272981308.a, A392597.P12125127422441468717.a, A006519, A006519.P10435570611646570274.a, A038500, A038500.P18314557775098268376.a, A060904, A060904.P16944624439859412439.a, A268354, A268354.P10115715284015612897.a, A355582, A355582.P2103007522092691824.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A392597

/-! ## A392597.P372198277649051769

`A392598(n+1)/A268357(n+1)`
-/

namespace A392597.P372198277649051769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392598 (n + 1) : ℚ) / (A268357 (n + 1) : ℚ)

end

end A392597.P372198277649051769

namespace A392597

/-- `A392598(n+1)/A268357(n+1)` -/
def P372198277649051769.Spec : Prop :=
  ∀ n, P372198277649051769.a n = (A392597 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P372198277649051769.correct : P372198277649051769.Spec := by
  sequence_tactic Tactics.window7_closers_references [A392597] [A392597.P372198277649051769.a, A392597.P12125127422441468717.a] [A006519, A006519.P10435570611646570274.a, A038500, A038500.P18314557775098268376.a, A060904, A060904.P16944624439859412439.a, A268354, A268354.P10115715284015612897.a, A268357, A268357.P18137926909629067622.a, A392598, A392598.P12361947951948516843.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a]

end A392597

/-! ## A392597.P4114506392593736445

`(n+1)/A242603(A132740(A038502(n+1)))`
-/

namespace A392597.P4114506392593736445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A242603 (A132740 (A038502 (n + 1)).toNat).toNat : ℚ)

end

end A392597.P4114506392593736445

namespace A392597

/-- `(n+1)/A242603(A132740(A038502(n+1)))` -/
def P4114506392593736445.Spec : Prop :=
  ∀ n, P4114506392593736445.a n = (A392597 (n + 1) : ℚ)

end A392597

/-! ## A392597.P2632664059086160433

`A118541(A392598(n+1))`
-/

namespace A392597.P2632664059086160433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118541 (A392598 (n + 1)).toNat

end

end A392597.P2632664059086160433

namespace A392597

/-- `A118541(A392598(n+1))` -/
def P2632664059086160433.Spec : Prop :=
  ∀ n, P2632664059086160433.a n = A392597 (n + 1)

end A392597

/-! ## A392597.P10931334721812031583

`gcd(A060401(n+1), A071785(n+1))`
-/

namespace A392597.P10931334721812031583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060401 (n + 1)) (A071785 (n + 1))

end

end A392597.P10931334721812031583

namespace A392597

/-- `gcd(A060401(n+1), A071785(n+1))` -/
def P10931334721812031583.Spec : Prop :=
  ∀ n, (P10931334721812031583.a n : ℤ) = A392597 (n + 1)

end A392597

/-! ## A392597.P13199129400998467917

`gcd(A071785(n+1), A154920(n))`
-/

namespace A392597.P13199129400998467917
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071785 (n + 1)) (A154920 n)

end

end A392597.P13199129400998467917

namespace A392597

/-- `gcd(A071785(n+1), A154920(n))` -/
def P13199129400998467917.Spec : Prop :=
  ∀ n, (P13199129400998467917.a n : ℤ) = A392597 (n + 1)

end A392597

/-! ## A392597.P3039106798868832003

`gcd(n+1, ∏[dr(n+1)])`
-/

namespace A392597.P3039106798868832003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A392597.P3039106798868832003

namespace A392597

/-- `gcd(n+1, ∏[dr(n+1)])` -/
def P3039106798868832003.Spec : Prop :=
  ∀ n, (P3039106798868832003.a n : ℤ) = A392597 (n + 1)

end A392597

/-!
# A392598: The largest 11-smooth divisor of n.

The programs for A392598, the canonical program `A392598.P12361947951948516843` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392598 has offset 1).

The definition of A392598 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392598.P12361947951948516843

`A268357(n+1)*A392597(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392598

/-- `A268357(n+1)*A392597(n+1)` -/
def P12361947951948516843.Spec : Prop :=
  ∀ n, P12361947951948516843.a n = A392598 (n + 1)

theorem P12361947951948516843.correct : P12361947951948516843.Spec := by
  intro n
  simp only [A392598, Nat.add_sub_cancel]

end A392598

/-! ## A392598.P15130301957594360498

`lcm(A268357(A004280(n+1)+3), A392597(n+1))`
-/

namespace A392598.P15130301957594360498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A268357 (A004280 (n + 1) + 3).toNat) (A392597 (n + 1))

end

end A392598.P15130301957594360498

namespace A392598

/-- `lcm(A268357(A004280(n+1)+3), A392597(n+1))` -/
def P15130301957594360498.Spec : Prop :=
  ∀ n, (P15130301957594360498.a n : ℤ) = A392598 (n + 1)

end A392598

/-! ## A392598.P11519745302741649526

`gcd(A226086(n+1), A333119(A167614(n+1)))`
-/

namespace A392598.P11519745302741649526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A226086 (n + 1)) (A333119 (A167614 (n + 1)).toNat)

end

end A392598.P11519745302741649526

namespace A392598

/-- `gcd(A226086(n+1), A333119(A167614(n+1)))` -/
def P11519745302741649526.Spec : Prop :=
  ∀ n, (P11519745302741649526.a n : ℤ) = A392598 (n + 1)

end A392598

/-! ## A392598.P11807769329157008316

`gcd(A071786(n+1), A367119(n))`
-/

namespace A392598.P11807769329157008316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071786 (n + 1)) (A367119 n)

end

end A392598.P11807769329157008316

namespace A392598

/-- `gcd(A071786(n+1), A367119(n))` -/
def P11807769329157008316.Spec : Prop :=
  ∀ n, (P11807769329157008316.a n : ℤ) = A392598 (n + 1)

end A392598

/-!
# A392599: a(n) = A276087(n) mod 360, where A276087 is the primorial base exp-function applied twice.

The programs for A392599, the canonical program `A392599.P2829318639345328643` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392599 has offset 0).

The definition of A392599 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276087(n)%360` (program `A392599.P2829318639345328643`, by `A392599.P2829318639345328643.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392599.P2829318639345328643

`A276087(n)%360`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392599

/-- `A276087(n)%360` -/
def P2829318639345328643.Spec : Prop :=
  ∀ n, P2829318639345328643.a n = A392599 n

theorem P2829318639345328643.correct : P2829318639345328643.Spec := by
  intro n
  simp only [A392599]

end A392599

/-! ## A392599.P17332121575829944469

`A276086(A276086(n))%360`
-/

namespace A392599.P17332121575829944469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276086 (A276086 n).toNat) 360

end

end A392599.P17332121575829944469

namespace A392599

/-- `A276086(A276086(n))%360` -/
def P17332121575829944469.Spec : Prop :=
  ∀ n, P17332121575829944469.a n = A392599 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17332121575829944469.correct : P17332121575829944469.Spec := by
  sequence_tactic Tactics.offset_window_closers [A392599] [A392599.P17332121575829944469.a, A392599.P2829318639345328643.a] []

end A392599

/-! ## A392599.P14719419344206670061

`A392596(A276086(n))`
-/

namespace A392599.P14719419344206670061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392596 (A276086 n).toNat

end

end A392599.P14719419344206670061

namespace A392599

/-- `A392596(A276086(n))` -/
def P14719419344206670061.Spec : Prop :=
  ∀ n, P14719419344206670061.a n = A392599 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14719419344206670061.correct : P14719419344206670061.Spec := by
  sequence_tactic Tactics.offset_window_closers [A392599] [A392599.P14719419344206670061.a, A392599.P2829318639345328643.a] []

end A392599

