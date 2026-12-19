import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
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
import Seq.B004.C001
import Seq.B004.C002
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A383700: Coefficient of x^2 in expansion of (x+1) * (x+5) * ... * (x+4*n-3).

The programs for A383700, there is no canonical definition to state claims against.
-/

/-! ## A383700.P15145311996477830391

`A090618(2^∑[n])`
-/

namespace A383700.P15145311996477830391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090618 (2 ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A383700.P15145311996477830391

/-!
# A383701: Coefficient of x^3 in expansion of (x+1) * (x+5) * ... * (x+4*n-3).

The programs for A383701, there is no canonical definition to state claims against.
-/

/-! ## A383701.P1456368523949714723

`A362689(3^A242090(n+1))`
-/

namespace A383701.P1456368523949714723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362689 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A242090 (n + 1) : ℤ))).toNat

end

end A383701.P1456368523949714723

/-! ## A383701.P12237114498284724477

`A268827(A289207(n)^(n+1))`
-/

namespace A383701.P12237114498284724477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268827 (A289207 n ^ (n + 1)).toNat

end

end A383701.P12237114498284724477

/-!
# A383702: Coefficient of x^2 in expansion of (x+3) * (x+7) * ... * (x+4*n-1).

The programs for A383702, there is no canonical definition to state claims against.
-/

/-! ## A383702.P3289131371780736111

`A253638(Δ[n²]^n)`
-/

namespace A383702.P3289131371780736111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253638 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n).toNat

end

end A383702.P3289131371780736111

/-!
# A383703: Coefficient of x^3 in expansion of (x+3) * (x+7) * ... * (x+4*n-1).

The programs for A383703, there is no canonical definition to state claims against.
-/

/-! ## A383703.P996956542283228767

`A057627(A007870(n))`
-/

namespace A383703.P996956542283228767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057627 (A007870 n).toNat

end

end A383703.P996956542283228767

/-! ## A383703.P4985337247960974222

`A366398(A229233(n))`
-/

namespace A383703.P4985337247960974222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366398 (A229233 n).toNat

end

end A383703.P4985337247960974222

/-!
# A383705: Numerator of Dirichlet g.f.: Sum_{n>=1} a(n)/n^s = zeta(s)^(2/3).

The programs for A383705, the canonical program `A383705.P15354307696166593991` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383705 has offset 1).

The definition of A383705 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383705.P15354307696166593991

`∏{e}[n+1, A127974(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383705

/-- `∏{e}[n+1, A127974(#)]` -/
def P15354307696166593991.Spec : Prop :=
  ∀ n, P15354307696166593991.a n = A383705 (n + 1)

theorem P15354307696166593991.correct : P15354307696166593991.Spec := by
  intro n
  simp only [A383705, Nat.add_sub_cancel]

end A383705

/-! ## A383705.P3149459762496776597

`A052421(A318476(n+1)+A069739(n+1))`
-/

namespace A383705.P3149459762496776597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (A318476 (n + 1) + A069739 (n + 1)).toNat

end

end A383705.P3149459762496776597

namespace A383705

/-- `A052421(A318476(n+1)+A069739(n+1))` -/
def P3149459762496776597.Spec : Prop :=
  ∀ n, P3149459762496776597.a n = A383705 (n + 1)

end A383705

/-! ## A383705.P13768720304698440243

`lcm(A267263(A351309(n+1)), A339664(n+1))`
-/

namespace A383705.P13768720304698440243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A267263 (A351309 (n + 1)).toNat) (A339664 (n + 1))

end

end A383705.P13768720304698440243

namespace A383705

/-- `lcm(A267263(A351309(n+1)), A339664(n+1))` -/
def P13768720304698440243.Spec : Prop :=
  ∀ n, (P13768720304698440243.a n : ℤ) = A383705 (n + 1)

end A383705

/-!
# A383706: Number of ways to choose disjoint strict integer partitions, one of each prime index of n.

The programs for A383706, there is no canonical definition to state claims against.
-/

/-! ## A383706.P11323745500377392954

`A384389(n+1)+char[∏{p}[n, #]-1]`
-/

namespace A383706.P11323745500377392954
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A383706.P11323745500377392954

/-! ## A383706.P10331004482201362349

`A384389(n+1)+A008966(n+1)`
-/

namespace A383706.P10331004482201362349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A008966 (n + 1)

end

end A383706.P10331004482201362349

/-! ## A383706.P10574434786400857116

`A384389(n+1)+A008683(n+1)²`
-/

namespace A383706.P10574434786400857116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A008683 (n + 1) ^ 2

end

end A383706.P10574434786400857116

/-! ## A383706.P6635345337910019451

`A384389(n+1)+A010894(∑{e}[n+1, #%#²])`
-/

namespace A383706.P6635345337910019451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A010894 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p % Nat.factorization (f1 n) p ^ 2 + 21)

end

end A383706.P6635345337910019451

/-! ## A383706.P16855862641745988595

`A384389(n+1)+A260669(∏{e}[n+1, -floor(1/#)]+1)`
-/

namespace A383706.P16855862641745988595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A260669 (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1).toNat

end

end A383706.P16855862641745988595

/-! ## A383706.P14489569680407858377

`A384389(n+1)+A279329(A000688(n+1))`
-/

namespace A383706.P14489569680407858377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A279329 (A000688 (n + 1)).toNat

end

end A383706.P14489569680407858377

/-! ## A383706.P5767520350767183642

`A384389(n+1)+A373588(A046951(n+1))`
-/

namespace A383706.P5767520350767183642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A373588 (A046951 (n + 1)).toNat

end

end A383706.P5767520350767183642

/-! ## A383706.P17201962709241534772

`A384389(n+1)+A326168(A078310((n+1)/∏{p}[n+1, #])-1)`
-/

namespace A383706.P17201962709241534772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A326168 (A078310 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat - 1).toNat

end

end A383706.P17201962709241534772

/-! ## A383706.P11347216534754249796

`A384389(n+1)+A326168(A008836(n+1)*A358272(n+1))`
-/

namespace A383706.P11347216534754249796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384389 (n + 1) + A326168 (A008836 (n + 1) * A358272 (n + 1)).toNat

end

end A383706.P11347216534754249796

/-!
# A383707: Heinz numbers of maximally refined strict integer partitions.

The programs for A383707, there is no canonical definition to state claims against.
-/

/-! ## A383707.P16521034343668696258

`record[A007913(A384320(n+1))]`
-/

namespace A383707.P16521034343668696258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A384320 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383707.P16521034343668696258

/-! ## A383707.P12030747485114991538

`filter[A384320(n+1), A000688(#)]`
-/

namespace A383707.P12030747485114991538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000688 (f1 j).toNat = 1) n)

end

end A383707.P12030747485114991538

/-! ## A383707.P490728890643752905

`filter[A384320(n+1), A008966(#)]`
-/

namespace A383707.P490728890643752905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A383707.P490728890643752905

/-! ## A383707.P12750591838488609757

`∩[A384320(n+1), A287483(n)]`
-/

namespace A383707.P12750591838488609757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287483 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383707.P12750591838488609757

/-! ## A383707.P3152056339172093700

`∩[A005117(n+1), A384320(n+1)]`
-/

namespace A383707.P3152056339172093700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383707.P3152056339172093700

/-!
# A383708: Number of integer partitions of n such that it is possible to choose a family of pairwise disjoint strict integer partitions, one of each part.

The programs for A383708, there is no canonical definition to state claims against.
-/

/-! ## A383708.P6834936704664819435

`A384317(n+1)+A179009(n+1)`
-/

namespace A383708.P6834936704664819435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384317 (n + 1) + A179009 (n + 1)

end

end A383708.P6834936704664819435

/-! ## A383708.P15581402583518321878

`A000041(n+1)-A383710(n+1)`
-/

namespace A383708.P15581402583518321878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A383710 (n + 1)

end

end A383708.P15581402583518321878

/-! ## A383708.P8338065514956766785

`A028364(n)-A358769(A363448(n))`
-/

namespace A383708.P8338065514956766785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028364 n - A358769 (A363448 n).toNat

end

end A383708.P8338065514956766785

/-!
# A383709: Number of integer partitions of n with distinct multiplicities (Wilf) and distinct 0-appended differences.

The programs for A383709, there is no canonical definition to state claims against.
-/

/-! ## A383709.P15805113951961642905

`A000120(A196776(n+1)+A001045(n))`
-/

namespace A383709.P15805113951961642905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A196776 (n + 1) + A001045 n).toNat

end

end A383709.P15805113951961642905

/-! ## A383709.P12119034542279872762

`A209281(A002321(n+1)+A000079(n))`
-/

namespace A383709.P12119034542279872762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (A002321 (n + 1) + A000079 n).toNat

end

end A383709.P12119034542279872762

/-! ## A383709.P8703977062356851173

`A122841(n+4)+A007302(A268393(n+1))`
-/

namespace A383709.P8703977062356851173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122841 (n + 4) + A007302 (A268393 (n + 1)).toNat

end

end A383709.P8703977062356851173

/-!
# A383710: Number of integer partitions of n such that it is not possible to choose a family of pairwise disjoint strict integer partitions, one of each part.

The programs for A383710, there is no canonical definition to state claims against.
-/

/-! ## A383710.P6556448204006043773

`A384348(n)-A179009(n)`
-/

namespace A383710.P6556448204006043773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384348 n - A179009 n

end

end A383710.P6556448204006043773

/-! ## A383710.P16263883970044978465

`A367212(n)-A010051(A153649(2*n+1))`
-/

namespace A383710.P16263883970044978465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367212 n - A010051 (A153649 (2 * n + 1)).toNat

end

end A383710.P16263883970044978465

/-!
# A383711: Number of integer partitions of n with no ones such that it is not possible to choose a family of pairwise disjoint strict integer partitions, one of each part.

The programs for A383711, there is no canonical definition to state claims against.
-/

/-! ## A383711.P13527777208378781174

`A002865(n)-A383533(n)`
-/

namespace A383711.P13527777208378781174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n - A383533 n

end

end A383711.P13527777208378781174

/-!
# A383712: Heinz numbers of integer partitions with distinct multiplicities (Wilf) and distinct 0-appended differences.

The programs for A383712, there is no canonical definition to state claims against.
-/

/-! ## A383712.P10210068086694147766

`∩[A230843(1+n), A320340(n+1)]`
-/

namespace A383712.P10210068086694147766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230843 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P10210068086694147766

/-! ## A383712.P1768397895053525536

`filter[A383515(1+n), A212793(#)]`
-/

namespace A383712.P1768397895053525536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A383712.P1768397895053525536

/-! ## A383712.P3888890644015419900

`filter[A383515(n+1), A359471(#)]`
-/

namespace A383712.P3888890644015419900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A383712.P3888890644015419900

/-! ## A383712.P1693304409232212172

`∩[A004709(n+1), A383515(n+1)]`
-/

namespace A383712.P1693304409232212172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P1693304409232212172

/-! ## A383712.P11438827295455914270

`∩[A048107(n+1), A383515(n+1)]`
-/

namespace A383712.P11438827295455914270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P11438827295455914270

/-! ## A383712.P4030846213669170554

`∩[A230843(n+1), A383515(n+1)]`
-/

namespace A383712.P4030846213669170554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P4030846213669170554

/-! ## A383712.P6440974581342296338

`∩[A344742(n+1), A383515(n+1)]`
-/

namespace A383712.P6440974581342296338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P6440974581342296338

/-! ## A383712.P11249658358629232187

`∩[A382063(n+1), A383515(n+1)]`
-/

namespace A383712.P11249658358629232187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P11249658358629232187

/-! ## A383712.P17341412684577090835

`∩[A382065(n+1), A383515(n+1)]`
-/

namespace A383712.P17341412684577090835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383712.P17341412684577090835

/-!
# A383713: Triangle read by rows: T(n,k) is the number of compositions of n with k parts all in standard order.

The programs for A383713, there is no canonical definition to state claims against.
-/

/-! ## A383713.P6441270836483340914

`A097805(n)-A402142(n)`
-/

namespace A383713.P6441270836483340914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n - A402142 n

end

end A383713.P6441270836483340914

/-! ## A383713.P1322750070907528197

`A353495(A048037(n+1))+A047998(n)`
-/

namespace A383713.P1322750070907528197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353495 (A048037 (n + 1)).toNat + A047998 n

end

end A383713.P1322750070907528197

/-!
# A383715: Triangle T(n,k), n >= 0, 0 <= k <= n, read by rows, where T(n,k) = (-1)^floor((k+1)/2) * A099927(n,k).

The programs for A383715, there is no canonical definition to state claims against.
-/

/-! ## A383715.P17363201200345852169

`(-1)^floor((col(n)+1)/2)*A099927(C(row(n)+1, 2)+col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A383715.P17363201200345852169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊(SequenceMachineLib.triCol n + 1 : ℚ) / 2⌋ : ℤ) * (A099927 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A383715.P17363201200345852169

/-! ## A383715.P7902045672020382140

`A087960(col(n))*A099927(n)`
-/

namespace A383715.P7902045672020382140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (SequenceMachineLib.triCol n) * A099927 n

end

end A383715.P7902045672020382140

/-! ## A383715.P2225968681702395117

`A087960(A002262(n))*A099927(n)`
-/

namespace A383715.P2225968681702395117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (A002262 n).toNat * A099927 n

end

end A383715.P2225968681702395117

/-! ## A383715.P16588443700821020523

`A057077(A002260(n+1))*A099927(n)`
-/

namespace A383715.P16588443700821020523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A002260 (n + 1)).toNat * A099927 n

end

end A383715.P16588443700821020523

/-! ## A383715.P15898052004288272750

`A087960(A002262(n))*A203580(A172345(n))`
-/

namespace A383715.P15898052004288272750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (A002262 n).toNat * A203580 (A172345 n).toNat

end

end A383715.P15898052004288272750

/-!
# A383716: a(n) = Sum_{k=0..n} binomial(4*n+1,k) * binomial(4*n-k,n-k).

The programs for A383716, the canonical program `A383716.P9132086991027014098` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383716 has offset 0).

The definition of A383716 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(4*n+1, #)*C(4*n-#, n-#)]` (program `A383716.P9132086991027014098`, by `A383716.P9132086991027014098.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383716.P8538860840029857525

`∑{#}[n, 2^#*C(3*n+#, #)]`
-/

namespace A383716.P8538860840029857525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.choose (3 * n + k) k

end

end A383716.P8538860840029857525

namespace A383716

/-- `∑{#}[n, 2^#*C(3*n+#, #)]` -/
def P8538860840029857525.Spec : Prop :=
  ∀ n, (P8538860840029857525.a n : ℤ) = A383716 n

end A383716

/-! ## A383716.P9132086991027014098

`∑{#}[n, C(4*n+1, #)*C(4*n-#, n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383716

/-- `∑{#}[n, C(4*n+1, #)*C(4*n-#, n-#)]` -/
def P9132086991027014098.Spec : Prop :=
  ∀ n, (P9132086991027014098.a n : ℤ) = A383716 n

theorem P9132086991027014098.correct : P9132086991027014098.Spec := by
  intro n
  simp only [A383716]

end A383716

/-! ## A383716.P17787453737719903101

`A193816(A139276(n))`
-/

namespace A383716.P17787453737719903101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193816 (A139276 n).toNat

end

end A383716.P17787453737719903101

namespace A383716

/-- `A193816(A139276(n))` -/
def P17787453737719903101.Spec : Prop :=
  ∀ n, P17787453737719903101.a n = A383716 n

end A383716

/-! ## A383716.P9780294755018573313

`A193817(A139277(n))`
-/

namespace A383716.P9780294755018573313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193817 (A139277 n).toNat

end

end A383716.P9780294755018573313

namespace A383716

/-- `A193817(A139277(n))` -/
def P9780294755018573313.Spec : Prop :=
  ∀ n, P9780294755018573313.a n = A383716 n

end A383716

/-! ## A383716.P4749080174848678972

`A119258(A194268(n))`
-/

namespace A383716.P4749080174848678972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119258 (A194268 n).toNat

end

end A383716.P4749080174848678972

namespace A383716

/-- `A119258(A194268(n))` -/
def P4749080174848678972.Spec : Prop :=
  ∀ n, P4749080174848678972.a n = A383716 n

end A383716

/-!
# A383717: Dirichlet g.f.: Product_{p prime} (1 + 1/p^(s-1) + 1/p^(2*s-1)).

The programs for A383717, the canonical program `A383717.P17095803882379873230` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383717 has offset 1).

The definition of A383717 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383717.P17095803882379873230

`∏{p}[n+1, #]*∏{e}[1+n, round(1/#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383717

/-- `∏{p}[n+1, #]*∏{e}[1+n, round(1/#)]` -/
def P17095803882379873230.Spec : Prop :=
  ∀ n, P17095803882379873230.a n = A383717 (n + 1)

theorem P17095803882379873230.correct : P17095803882379873230.Spec := by
  intro n
  simp only [A383717, Nat.add_sub_cancel]

end A383717

/-! ## A383717.P13090270128099153784

`lcm(∏{p}[n+1, #], ∏{e}[1+n, round(1/#)])`
-/

namespace A383717.P13090270128099153784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) (∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f2 n) p : ℚ)))

end

end A383717.P13090270128099153784

namespace A383717

/-- `lcm(∏{p}[n+1, #], ∏{e}[1+n, round(1/#)])` -/
def P13090270128099153784.Spec : Prop :=
  ∀ n, (P13090270128099153784.a n : ℤ) = A383717 (n + 1)

end A383717

/-! ## A383717.P1030576396025836389

`abs((∏{e}[n+1, #!]+1)%3-1)*∏{p}[n+1, #]`
-/

namespace A383717.P1030576396025836389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p) + 1) % 3 : ℕ) : ℤ) - 1| * ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ)

end

end A383717.P1030576396025836389

namespace A383717

/-- `abs((∏{e}[n+1, #!]+1)%3-1)*∏{p}[n+1, #]` -/
def P1030576396025836389.Spec : Prop :=
  ∀ n, P1030576396025836389.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P16534989124120180048

`∏{p}[n+1, #]*A212793(n+1)`
-/

namespace A383717.P16534989124120180048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) * A212793 (n + 1)

end

end A383717.P16534989124120180048

namespace A383717

/-- `∏{p}[n+1, #]*A212793(n+1)` -/
def P16534989124120180048.Spec : Prop :=
  ∀ n, P16534989124120180048.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P6245456337171496324

`lcm(∏{p}[n+1, #], A053864(n+1))`
-/

namespace A383717.P6245456337171496324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) (A053864 (n + 1))

end

end A383717.P6245456337171496324

namespace A383717

/-- `lcm(∏{p}[n+1, #], A053864(n+1))` -/
def P6245456337171496324.Spec : Prop :=
  ∀ n, (P6245456337171496324.a n : ℤ) = A383717 (n + 1)

end A383717

/-! ## A383717.P12903477489334639153

`∏{e}[1+n, round(1/#)]*A007947(n+1)`
-/

namespace A383717.P12903477489334639153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ))) * A007947 (n + 1)

end

end A383717.P12903477489334639153

namespace A383717

/-- `∏{e}[1+n, round(1/#)]*A007947(n+1)` -/
def P12903477489334639153.Spec : Prop :=
  ∀ n, P12903477489334639153.a n = A383717 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12903477489334639153.correct : P12903477489334639153.Spec := by
  intro n
  simp only [A383717, Nat.add_sub_cancel, A383717.P12903477489334639153.f1, A383717.P12903477489334639153.a, A383717.P17095803882379873230.f1, A383717.P17095803882379873230.f2, A383717.P17095803882379873230.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A383717

/-! ## A383717.P8718802990438873741

`∏{p}[n+1, #]*A008966((n+1)/∏{p}[n+1, #])`
-/

namespace A383717.P8718802990438873741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) * A008966 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat

end

end A383717.P8718802990438873741

namespace A383717

/-- `∏{p}[n+1, #]*A008966((n+1)/∏{p}[n+1, #])` -/
def P8718802990438873741.Spec : Prop :=
  ∀ n, P8718802990438873741.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P8514491286752659524

`lcm(∏{p}[n+1, -#], A008683((n+1)/∏{p}[n+1, #]))`
-/

namespace A383717.P8514491286752659524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) (A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat)

end

end A383717.P8514491286752659524

namespace A383717

/-- `lcm(∏{p}[n+1, -#], A008683((n+1)/∏{p}[n+1, #]))` -/
def P8514491286752659524.Spec : Prop :=
  ∀ n, (P8514491286752659524.a n : ℤ) = A383717 (n + 1)

end A383717

/-! ## A383717.P11648290595323381896

`abs(A055615(A019554(n+1)))`
-/

namespace A383717.P11648290595323381896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A055615 (A019554 (n + 1)).toNat|

end

end A383717.P11648290595323381896

namespace A383717

/-- `abs(A055615(A019554(n+1)))` -/
def P11648290595323381896.Spec : Prop :=
  ∀ n, P11648290595323381896.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P17065908325090168604

`A007947(n+1)*A212793(n+1)`
-/

namespace A383717.P17065908325090168604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A212793 (n + 1)

end

end A383717.P17065908325090168604

namespace A383717

/-- `A007947(n+1)*A212793(n+1)` -/
def P17065908325090168604.Spec : Prop :=
  ∀ n, P17065908325090168604.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P9110071341295247449

`A015052(n+1)*A212793(n+1)`
-/

namespace A383717.P9110071341295247449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 (n + 1) * A212793 (n + 1)

end

end A383717.P9110071341295247449

namespace A383717

/-- `A015052(n+1)*A212793(n+1)` -/
def P9110071341295247449.Spec : Prop :=
  ∀ n, P9110071341295247449.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P2341035395766980921

`A015053(n+1)*A212793(n+1)`
-/

namespace A383717.P2341035395766980921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015053 (n + 1) * A212793 (n + 1)

end

end A383717.P2341035395766980921

namespace A383717

/-- `A015053(n+1)*A212793(n+1)` -/
def P2341035395766980921.Spec : Prop :=
  ∀ n, P2341035395766980921.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P14411024446634701062

`A019554(n+1)*A212793(n+1)`
-/

namespace A383717.P14411024446634701062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (n + 1) * A212793 (n + 1)

end

end A383717.P14411024446634701062

namespace A383717

/-- `A019554(n+1)*A212793(n+1)` -/
def P14411024446634701062.Spec : Prop :=
  ∀ n, P14411024446634701062.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P13994590027891993180

`A019555(n+1)*A212793(n+1)`
-/

namespace A383717.P13994590027891993180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (n + 1) * A212793 (n + 1)

end

end A383717.P13994590027891993180

namespace A383717

/-- `A019555(n+1)*A212793(n+1)` -/
def P13994590027891993180.Spec : Prop :=
  ∀ n, P13994590027891993180.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P7511635640363806984

`A053166(n+1)*A212793(n+1)`
-/

namespace A383717.P7511635640363806984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053166 (n + 1) * A212793 (n + 1)

end

end A383717.P7511635640363806984

namespace A383717

/-- `A053166(n+1)*A212793(n+1)` -/
def P7511635640363806984.Spec : Prop :=
  ∀ n, P7511635640363806984.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P15402577158842130610

`A056552(n+1)*A212793(n+1)`
-/

namespace A383717.P15402577158842130610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056552 (n + 1) * A212793 (n + 1)

end

end A383717.P15402577158842130610

namespace A383717

/-- `A056552(n+1)*A212793(n+1)` -/
def P15402577158842130610.Spec : Prop :=
  ∀ n, P15402577158842130610.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P4864903043906150488

`A056554(n+1)*A212793(n+1)`
-/

namespace A383717.P4864903043906150488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056554 (n + 1) * A212793 (n + 1)

end

end A383717.P4864903043906150488

namespace A383717

/-- `A056554(n+1)*A212793(n+1)` -/
def P4864903043906150488.Spec : Prop :=
  ∀ n, P4864903043906150488.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P17646378807359912647

`A066069(n+1)*A212793(n+1)`
-/

namespace A383717.P17646378807359912647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066069 (n + 1) * A212793 (n + 1)

end

end A383717.P17646378807359912647

namespace A383717

/-- `A066069(n+1)*A212793(n+1)` -/
def P17646378807359912647.Spec : Prop :=
  ∀ n, P17646378807359912647.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P212936253416515951

`A007913(n+1)*A397238(n+1)`
-/

namespace A383717.P212936253416515951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1) * A397238 (n + 1)

end

end A383717.P212936253416515951

namespace A383717

/-- `A007913(n+1)*A397238(n+1)` -/
def P212936253416515951.Spec : Prop :=
  ∀ n, P212936253416515951.a n = A383717 (n + 1)

end A383717

/-! ## A383717.P10151234796496030762

`A055231(n+1)*A397238(n+1)`
-/

namespace A383717.P10151234796496030762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1) * A397238 (n + 1)

end

end A383717.P10151234796496030762

namespace A383717

/-- `A055231(n+1)*A397238(n+1)` -/
def P10151234796496030762.Spec : Prop :=
  ∀ n, P10151234796496030762.a n = A383717 (n + 1)

end A383717

/-!
# A383718: a(n) is the multinomial coefficient (length of n in binary) choose (the lengths of runs in n's binary expansion).

The programs for A383718, the canonical program `A383718.P12402657679353222347` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383718 has offset 0).

The definition of A383718 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383718.P5984312139462690637

`A124774(xor(n, floor(n/2)))`
-/

namespace A383718.P5984312139462690637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124774 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat

end

end A383718.P5984312139462690637

namespace A383718

/-- `A124774(xor(n, floor(n/2)))` -/
def P5984312139462690637.Spec : Prop :=
  ∀ n, P5984312139462690637.a n = A383718 n

end A383718

/-! ## A383718.P12402657679353222347

`A318762(A382255(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A383718

/-- `A318762(A382255(n))` -/
def P12402657679353222347.Spec : Prop :=
  ∀ n, P12402657679353222347.a n = A383718 n

theorem P12402657679353222347.correct : P12402657679353222347.Spec := by
  intro n
  simp only [A383718]

end A383718

/-! ## A383718.P14270674516976267490

`A321648(A302033(n))`
-/

namespace A383718.P14270674516976267490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321648 (A302033 n).toNat

end

end A383718.P14270674516976267490

namespace A383718

/-- `A321648(A302033(n))` -/
def P14270674516976267490.Spec : Prop :=
  ∀ n, P14270674516976267490.a n = A383718 n

end A383718

/-! ## A383718.P4023660881485299322

`A008480(A163755(n))`
-/

namespace A383718.P4023660881485299322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A163755 n).toNat

end

end A383718.P4023660881485299322

namespace A383718

/-- `A008480(A163755(n))` -/
def P4023660881485299322.Spec : Prop :=
  ∀ n, P4023660881485299322.a n = A383718 n

end A383718

/-! ## A383718.P15336724839604554168

`A326307(A068325(n))`
-/

namespace A383718.P15336724839604554168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326307 (A068325 n).toNat

end

end A383718.P15336724839604554168

namespace A383718

/-- `A326307(A068325(n))` -/
def P15336724839604554168.Spec : Prop :=
  ∀ n, P15336724839604554168.a n = A383718 n

end A383718

/-!
# A383719: a(n) = Pell(n) * Pell(n-1) * Pell(n-2) * Pell(n-3) * Pell(n-4) / 3480.

The programs for A383719, there is no canonical definition to state claims against.
-/

/-! ## A383719.P746802529719864640

`A099927(eq[5, A002262(n)])`
-/

namespace A383719.P746802529719864640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099927 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A383719.P746802529719864640

/-! ## A383719.P12022567541076997921

`A099927(A055999(n+3))`
-/

namespace A383719.P12022567541076997921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099927 (A055999 (n + 3)).toNat

end

end A383719.P12022567541076997921

/-!
# A383720: a(0)=3, a(1)=5, a(2)=35; a(n) = 5*a(n-1) + 5*a(n-2) - a(n-3) for n > 2.

The programs for A383720, the canonical program `A383720.P15612201894768213120` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383720 has offset 0).

The definition of A383720 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)+5*a(n-2)-a(n-3)` (program `A383720.P15612201894768213120`, by `A383720.P15612201894768213120.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383720.P10682147501427110397

`ogf((3-10x-5x^2)/(1-5x-5x^2+x^3))`
-/

namespace A383720.P10682147501427110397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10, -5] [1, -5, -5, 1] n

end

end A383720.P10682147501427110397

namespace A383720

/-- `ogf((3-10x-5x^2)/(1-5x-5x^2+x^3))` -/
def P10682147501427110397.Spec : Prop :=
  ∀ n, P10682147501427110397.a n = A383720 n

/-- Found by the tactic `generating_function`. -/
theorem P10682147501427110397.correct : P10682147501427110397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383720, Nat.add_sub_cancel, A383720.P10682147501427110397.a, A383720.P15612201894768213120.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A383720

/-! ## A383720.P15612201894768213120

`5*a(n-1)+5*a(n-2)-a(n-3)` with `a(0)=3, a(1)=5, a(2)=35`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383720

/-- `5*a(n-1)+5*a(n-2)-a(n-3)` -/
def P15612201894768213120.Spec : Prop :=
  ∀ n, P15612201894768213120.a n = A383720 n

theorem P15612201894768213120.correct : P15612201894768213120.Spec := by
  intro n
  simp only [A383720]

end A383720

/-! ## A383720.P8773439614992552000

`A003499(n)+(-1)^n`
-/

namespace A383720.P8773439614992552000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 n + (-1) ^ n

end

end A383720.P8773439614992552000

namespace A383720

/-- `A003499(n)+(-1)^n` -/
def P8773439614992552000.Spec : Prop :=
  ∀ n, P8773439614992552000.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8773439614992552000.correct : P8773439614992552000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P8773439614992552000.a, A383720.P15612201894768213120.a] [A003499, A003499.P14975825228902094244.a]

end A383720

/-! ## A383720.P15872501136830977534

`A002203(n)²-(-1)^n`
-/

namespace A383720.P15872501136830977534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n ^ 2 - (-1) ^ n

end

end A383720.P15872501136830977534

namespace A383720

/-- `A002203(n)²-(-1)^n` -/
def P15872501136830977534.Spec : Prop :=
  ∀ n, P15872501136830977534.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15872501136830977534.correct : P15872501136830977534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P15872501136830977534.a, A383720.P15612201894768213120.a] [A002203, A002203.P17775519618444720850.a]

end A383720

/-! ## A383720.P18263681340947511310

`(-1)^n+2*A001541(n)`
-/

namespace A383720.P18263681340947511310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + 2 * A001541 n

end

end A383720.P18263681340947511310

namespace A383720

/-- `(-1)^n+2*A001541(n)` -/
def P18263681340947511310.Spec : Prop :=
  ∀ n, P18263681340947511310.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18263681340947511310.correct : P18263681340947511310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P18263681340947511310.a, A383720.P15612201894768213120.a] [A001541, A001541.P3730671586373433410.a]

end A383720

/-! ## A383720.P2675336736812315521

`A002203(2*n)+(-1)^n`
-/

namespace A383720.P2675336736812315521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (2 * n) + (-1) ^ n

end

end A383720.P2675336736812315521

namespace A383720

/-- `A002203(2*n)+(-1)^n` -/
def P2675336736812315521.Spec : Prop :=
  ∀ n, P2675336736812315521.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2675336736812315521.correct : P2675336736812315521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P2675336736812315521.a, A383720.P15612201894768213120.a] [A002203, A002203.P17775519618444720850.a]

end A383720

/-! ## A383720.P2002428514393026171

`or(A051927(2*n)-2, gcd(2, n))`
-/

namespace A383720.P2002428514393026171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A051927 (2 * n) - 2) (Nat.gcd 2 n : ℤ)

end

end A383720.P2002428514393026171

namespace A383720

/-- `or(A051927(2*n)-2, gcd(2, n))` -/
def P2002428514393026171.Spec : Prop :=
  ∀ n, P2002428514393026171.a n = A383720 n

end A383720

/-! ## A383720.P2414753580767075676

`A009001(2*(n+1))+∑{#}[n, C(n, #)*2^((n-#)/2)*(1+(-1)^(n-#))]²`
-/

namespace A383720.P2414753580767075676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A009001 (2 * (n + 1)) : ℝ) + (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ (((n : ℤ) - (k : ℤ) : ℚ) / 2 : ℝ) * (1 + (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) : ℝ)) ^ 2

end

end A383720.P2414753580767075676

namespace A383720

/-- `A009001(2*(n+1))+∑{#}[n, C(n, #)*2^((n-#)/2)*(1+(-1)^(n-#))]²` -/
def P2414753580767075676.Spec : Prop :=
  ∀ n, P2414753580767075676.a n = (A383720 n : ℝ)

end A383720

/-! ## A383720.P10494974476626687988

`A033999(n)+A002203(2*n)`
-/

namespace A383720.P10494974476626687988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A002203 (2 * n)

end

end A383720.P10494974476626687988

namespace A383720

/-- `A033999(n)+A002203(2*n)` -/
def P10494974476626687988.Spec : Prop :=
  ∀ n, P10494974476626687988.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10494974476626687988.correct : P10494974476626687988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P10494974476626687988.a, A383720.P15612201894768213120.a] [A002203, A002203.P17775519618444720850.a, A033999, A033999.P17703899380244199787.a]

end A383720

/-! ## A383720.P5102914185110343860

`A100047(5*n+1)+A003499(n)`
-/

namespace A383720.P5102914185110343860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100047 (5 * n + 1) + A003499 n

end

end A383720.P5102914185110343860

namespace A383720

/-- `A100047(5*n+1)+A003499(n)` -/
def P5102914185110343860.Spec : Prop :=
  ∀ n, P5102914185110343860.a n = A383720 n

end A383720

/-! ## A383720.P7330002421505233656

`A353455(A000040(n+1))+A003499(n)`
-/

namespace A383720.P7330002421505233656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353455 (A000040 (n + 1)).toNat + A003499 n

end

end A383720.P7330002421505233656

namespace A383720

/-- `A353455(A000040(n+1))+A003499(n)` -/
def P7330002421505233656.Spec : Prop :=
  ∀ n, P7330002421505233656.a n = A383720 n

end A383720

/-! ## A383720.P10389699762378558959

`A090390(n)+A090390(n)+A001541(n)`
-/

namespace A383720.P10389699762378558959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090390 n + (A090390 n + A001541 n)

end

end A383720.P10389699762378558959

namespace A383720

/-- `A090390(n)+A090390(n)+A001541(n)` -/
def P10389699762378558959.Spec : Prop :=
  ∀ n, P10389699762378558959.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10389699762378558959.correct : P10389699762378558959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P10389699762378558959.a, A383720.P15612201894768213120.a] [A001541, A001541.P3730671586373433410.a, A090390, A090390.P4279728042905661139.a]

end A383720

/-! ## A383720.P11564913732096993305

`A182143(n)+A002203(n)*A100227(n)`
-/

namespace A383720.P11564913732096993305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182143 n + A002203 n * A100227 n

end

end A383720.P11564913732096993305

namespace A383720

/-- `A182143(n)+A002203(n)*A100227(n)` -/
def P11564913732096993305.Spec : Prop :=
  ∀ n, P11564913732096993305.a n = A383720 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11564913732096993305.correct : P11564913732096993305.Spec := by
  sequence_tactic Tactics.window7_closers_references [A383720] [A383720.P11564913732096993305.a, A383720.P15612201894768213120.a] [A002203, A002203.P17775519618444720850.a, A100227, A100227.P4741395309030612941.a, A182143, A182143.P1600622321874521385.a]

end A383720

/-! ## A383720.P3969034094166325028

`A000129(n+1)*A135532(n+1)-A276598(n+1)`
-/

namespace A383720.P3969034094166325028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) * A135532 (n + 1) - A276598 (n + 1)

end

end A383720.P3969034094166325028

namespace A383720

/-- `A000129(n+1)*A135532(n+1)-A276598(n+1)` -/
def P3969034094166325028.Spec : Prop :=
  ∀ n, P3969034094166325028.a n = A383720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3969034094166325028.correct : P3969034094166325028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383720] [A383720.P3969034094166325028.a, A383720.P15612201894768213120.a] [A000129, A000129.P3563729298025900801.a, A135532, A135532.P12657360719891866015.a, A276598, A276598.P9748517533787666142.a]

end A383720

/-!
# A383721: a(n) is the number of distinct rectangles with integer area that can be inscribed in a cube with edge length 4*n, as shown in the linked figure "Cube with inscribed rectangle".

The programs for A383721, there is no canonical definition to state claims against.
-/

/-! ## A383721.P10698593272912444517

`A244964(A296857(n+1))`
-/

namespace A383721.P10698593272912444517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244964 (A296857 (n + 1)).toNat

end

end A383721.P10698593272912444517

/-! ## A383721.P10601769373758755639

`A351112(n+1)+A116178(A005043(n))`
-/

namespace A383721.P10601769373758755639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351112 (n + 1) + A116178 (A005043 n).toNat

end

end A383721.P10601769373758755639

/-! ## A383721.P7880017060569669425

`A301989(2*(n+1))+A056832(A000079(n))`
-/

namespace A383721.P7880017060569669425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301989 (2 * (n + 1)) + A056832 (A000079 n).toNat

end

end A383721.P7880017060569669425

/-! ## A383721.P15423632977393889934

`A091090(A004798(n+1)+A000225(n))`
-/

namespace A383721.P15423632977393889934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A004798 (n + 1) + A000225 n).toNat

end

end A383721.P15423632977393889934

/-! ## A383721.P4500489901047573894

`A372720(n+1)+A010060(A005207(n))`
-/

namespace A383721.P4500489901047573894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372720 (n + 1) + A010060 (A005207 n).toNat

end

end A383721.P4500489901047573894

/-!
# A383722: a(n) = A378762(A382679(n)).

The programs for A383722, there is no canonical definition to state claims against.
-/

/-! ## A383722.P9687035618087596823

`A381968(A056023(1+n))`
-/

namespace A383722.P9687035618087596823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A056023 (1 + n)).toNat

end

end A383722.P9687035618087596823

/-! ## A383722.P1202027097038968545

`A056023(A382499(1+n))`
-/

namespace A383722.P1202027097038968545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A382499 (1 + n)).toNat

end

end A383722.P1202027097038968545

/-! ## A383722.P18294276067923543010

`A376214(A383419(n+1))`
-/

namespace A383722.P18294276067923543010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A383419 (n + 1)).toNat

end

end A383722.P18294276067923543010

/-! ## A383722.P17871815455021338672

`A383590(A376214(n+1))`
-/

namespace A383722.P17871815455021338672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A376214 (n + 1)).toNat

end

end A383722.P17871815455021338672

/-! ## A383722.P4275468647875275106

`A382680(A378762(n+1))`
-/

namespace A383722.P4275468647875275106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382680 (A378762 (n + 1)).toNat

end

end A383722.P4275468647875275106

/-! ## A383722.P5205787514729570775

`A383419(A380817(n+1))`
-/

namespace A383722.P5205787514729570775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A380817 (n + 1)).toNat

end

end A383722.P5205787514729570775

/-! ## A383722.P5821017546631598133

`A380817(A383590(n+1))`
-/

namespace A383722.P5821017546631598133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A383590 (n + 1)).toNat

end

end A383722.P5821017546631598133

/-! ## A383722.P13070683837779422547

`A383724(A381662(n+1))`
-/

namespace A383722.P13070683837779422547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (A381662 (n + 1)).toNat

end

end A383722.P13070683837779422547

/-! ## A383722.P3465218364851729076

`A383723(A381968(n+1))`
-/

namespace A383722.P3465218364851729076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A381968 (n + 1)).toNat

end

end A383722.P3465218364851729076

/-! ## A383722.P463965125672516276

`A382499(A383723(n+1))`
-/

namespace A383722.P463965125672516276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A383723 (n + 1)).toNat

end

end A383722.P463965125672516276

/-! ## A383722.P9246080342936687063

`A383589(A382679(n+1))`
-/

namespace A383722.P9246080342936687063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A382679 (n + 1)).toNat

end

end A383722.P9246080342936687063

/-! ## A383722.P3038485179494539306

`A378684(A378200(A382680(n+1)))`
-/

namespace A383722.P3038485179494539306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A378200 (A382680 (n + 1)).toNat).toNat

end

end A383722.P3038485179494539306

/-! ## A383722.P14561255886543796541

`A379343(A381968(A378705(n+1)))`
-/

namespace A383722.P14561255886543796541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A381968 (A378705 (n + 1)).toNat).toNat

end

end A383722.P14561255886543796541

/-! ## A383722.P13862955597032206303

`A379342(A382680(A378200(n+1)))`
-/

namespace A383722.P13862955597032206303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A382680 (A378200 (n + 1)).toNat).toNat

end

end A383722.P13862955597032206303

/-! ## A383722.P2257787523301695125

`A378200(A381968(A380245(n+1)))`
-/

namespace A383722.P2257787523301695125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (A381968 (A380245 (n + 1)).toNat).toNat

end

end A383722.P2257787523301695125

/-! ## A383722.P6414111944988590306

`A380245(A378705(A382499(n+1)))`
-/

namespace A383722.P6414111944988590306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (A378705 (A382499 (n + 1)).toNat).toNat

end

end A383722.P6414111944988590306

/-! ## A383722.P9524989397059740144

`A382679(n+1)+A056023(n+1)-A376214(n+1)`
-/

namespace A383722.P9524989397059740144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (n + 1) + A056023 (n + 1) - A376214 (n + 1)

end

end A383722.P9524989397059740144

/-! ## A383722.P3560350053401670195

`A383590(n+1)+A056023(n+1)-A383589(n+1)`
-/

namespace A383722.P3560350053401670195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (n + 1) + A056023 (n + 1) - A383589 (n + 1)

end

end A383722.P3560350053401670195

/-! ## A383722.P12622300549441941986

`A382499(n+1)+A378762(n+1)-A376214(n+1)`
-/

namespace A383722.P12622300549441941986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (n + 1) + A378762 (n + 1) - A376214 (n + 1)

end

end A383722.P12622300549441941986

/-! ## A383722.P6354575935222962892

`A380815(A382680(A056023(A380815(n+1))))`
-/

namespace A383722.P6354575935222962892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380815 (A382680 (A056023 (A380815 (n + 1)).toNat).toNat).toNat

end

end A383722.P6354575935222962892

/-!
# A383723: a(n) = A378762(A376214(n)).

The programs for A383723, the canonical program `A383723.P9683757287897343383` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383723 has offset 1).

The definition of A383723 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A376214, A378762, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A383723.P9683757287897343383

`A378762(A376214(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A383723

/-- `A378762(A376214(n+1))` -/
def P9683757287897343383.Spec : Prop :=
  ∀ n, P9683757287897343383.a n = A383723 (n + 1)

theorem P9683757287897343383.correct : P9683757287897343383.Spec := by
  intro n
  simp only [A383723, Nat.add_sub_cancel]

end A383723

/-! ## A383723.P9525317235608580576

`A381662(A056023(1+n))`
-/

namespace A383723.P9525317235608580576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381662 (A056023 (1 + n)).toNat

end

end A383723.P9525317235608580576

namespace A383723

/-- `A381662(A056023(1+n))` -/
def P9525317235608580576.Spec : Prop :=
  ∀ n, P9525317235608580576.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P1691651091621070992

`A378200(A379343(1+n))`
-/

namespace A383723.P1691651091621070992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (A379343 (1 + n)).toNat

end

end A383723.P1691651091621070992

namespace A383723

/-- `A378200(A379343(1+n))` -/
def P1691651091621070992.Spec : Prop :=
  ∀ n, P1691651091621070992.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P8065466907590409230

`A380200(A378705(n+1))`
-/

namespace A383723.P8065466907590409230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380200 (A378705 (n + 1)).toNat

end

end A383723.P8065466907590409230

namespace A383723

/-- `A380200(A378705(n+1))` -/
def P8065466907590409230.Spec : Prop :=
  ∀ n, P8065466907590409230.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P11843625108511219083

`A378705(A380245(n+1))`
-/

namespace A383723.P11843625108511219083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378705 (A380245 (n + 1)).toNat

end

end A383723.P11843625108511219083

namespace A383723

/-- `A378705(A380245(n+1))` -/
def P11843625108511219083.Spec : Prop :=
  ∀ n, P11843625108511219083.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P8898711361633905017

`A381664(A378200(n+1))`
-/

namespace A383723.P8898711361633905017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381664 (A378200 (n + 1)).toNat

end

end A383723.P8898711361633905017

namespace A383723

/-- `A381664(A378200(n+1))` -/
def P8898711361633905017.Spec : Prop :=
  ∀ n, P8898711361633905017.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P13926936675673122624

`A383589(A380817(n+1))`
-/

namespace A383723.P13926936675673122624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A380817 (n + 1)).toNat

end

end A383723.P13926936675673122624

namespace A383723

/-- `A383589(A380817(n+1))` -/
def P13926936675673122624.Spec : Prop :=
  ∀ n, P13926936675673122624.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P15713819255708665106

`A381968(A383722(n+1))`
-/

namespace A383723.P15713819255708665106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A383722 (n + 1)).toNat

end

end A383723.P15713819255708665106

namespace A383723

/-- `A381968(A383722(n+1))` -/
def P15713819255708665106.Spec : Prop :=
  ∀ n, P15713819255708665106.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P3994168241914173323

`A383724(A381968(n+1))`
-/

namespace A383723.P3994168241914173323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (A381968 (n + 1)).toNat

end

end A383723.P3994168241914173323

namespace A383723

/-- `A383724(A381968(n+1))` -/
def P3994168241914173323.Spec : Prop :=
  ∀ n, P3994168241914173323.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P10893137572323103238

`A382679(A383419(n+1))`
-/

namespace A383723.P10893137572323103238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (A383419 (n + 1)).toNat

end

end A383723.P10893137572323103238

namespace A383723

/-- `A382679(A383419(n+1))` -/
def P10893137572323103238.Spec : Prop :=
  ∀ n, P10893137572323103238.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P15044437721688070479

`A383419(A382680(n+1))`
-/

namespace A383723.P15044437721688070479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A382680 (n + 1)).toNat

end

end A383723.P15044437721688070479

namespace A383723

/-- `A383419(A382680(n+1))` -/
def P15044437721688070479.Spec : Prop :=
  ∀ n, P15044437721688070479.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P7478320853877252411

`A383722(A382499(n+1))`
-/

namespace A383723.P7478320853877252411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A382499 (n + 1)).toNat

end

end A383723.P7478320853877252411

namespace A383723

/-- `A383722(A382499(n+1))` -/
def P7478320853877252411.Spec : Prop :=
  ∀ n, P7478320853877252411.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P1104337892591026029

`A382499(A383724(n+1))`
-/

namespace A383723.P1104337892591026029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A383724 (n + 1)).toNat

end

end A383723.P1104337892591026029

namespace A383723

/-- `A382499(A383724(n+1))` -/
def P1104337892591026029.Spec : Prop :=
  ∀ n, P1104337892591026029.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P11389924655887828421

`A383590(A382679(n+1))`
-/

namespace A383723.P11389924655887828421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A382679 (n + 1)).toNat

end

end A383723.P11389924655887828421

namespace A383723

/-- `A383590(A382679(n+1))` -/
def P11389924655887828421.Spec : Prop :=
  ∀ n, P11389924655887828421.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P18034896756531673905

`A382680(A383590(n+1))`
-/

namespace A383723.P18034896756531673905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382680 (A383590 (n + 1)).toNat

end

end A383723.P18034896756531673905

namespace A383723

/-- `A382680(A383590(n+1))` -/
def P18034896756531673905.Spec : Prop :=
  ∀ n, P18034896756531673905.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P7511611452215451297

`A380245(A056023(A378684(n+1)))`
-/

namespace A383723.P7511611452215451297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (A056023 (A378684 (n + 1)).toNat).toNat

end

end A383723.P7511611452215451297

namespace A383723

/-- `A380245(A056023(A378684(n+1)))` -/
def P7511611452215451297.Spec : Prop :=
  ∀ n, P7511611452215451297.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P9488922139772784687

`A379342(A379343(A378762(n+1)))`
-/

namespace A383723.P9488922139772784687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A379343 (A378762 (n + 1)).toNat).toNat

end

end A383723.P9488922139772784687

namespace A383723

/-- `A379342(A379343(A378762(n+1)))` -/
def P9488922139772784687.Spec : Prop :=
  ∀ n, P9488922139772784687.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P8690946469942882996

`A379343(A378762(A380815(n+1)))`
-/

namespace A383723.P8690946469942882996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A378762 (A380815 (n + 1)).toNat).toNat

end

end A383723.P8690946469942882996

namespace A383723

/-- `A379343(A378762(A380815(n+1)))` -/
def P8690946469942882996.Spec : Prop :=
  ∀ n, P8690946469942882996.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P1618074515674088052

`A380817(A378762(A381662(n+1)))`
-/

namespace A383723.P1618074515674088052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A378762 (A381662 (n + 1)).toNat).toNat

end

end A383723.P1618074515674088052

namespace A383723

/-- `A380817(A378762(A381662(n+1)))` -/
def P1618074515674088052.Spec : Prop :=
  ∀ n, P1618074515674088052.a n = A383723 (n + 1)

end A383723

/-! ## A383723.P842408633730000299

`A378684(A383589(A380200(n+1)))`
-/

namespace A383723.P842408633730000299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A383589 (A380200 (n + 1)).toNat).toNat

end

end A383723.P842408633730000299

namespace A383723

/-- `A378684(A383589(A380200(n+1)))` -/
def P842408633730000299.Spec : Prop :=
  ∀ n, P842408633730000299.a n = A383723 (n + 1)

end A383723

/-!
# A383724: a(n) = A378762(A382680(n)).

The programs for A383724, there is no canonical definition to state claims against.
-/

/-! ## A383724.P1576248113626547022

`A056023(A381968(1+n))`
-/

namespace A383724.P1576248113626547022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A381968 (1 + n)).toNat

end

end A383724.P1576248113626547022

/-! ## A383724.P8496579506328850980

`A382499(A056023(n+1))`
-/

namespace A383724.P8496579506328850980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A056023 (n + 1)).toNat

end

end A383724.P8496579506328850980

/-! ## A383724.P1963448092839370927

`A383419(A376214(n+1))`
-/

namespace A383724.P1963448092839370927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A376214 (n + 1)).toNat

end

end A383724.P1963448092839370927

/-! ## A383724.P5943977416297399237

`A376214(A383590(n+1))`
-/

namespace A383724.P5943977416297399237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A383590 (n + 1)).toNat

end

end A383724.P5943977416297399237

/-! ## A383724.P2682976713173414920

`A382679(A378762(n+1))`
-/

namespace A383724.P2682976713173414920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (A378762 (n + 1)).toNat

end

end A383724.P2682976713173414920

/-! ## A383724.P487957758163663956

`A380817(A383419(n+1))`
-/

namespace A383724.P487957758163663956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A383419 (n + 1)).toNat

end

end A383724.P487957758163663956

/-! ## A383724.P12160362926043730319

`A383590(A380817(n+1))`
-/

namespace A383724.P12160362926043730319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A380817 (n + 1)).toNat

end

end A383724.P12160362926043730319

/-! ## A383724.P12828489642520447232

`A383722(A381662(n+1))`
-/

namespace A383724.P12828489642520447232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A381662 (n + 1)).toNat

end

end A383724.P12828489642520447232

/-! ## A383724.P13100561292436378817

`A381968(A383723(n+1))`
-/

namespace A383724.P13100561292436378817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A383723 (n + 1)).toNat

end

end A383724.P13100561292436378817

/-! ## A383724.P453920842926077362

`A383723(A382499(n+1))`
-/

namespace A383724.P453920842926077362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A382499 (n + 1)).toNat

end

end A383724.P453920842926077362

/-! ## A383724.P5775407123706088331

`A383589(A382680(n+1))`
-/

namespace A383724.P5775407123706088331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A382680 (n + 1)).toNat

end

end A383724.P5775407123706088331

/-! ## A383724.P15750773426048239564

`A379342(A382499(A378200(n+1)))`
-/

namespace A383724.P15750773426048239564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A382499 (A378200 (n + 1)).toNat).toNat

end

end A383724.P15750773426048239564

/-! ## A383724.P477283232989216819

`A378705(A382499(A379343(n+1)))`
-/

namespace A383724.P477283232989216819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378705 (A382499 (A379343 (n + 1)).toNat).toNat

end

end A383724.P477283232989216819

/-! ## A383724.P3448910758079821848

`A379343(A382680(A378705(n+1)))`
-/

namespace A383724.P3448910758079821848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A382680 (A378705 (n + 1)).toNat).toNat

end

end A383724.P3448910758079821848

/-! ## A383724.P13375748082641609434

`A378684(A383419(A378684(n+1)))`
-/

namespace A383724.P13375748082641609434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A383419 (A378684 (n + 1)).toNat).toNat

end

end A383724.P13375748082641609434

/-! ## A383724.P2856662920009126199

`A378200(A381968(A380815(n+1)))`
-/

namespace A383724.P2856662920009126199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (A381968 (A380815 (n + 1)).toNat).toNat

end

end A383724.P2856662920009126199

/-! ## A383724.P6805941191721904338

`A380815(A383722(A379342(n+1)))`
-/

namespace A383724.P6805941191721904338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380815 (A383722 (A379342 (n + 1)).toNat).toNat

end

end A383724.P6805941191721904338

/-! ## A383724.P16898962446325751655

`A380245(A383590(A380245(n+1)))`
-/

namespace A383724.P16898962446325751655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (A383590 (A380245 (n + 1)).toNat).toNat

end

end A383724.P16898962446325751655

/-! ## A383724.P4972469565066501945

`A381663(A383722(A381664(n+1)))`
-/

namespace A383724.P4972469565066501945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381663 (A383722 (A381664 (n + 1)).toNat).toNat

end

end A383724.P4972469565066501945

/-! ## A383724.P17248474608888937434

`A383590(n+1)+A056023(n+1)-A378762(n+1)`
-/

namespace A383724.P17248474608888937434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (n + 1) + A056023 (n + 1) - A378762 (n + 1)

end

end A383724.P17248474608888937434

/-!
# A383725: a(n) is the least number k such that omega(k) = n and the largest prime factor of k equals the sum of its remaining prime factors, where omega(k) = A001221(k).

The programs for A383725, there is no canonical definition to state claims against.
-/

/-! ## A383725.P13853696885159489475

`A383726(∑[n]+3)`
-/

namespace A383725.P13853696885159489475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383726 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A383725.P13853696885159489475

/-!
# A383728: Numbers k such that omega(k) = 4 and the largest prime factor of k equals the sum of its remaining distinct prime factors, where omega(k) = A001221(k).

The programs for A383728, there is no canonical definition to state claims against.
-/

/-! ## A383728.P1975099899504435406

`filter[A382469(n+1), A353638(#)]`
-/

namespace A383728.P1975099899504435406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382469 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat = 1) n)

end

end A383728.P1975099899504435406

/-! ## A383728.P3380988293210077815

`filter[A071140(n+1), A353675(#)]`
-/

namespace A383728.P3380988293210077815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353675 (f1 j).toNat = 1) n)

end

end A383728.P3380988293210077815

/-! ## A383728.P800271783671051879

`filter[A382469(n+1), A324908(#)]`
-/

namespace A383728.P800271783671051879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382469 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A383728.P800271783671051879

/-! ## A383728.P11678671235555520322

`filter[A382469(n+1), A353675(#)]`
-/

namespace A383728.P11678671235555520322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382469 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353675 (f1 j).toNat = 1) n)

end

end A383728.P11678671235555520322

/-!
# A383729: Numbers k such that omega(k) = 5 and the largest prime factor of k equals the sum of its remaining distinct prime factors, where omega(k) = A001221(k).

The programs for A383729, there is no canonical definition to state claims against.
-/

/-! ## A383729.P1169262234847298303

`∩[A051270(n+1), A382469(n+1)]`
-/

namespace A383729.P1169262234847298303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051270 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382469 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383729.P1169262234847298303

/-!
# A383731: Number of hexagonal n-element polyominoes whose graph is a nonextensible path.

The programs for A383731, there is no canonical definition to state claims against.
-/

/-! ## A383731.P9954820528119074282

`A342119(A358907(n+1))`
-/

namespace A383731.P9954820528119074282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342119 (A358907 (n + 1)).toNat

end

end A383731.P9954820528119074282

/-!
# A383733: Number of proper 3-colorings of the generalized chorded cycle graph C_n^{(3)}.

The programs for A383733, there is no canonical definition to state claims against.
-/

/-! ## A383733.P10058008529174605152

`lcm(A236146(A004767(n+3)), A268716(3*n+4))`
-/

namespace A383733.P10058008529174605152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A236146 (A004767 (n + 3)).toNat) (A268716 (3 * n + 4))

end

end A383733.P10058008529174605152

/-!
# A383734: Numbers k such that 2+k and 2*k are squares.

The programs for A383734, the canonical program `A383734.P9758797150290240358` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383734 has offset 1).

The definition of A383734 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383734.P10291050399492340597

`ogf((2+28x+2x^2)/(1-35x+35x^2-x^3))`
-/

namespace A383734.P10291050399492340597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 28, 2] [1, -35, 35, -1] n

end

end A383734.P10291050399492340597

namespace A383734

/-- `ogf((2+28x+2x^2)/(1-35x+35x^2-x^3))` -/
def P10291050399492340597.Spec : Prop :=
  ∀ n, P10291050399492340597.a n = A383734 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10291050399492340597.correct : P10291050399492340597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383734, Nat.add_sub_cancel, A383734.P10291050399492340597.a, A383734.P9758797150290240358.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A383734

/-! ## A383734.P9758797150290240358

`34*a(n-1)-a(n-2)+32` with `a(0)=2, a(1)=98`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383734

/-- `34*a(n-1)-a(n-2)+32` -/
def P9758797150290240358.Spec : Prop :=
  ∀ n, P9758797150290240358.a n = A383734 (n + 1)

theorem P9758797150290240358.correct : P9758797150290240358.Spec := by
  intro n
  simp only [A383734, Nat.add_sub_cancel]

end A383734

/-! ## A383734.P3199908872725510877

`2*A002315(n)²`
-/

namespace A383734.P3199908872725510877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002315 n ^ 2

end

end A383734.P3199908872725510877

namespace A383734

/-- `2*A002315(n)²` -/
def P3199908872725510877.Spec : Prop :=
  ∀ n, P3199908872725510877.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3199908872725510877.correct : P3199908872725510877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P3199908872725510877.a, A383734.P9758797150290240358.a] [A002315, A002315.P5084403563182278193.a]

end A383734

/-! ## A383734.P16823014190970129734

`A075870(n+1)²-2`
-/

namespace A383734.P16823014190970129734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075870 (n + 1) ^ 2 - 2

end

end A383734.P16823014190970129734

namespace A383734

/-- `A075870(n+1)²-2` -/
def P16823014190970129734.Spec : Prop :=
  ∀ n, P16823014190970129734.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16823014190970129734.correct : P16823014190970129734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P16823014190970129734.a, A383734.P9758797150290240358.a] [A075870, A075870.P348426227771511766.a]

end A383734

/-! ## A383734.P9862517033228081710

`2*sqrt(2)*sinh(n*log(17+12*sqrt(2)))+3*cosh(n*log(17+12*sqrt(2)))-1`
-/

namespace A383734.P9862517033228081710
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (2 : ℝ) * Real.sinh ((n : ℝ) * Real.log (17 + 12 * Real.sqrt (2 : ℝ))) + 3 * Real.cosh ((n : ℝ) * Real.log (17 + 12 * Real.sqrt (2 : ℝ))) - 1

end

end A383734.P9862517033228081710

namespace A383734

/-- `2*sqrt(2)*sinh(n*log(17+12*sqrt(2)))+3*cosh(n*log(17+12*sqrt(2)))-1` -/
def P9862517033228081710.Spec : Prop :=
  ∀ n, P9862517033228081710.a n = (A383734 (n + 1) : ℝ)

end A383734

/-! ## A383734.P7769529522434780333

`A379508(n)+1`
-/

namespace A383734.P7769529522434780333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379508 n + 1

end

end A383734.P7769529522434780333

namespace A383734

/-- `A379508(n)+1` -/
def P7769529522434780333.Spec : Prop :=
  ∀ n, P7769529522434780333.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7769529522434780333.correct : P7769529522434780333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P7769529522434780333.a, A383734.P9758797150290240358.a] [A379508, A379508.P17211813283351291404.a, A362545, A362545.P6428571546983445576.a, A377726, A377726.P10665330491965238398.a, A002315, A002315.P5084403563182278193.a]

end A383734

/-! ## A383734.P4430102221160547131

`2*A008843(n)`
-/

namespace A383734.P4430102221160547131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008843 n

end

end A383734.P4430102221160547131

namespace A383734

/-- `2*A008843(n)` -/
def P4430102221160547131.Spec : Prop :=
  ∀ n, P4430102221160547131.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4430102221160547131.correct : P4430102221160547131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P4430102221160547131.a, A383734.P9758797150290240358.a] [A008843, A008843.P10618274077276836343.a]

end A383734

/-! ## A383734.P6958285932654255632

`A165518(n+1)-2`
-/

namespace A383734.P6958285932654255632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165518 (n + 1) - 2

end

end A383734.P6958285932654255632

namespace A383734

/-- `A165518(n+1)-2` -/
def P6958285932654255632.Spec : Prop :=
  ∀ n, P6958285932654255632.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6958285932654255632.correct : P6958285932654255632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P6958285932654255632.a, A383734.P9758797150290240358.a] [A165518, A165518.P229213089645885385.a, A008844, A008844.P17120387419384741438.a]

end A383734

/-! ## A383734.P478905362303246740

`2*(A008845(n)+1)`
-/

namespace A383734.P478905362303246740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008845 n + 1)

end

end A383734.P478905362303246740

namespace A383734

/-- `2*(A008845(n)+1)` -/
def P478905362303246740.Spec : Prop :=
  ∀ n, P478905362303246740.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P478905362303246740.correct : P478905362303246740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P478905362303246740.a, A383734.P9758797150290240358.a] [A008845, A008845.P7229232313566230322.a]

end A383734

/-! ## A383734.P14244959035699556084

`A082639(2*(n+1))`
-/

namespace A383734.P14244959035699556084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082639 (2 * (n + 1))

end

end A383734.P14244959035699556084

namespace A383734

/-- `A082639(2*(n+1))` -/
def P14244959035699556084.Spec : Prop :=
  ∀ n, P14244959035699556084.a n = A383734 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14244959035699556084.correct : P14244959035699556084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383734] [A383734.P14244959035699556084.a, A383734.P9758797150290240358.a] [A082639, A082639.P935877402528510727.a]

end A383734

/-!
# A383735: Array read by antidiagonals, where each row is the cluster series for percolation on the cells of a certain type of polyominoids.

The programs for A383735, there is no canonical definition to state claims against.
-/

/-! ## A383735.P5931678096039966651

`A221167(A152036(n+1))`
-/

namespace A383735.P5931678096039966651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221167 (A152036 (n + 1)).toNat

end

end A383735.P5931678096039966651

/-! ## A383735.P750475275582891261

`A076452(A355793(n+1))`
-/

namespace A383735.P750475275582891261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076452 (A355793 (n + 1)).toNat

end

end A383735.P750475275582891261

/-! ## A383735.P7955747900258852501

`A033761(A033918(n+2))`
-/

namespace A383735.P7955747900258852501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033761 (A033918 (n + 2)).toNat

end

end A383735.P7955747900258852501

/-! ## A383735.P10222819327195837370

`A124433(A127778(n+2))`
-/

namespace A383735.P10222819327195837370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124433 (A127778 (n + 2)).toNat

end

end A383735.P10222819327195837370

/-!
# A383737: Cluster series for percolation on polyominoid cells, with connections only between orthogonal cells ("hard" polyominoids).

The programs for A383737, there is no canonical definition to state claims against.
-/

/-! ## A383737.P2253724731574429325

`A060320(A188493(n+1))`
-/

namespace A383737.P2253724731574429325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060320 (A188493 (n + 1)).toNat

end

end A383737.P2253724731574429325

/-!
# A383738: Number of solutions to the n-queens puzzle in a n X n board that are not square root permutations of {n-1,...,2,1,0}.

The programs for A383738, there is no canonical definition to state claims against.
-/

/-! ## A383738.P7040150378150350016

`A000170(n+1)-A033148(n+1)`
-/

namespace A383738.P7040150378150350016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000170 (n + 1) - A033148 (n + 1)

end

end A383738.P7040150378150350016

/-! ## A383738.P17938176294353956445

`8*A260320(n+1)+4*A260319(n+1)`
-/

namespace A383738.P17938176294353956445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A260320 (n + 1) + 4 * A260319 (n + 1)

end

end A383738.P17938176294353956445

/-! ## A383738.P13385046244948593395

`A352729(A000170(n+1))`
-/

namespace A383738.P13385046244948593395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352729 (A000170 (n + 1)).toNat

end

end A383738.P13385046244948593395

/-! ## A383738.P18354598220181554010

`and(A000170(n+1), A377665(A087903(n+4)))`
-/

namespace A383738.P18354598220181554010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000170 (n + 1)) (A377665 (A087903 (n + 4)).toNat)

end

end A383738.P18354598220181554010

/-!
# A383739: Smallest number that, when displayed on a 7-segment display using A006942, leaves exactly n segments unused.

The programs for A383739, the canonical program `A383739.P10982025343193726658` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383739 has offset 0).

The definition of A383739 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383739.P10982025343193726658

`ogf((8+2x^2+4x^3+7x^4-87x^5+10x^6-10x^7-30x^8-60x^9+80x^10-9x^11)/(1-11x^5+10x^10))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383739

/-- `ogf((8+2x^2+4x^3+7x^4-87x^5+10x^6-10x^7-30x^8-60x^9+80x^10-9x^11)/(1-11x^5+10x^10))` -/
def P10982025343193726658.Spec : Prop :=
  ∀ n, P10982025343193726658.a n = A383739 n

theorem P10982025343193726658.correct : P10982025343193726658.Spec := by
  intro n
  simp only [A383739]

end A383739

/-!
# A383740: a(0) = 4; a(n) = Pell(4*n)/Pell(n) for n > 0.

The programs for A383740, the canonical program `A383740.P13782205209860215132` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383740 has offset 0).

The definition of A383740 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383740.P13782205209860215132

`ogf((4-36x-60x^2+12x^3)/(1-12x-30x^2+12x^3+x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383740

/-- `ogf((4-36x-60x^2+12x^3)/(1-12x-30x^2+12x^3+x^4))` -/
def P13782205209860215132.Spec : Prop :=
  ∀ n, P13782205209860215132.a n = A383740 n

theorem P13782205209860215132.correct : P13782205209860215132.Spec := by
  intro n
  simp only [A383740]

end A383740

/-! ## A383740.P10535386261942946317

`A002203(n)*A003499(n)`
-/

namespace A383740.P10535386261942946317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n * A003499 n

end

end A383740.P10535386261942946317

namespace A383740

/-- `A002203(n)*A003499(n)` -/
def P10535386261942946317.Spec : Prop :=
  ∀ n, P10535386261942946317.a n = A383740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10535386261942946317.correct : P10535386261942946317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383740] [A383740.P10535386261942946317.a, A383740.P13782205209860215132.a] [A002203, A002203.P17775519618444720850.a, A003499, A003499.P14975825228902094244.a]

end A383740

/-! ## A383740.P4220467872535313342

`2*A001541(n)*A002203(n)`
-/

namespace A383740.P4220467872535313342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001541 n * A002203 n

end

end A383740.P4220467872535313342

namespace A383740

/-- `2*A001541(n)*A002203(n)` -/
def P4220467872535313342.Spec : Prop :=
  ∀ n, P4220467872535313342.a n = A383740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4220467872535313342.correct : P4220467872535313342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383740] [A383740.P4220467872535313342.a, A383740.P13782205209860215132.a] [A001541, A001541.P3730671586373433410.a, A002203, A002203.P17775519618444720850.a]

end A383740

/-! ## A383740.P2829915877275232492

`A002203(2*n)*A002203(n)`
-/

namespace A383740.P2829915877275232492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (2 * n) * A002203 n

end

end A383740.P2829915877275232492

namespace A383740

/-- `A002203(2*n)*A002203(n)` -/
def P2829915877275232492.Spec : Prop :=
  ∀ n, P2829915877275232492.a n = A383740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2829915877275232492.correct : P2829915877275232492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383740] [A383740.P2829915877275232492.a, A383740.P13782205209860215132.a] [A002203, A002203.P17775519618444720850.a]

end A383740

/-! ## A383740.P1042818608060035122

`Δ[A249576(3*n+2)]*A003499(n)`
-/

namespace A383740.P1042818608060035122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A003499 n

end

end A383740.P1042818608060035122

namespace A383740

/-- `Δ[A249576(3*n+2)]*A003499(n)` -/
def P1042818608060035122.Spec : Prop :=
  ∀ n, P1042818608060035122.a n = A383740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1042818608060035122.correct : P1042818608060035122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383740] [A383740.P1042818608060035122.f1, A383740.P1042818608060035122.a, A383740.P13782205209860215132.a] [A003499, A003499.P14975825228902094244.a, A249576, A249576.P1518874828092032459.a]

end A383740

/-! ## A383740.P6351044303140797624

`A284126(A117625(n))`
-/

namespace A383740.P6351044303140797624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284126 (A117625 n).toNat

end

end A383740.P6351044303140797624

namespace A383740

/-- `A284126(A117625(n))` -/
def P6351044303140797624.Spec : Prop :=
  ∀ n, P6351044303140797624.a n = A383740 n

end A383740

/-!
# A383741: a(0) = 5; a(n) = Pell(5*n)/Pell(n) for n > 0.

The programs for A383741, the canonical program `A383741.P1968663571119307834` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383741 has offset 0).

The definition of A383741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383741.P1968663571119307834

`ogf((5-116x-522x^2+348x^3+29x^4)/(1-29x-174x^2+174x^3+29x^4-x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383741

/-- `ogf((5-116x-522x^2+348x^3+29x^4)/(1-29x-174x^2+174x^3+29x^4-x^5))` -/
def P1968663571119307834.Spec : Prop :=
  ∀ n, P1968663571119307834.a n = A383741 n

theorem P1968663571119307834.correct : P1968663571119307834.Spec := by
  intro n
  simp only [A383741]

end A383741

/-! ## A383741.P5154509368923413448

`A002203(3*n)*A002203(n)+1`
-/

namespace A383741.P5154509368923413448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (3 * n) * A002203 n + 1

end

end A383741.P5154509368923413448

namespace A383741

/-- `A002203(3*n)*A002203(n)+1` -/
def P5154509368923413448.Spec : Prop :=
  ∀ n, P5154509368923413448.a n = A383741 n

end A383741

/-! ## A383741.P17921199275235028926

`A383742(A167499(n+4))`
-/

namespace A383741.P17921199275235028926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383742 (A167499 (n + 4)).toNat

end

end A383741.P17921199275235028926

namespace A383741

/-- `A383742(A167499(n+4))` -/
def P17921199275235028926.Spec : Prop :=
  ∀ n, P17921199275235028926.a n = A383741 n

end A383741

/-!
# A383742: Square array A(n,k), n>=0, k>=0, read by antidiagonals downwards, where column k is the expansion of g.f. x/(1 - A002203(k)*x + (-1)^k*x^2).

The programs for A383742, there is no canonical definition to state claims against.
-/

/-! ## A383742.P15773437464053081078

`xor(A103438(n), A108611(A211399(n)))`
-/

namespace A383742.P15773437464053081078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A103438 n) (A108611 (A211399 n).toNat)

end

end A383742.P15773437464053081078

/-! ## A383742.P5601015647123942971

`A335095(n)%A335080(A124776(n))`
-/

namespace A383742.P5601015647123942971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335095 n) (A335080 (A124776 n).toNat)

end

end A383742.P5601015647123942971

/-! ## A383742.P13022535218094944569

`A357126(n+2)%A053735(A382429(n))`
-/

namespace A383742.P13022535218094944569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357126 (n + 2)) (A053735 (A382429 n).toNat)

end

end A383742.P13022535218094944569

/-! ## A383742.P2583737110050424277

`A236417(A320573(n+1))+A025658(n+1)`
-/

namespace A383742.P2583737110050424277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236417 (A320573 (n + 1)).toNat + A025658 (n + 1)

end

end A383742.P2583737110050424277

/-! ## A383742.P1882388996978344270

`A358008(A008305(n+1)*A008596(n+1))`
-/

namespace A383742.P1882388996978344270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358008 ((A008305 (n + 1) * A008596 (n + 1)).toNat + 87)

end

end A383742.P1882388996978344270

/-!
# A383743: a(n) is the smallest prime not yet in the sequence that satisfies the following: for some pair of different digits i and j in a(n-1), i preceding j (from left to right), j precedes i in a(n). Leading 0's are not allowed; a(1)=13. See Comments for details.

The programs for A383743, there is no canonical definition to state claims against.
-/

/-! ## A383743.P17026021904794930951

`A107802(A278665(n)+A089838(n))`
-/

namespace A383743.P17026021904794930951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107802 (A278665 n + A089838 n).toNat

end

end A383743.P17026021904794930951

/-!
# A383744: The number of distinct straightedge-and-compass constructions that can be made with a total of n lines and circles up to rigid motion.

The programs for A383744, there is no canonical definition to state claims against.
-/

/-! ## A383744.P1070742700309067185

`A028920(n)*A187207(A062207(n))`
-/

namespace A383744.P1070742700309067185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 n * A187207 (A062207 n).toNat

end

end A383744.P1070742700309067185

/-!
# A383745: Numbers k of the form x*(x+1) whose sum of digits is of the form y*(y+1).

The programs for A383745, there is no canonical definition to state claims against.
-/

/-! ## A383745.P13780607890640953961

`lt[A309936(n+1), A000035(A101337(n+1))]`
-/

namespace A383745.P13780607890640953961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A101337 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A383745.P13780607890640953961

/-! ## A383745.P1983464117641679949

`A116564(A283503(n+1))`
-/

namespace A383745.P1983464117641679949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116564 (A283503 (n + 1)).toNat

end

end A383745.P1983464117641679949

/-! ## A383745.P5039095485390544264

`eq[A160826(n+1), A299989(n)]`
-/

namespace A383745.P5039095485390544264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299989 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383745.P5039095485390544264

/-!
# A383747: Consider the polynomial P(m,z) = Sum_{k=1..r} d(k)*z^(k-1) where d(1) < d(2) < ... < d(r) are the r divisors of m. The sequence lists the numbers m such that P(m,z) contains at least three zeros of the form -1/q, i/q, -i/q, for some integer q, i = sqrt(-1).

The programs for A383747, there is no canonical definition to state claims against.
-/

/-! ## A383747.P14924951812852899121

`∩[A175496(n+1), A335650(n+1)]`
-/

namespace A383747.P14924951812852899121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335650 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383747.P14924951812852899121

/-! ## A383747.P14299350300883520208

`∩[A335650(n+1), A336593(n+1)]`
-/

namespace A383747.P14299350300883520208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335650 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383747.P14299350300883520208

/-!
# A383748: a(n) = q is the smallest integer, such that the numbers -1/q, i/q, -i/q with i = sqrt(-1), are three zeros of the polynomial P(A383747(n),z) = Sum_{k=1..r} d(k)*z^(k-1) where d(1) < d(2), ..., < d(r) are the r divisors of A383747(n).

The programs for A383748, there is no canonical definition to state claims against.
-/

/-! ## A383748.P16873228797400444576

`A014673(A383747(n+1))`
-/

namespace A383748.P16873228797400444576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A383747 (n + 1)).toNat

end

end A383748.P16873228797400444576

/-! ## A383748.P11403309151881781513

`A055229(A383747(1+n))`
-/

namespace A383748.P11403309151881781513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055229 (A383747 (1 + n)).toNat

end

end A383748.P11403309151881781513

/-! ## A383748.P5640131420457290276

`gcd(A087651(n), A383747(n+1))`
-/

namespace A383748.P5640131420457290276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A087651 n) (A383747 (n + 1))

end

end A383748.P5640131420457290276

/-!
# A383749: Positive numbers k whose decimal expansion does not contain the decimal expansion of any proper divisor of k.

The programs for A383749, there is no canonical definition to state claims against.
-/

/-! ## A383749.P16131470117474019408

`record[A121042(1+n)]`
-/

namespace A383749.P16131470117474019408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121042 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383749.P16131470117474019408

/-! ## A383749.P10574477698615523935

`eq[1, A121041(1+n)]+1`
-/

namespace A383749.P10574477698615523935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121041 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A383749.P10574477698615523935

/-! ## A383749.P4590570571550724580

`lt[A121041(n+1), 2]+1`
-/

namespace A383749.P4590570571550724580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121041 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A383749.P4590570571550724580

/-! ## A383749.P8251842799488498550

`lt[n, A121042(n+1)]+1`
-/

namespace A383749.P8251842799488498550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121042 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A383749.P8251842799488498550

/-! ## A383749.P15358343178309658584

`eq[n, A121042(abs(1-n)+1)]`
-/

namespace A383749.P15358343178309658584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121042 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A383749.P15358343178309658584

/-! ## A383749.P13826726399154439525

`eq[n+1, A355620(n+1)]+1`
-/

namespace A383749.P13826726399154439525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355620 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A383749.P13826726399154439525

/-! ## A383749.P9658698273372943711

`eq[1, char[A121042(n+4)]]`
-/

namespace A383749.P9658698273372943711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121042 (n + 4)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383749.P9658698273372943711

/-!
# A383750: a(n) = number of iterations of z -> z^2 + c(n) with c(n) = 1/n + (2/(n^2))*i - 1/8 + (3*sqrt(3)/8)*i to reach |z| > 2, starting with z = 0.

The programs for A383750, there is no canonical definition to state claims against.
-/

/-! ## A383750.P17342408598049478963

`floor((A301724(2*n+1)+A124762(3*n+2))/6)`
-/

namespace A383750.P17342408598049478963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A301724 (2 * n + 1) + A124762 (3 * n + 2) : ℚ) / 6⌋

end

end A383750.P17342408598049478963

/-! ## A383750.P5616712625259742343

`A157685(A072154(n+1))+n`
-/

namespace A383750.P5616712625259742343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157685 (A072154 (n + 1)).toNat + (n : ℤ)

end

end A383750.P5616712625259742343

/-! ## A383750.P8384588455995769768

`∑[A040434(A299258(2*n+3))]-1`
-/

namespace A383750.P8384588455995769768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040434 (A299258 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A383750.P8384588455995769768

/-! ## A383750.P12572714669015380551

`A033182(A214394(A008600(A008600(n))))`
-/

namespace A383750.P12572714669015380551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (A214394 (A008600 (A008600 n).toNat).toNat).toNat

end

end A383750.P12572714669015380551

/-!
# A383751: Number of Carlitz compositions of n with parts in standard order.

The programs for A383751, there is no canonical definition to state claims against.
-/

/-! ## A383751.P11587511801260277531

`A380822(∑[abs(1-n)])`
-/

namespace A383751.P11587511801260277531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380822 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A383751.P11587511801260277531

/-!
# A383753: Triangle T(n,k), n >= 0, 0 <= k <= n, read by rows, where T(n,k) = 2^(n-k) * T(n-1,k-1) + 3^k * T(n-1,k) with T(n,k) = n^k if n*k=0.

The programs for A383753, the canonical program `A383753.P18031362327490783826` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383753 has offset 0).

The definition of A383753 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383753.P18031362327490783826

`2^(row(n)-col(n))*T(n-1,k-1)+3^col(n)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383753

/-- `2^(row(n)-col(n))*T(n-1,k-1)+3^col(n)*T(n-1,k)` -/
def P18031362327490783826.Spec : Prop :=
  ∀ n, P18031362327490783826.a n = (A383753 n : ℚ)

end A383753

/-! ## A383753.P18283355430597130912

`A261393(A022168(n))`
-/

namespace A383753.P18283355430597130912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261393 (A022168 n).toNat

end

end A383753.P18283355430597130912

namespace A383753

/-- `A261393(A022168(n))` -/
def P18283355430597130912.Spec : Prop :=
  ∀ n, P18283355430597130912.a n = A383753 n

end A383753

/-!
# A383754: Expansion of 1/Product_{k=0..3} (1 - 2^k * 3^(3-k) * x).

The programs for A383754, there is no canonical definition to state claims against.
-/

/-! ## A383754.P8224651289834138877

`A383753(A167614(n+2))`
-/

namespace A383754.P8224651289834138877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383753 (A167614 (n + 2)).toNat

end

end A383754.P8224651289834138877

/-!
# A383755: Triangle T(n,k), n >= 0, 0 <= k <= n, read by rows, where T(n,k) = 3^(n-k) * T(n-1,k-1) + 4^k * T(n-1,k) with T(n,k) = n^k if n*k=0.

The programs for A383755, the canonical program `A383755.P3169715225791929330` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383755 has offset 0).

The definition of A383755 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383755.P3169715225791929330

`3^(row(n)-col(n))*T(n-1,k-1)+4^col(n)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383755

/-- `3^(row(n)-col(n))*T(n-1,k-1)+4^col(n)*T(n-1,k)` -/
def P3169715225791929330.Spec : Prop :=
  ∀ n, P3169715225791929330.a n = (A383755 n : ℚ)

end A383755

/-! ## A383755.P633232541424111388

`A119733(A022168(n))`
-/

namespace A383755.P633232541424111388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119733 (A022168 n).toNat

end

end A383755.P633232541424111388

namespace A383755

/-- `A119733(A022168(n))` -/
def P633232541424111388.Spec : Prop :=
  ∀ n, P633232541424111388.a n = A383755 n

end A383755

/-! ## A383755.P9369788090105924656

`A261393(A022172(n))`
-/

namespace A383755.P9369788090105924656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261393 (A022172 n).toNat

end

end A383755.P9369788090105924656

namespace A383755

/-- `A261393(A022172(n))` -/
def P9369788090105924656.Spec : Prop :=
  ∀ n, P9369788090105924656.a n = A383755 n

end A383755

/-! ## A383755.P17629850702369913942

`A115733(A176639(n))`
-/

namespace A383755.P17629850702369913942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115733 (A176639 n).toNat

end

end A383755.P17629850702369913942

namespace A383755

/-- `A115733(A176639(n))` -/
def P17629850702369913942.Spec : Prop :=
  ∀ n, P17629850702369913942.a n = A383755 n

end A383755

/-! ## A383755.P9046576665589855508

`A320634(A168552(n))`
-/

namespace A383755.P9046576665589855508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320634 (A168552 n).toNat

end

end A383755.P9046576665589855508

namespace A383755

/-- `A320634(A168552(n))` -/
def P9046576665589855508.Spec : Prop :=
  ∀ n, P9046576665589855508.a n = A383755 n

end A383755

/-!
# A383756: Expansion of 1/Product_{k=0..2} (1 - 3^k * 4^(2-k) * x).

The programs for A383756, the canonical program `A383756.P1794217697404625131` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383756 has offset 0).

The definition of A383756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383756.P12147955923966923030

`(3*9^(n+1)-7*12^(n+1)+4*16^(n+1))/7`
-/

namespace A383756.P12147955923966923030
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 1) : ℤ) - (7 * 12 ^ (n + 1) : ℤ) + (4 * 16 ^ (n + 1) : ℤ) : ℚ) / 7

end

end A383756.P12147955923966923030

namespace A383756

/-- `(3*9^(n+1)-7*12^(n+1)+4*16^(n+1))/7` -/
def P12147955923966923030.Spec : Prop :=
  ∀ n, P12147955923966923030.a n = (A383756 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12147955923966923030.correct : P12147955923966923030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A383756] [A383756.P12147955923966923030.a, A383756.P1794217697404625131.a] [A016191, A016191.P257375239609437461.a]

end A383756

/-! ## A383756.P1794217697404625131

`A016191(n)+16*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383756

/-- `A016191(n)+16*a(n-1)` -/
def P1794217697404625131.Spec : Prop :=
  ∀ n, P1794217697404625131.a n = A383756 n

theorem P1794217697404625131.correct : P1794217697404625131.Spec := by
  intro n
  simp only [A383756]

end A383756

/-! ## A383756.P1244772800213965080

`A383755(∑[n+3])`
-/

namespace A383756.P1244772800213965080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383755 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383756.P1244772800213965080

namespace A383756

/-- `A383755(∑[n+3])` -/
def P1244772800213965080.Spec : Prop :=
  ∀ n, P1244772800213965080.a n = A383756 n

end A383756

/-!
# A383757: Expansion of 1/Product_{k=0..3} (1 - 3^k * 4^(3-k) * x).

The programs for A383757, there is no canonical definition to state claims against.
-/

/-! ## A383757.P13582602778121038946

`A383755(A167614(n+2))`
-/

namespace A383757.P13582602778121038946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383755 (A167614 (n + 2)).toNat

end

end A383757.P13582602778121038946

/-!
# A383761: Irregular triangle read by rows in which the n-th row lists the exponential squarefree exponential divisors of n.

The programs for A383761, there is no canonical definition to state claims against.
-/

/-! ## A383761.P8907572139830733605

`A338782(A361255(n+1)%A194405(3*(n+1)))`
-/

namespace A383761.P8907572139830733605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338782 (Int.tmod (A361255 (n + 1)) (A194405 (3 * (n + 1)))).toNat

end

end A383761.P8907572139830733605

/-! ## A383761.P2194367560407088633

`filter[A322791(1+n), A370598(#)]`
-/

namespace A383761.P2194367560407088633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322791 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370598 (f1 j).toNat = 1) n)

end

end A383761.P2194367560407088633

/-! ## A383761.P7834201362559797605

`A322791(comp[A113389(n)-A277015(2*(n+1))]+1)`
-/

namespace A383761.P7834201362559797605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113389 n - A277015 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322791 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A383761.P7834201362559797605

/-! ## A383761.P4280532715736530478

`A361255(n+1)%A366855(n+1)`
-/

namespace A383761.P4280532715736530478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361255 (n + 1)) (A366855 (n + 1))

end

end A383761.P4280532715736530478

/-! ## A383761.P1538548796774635480

`A383760(n+1)%A366855(n+1)`
-/

namespace A383761.P1538548796774635480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A383760 (n + 1)) (A366855 (n + 1))

end

end A383761.P1538548796774635480

/-!
# A383762: The number of unitary divisors of n that are exponentially squarefree numbers.

The programs for A383762, the canonical program `A383762.P17957299951470629655` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383762 has offset 1).

The definition of A383762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383762.P6249668395577632040

`2^A384421(1+n)`
-/

namespace A383762.P6249668395577632040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A384421 (1 + n) : ℤ)

end

end A383762.P6249668395577632040

namespace A383762

/-- `2^A384421(1+n)` -/
def P6249668395577632040.Spec : Prop :=
  ∀ n, P6249668395577632040.a n = (A383762 (n + 1) : ℚ)

end A383762

/-! ## A383762.P17957299951470629655

`∏{e}[n+1, A008966(#)+1]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383762

/-- `∏{e}[n+1, A008966(#)+1]` -/
def P17957299951470629655.Spec : Prop :=
  ∀ n, P17957299951470629655.a n = A383762 (n + 1)

theorem P17957299951470629655.correct : P17957299951470629655.Spec := by
  intro n
  simp only [A383762, Nat.add_sub_cancel]

end A383762

/-! ## A383762.P685375339250710419

`∏{e}[1+n, A323154(#)+1]`
-/

namespace A383762.P685375339250710419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (A323154 (Nat.factorization (f1 n) p) + 1)

end

end A383762.P685375339250710419

namespace A383762

/-- `∏{e}[1+n, A323154(#)+1]` -/
def P685375339250710419.Spec : Prop :=
  ∀ n, P685375339250710419.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P10897336109636771378

`∏{e}[n+1, abs(A008683(#))+1]`
-/

namespace A383762.P10897336109636771378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (|A008683 (Nat.factorization (f1 n) p)| + 1)

end

end A383762.P10897336109636771378

namespace A383762

/-- `∏{e}[n+1, abs(A008683(#))+1]` -/
def P10897336109636771378.Spec : Prop :=
  ∀ n, P10897336109636771378.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P8328852901131905107

`A034444(A383764(n+1))`
-/

namespace A383762.P8328852901131905107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A383764 (n + 1)).toNat

end

end A383762.P8328852901131905107

namespace A383762

/-- `A034444(A383764(n+1))` -/
def P8328852901131905107.Spec : Prop :=
  ∀ n, P8328852901131905107.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P8474842843271676532

`A368883(A395619(n+1))`
-/

namespace A383762.P8474842843271676532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368883 (A395619 (n + 1)).toNat

end

end A383762.P8474842843271676532

namespace A383762

/-- `A368883(A395619(n+1))` -/
def P8474842843271676532.Spec : Prop :=
  ∀ n, P8474842843271676532.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P9298917628370890613

`A000079(A384421(n+1)*C(n, n))`
-/

namespace A383762.P9298917628370890613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A384421 (n + 1) * (Nat.choose n n : ℤ)).toNat

end

end A383762.P9298917628370890613

namespace A383762

/-- `A000079(A384421(n+1)*C(n, n))` -/
def P9298917628370890613.Spec : Prop :=
  ∀ n, P9298917628370890613.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P11637107762291975264

`A392451(A384555(n+1)²)`
-/

namespace A383762.P11637107762291975264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392451 (A384555 (n + 1) ^ 2).toNat

end

end A383762.P11637107762291975264

namespace A383762

/-- `A392451(A384555(n+1)²)` -/
def P11637107762291975264.Spec : Prop :=
  ∀ n, P11637107762291975264.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P1705359819710252598

`A365488(A048798(A019555((n+1)²)))`
-/

namespace A383762.P1705359819710252598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365488 (A048798 (A019555 ((n + 1) ^ 2)).toNat).toNat

end

end A383762.P1705359819710252598

namespace A383762

/-- `A365488(A048798(A019555((n+1)²)))` -/
def P1705359819710252598.Spec : Prop :=
  ∀ n, P1705359819710252598.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P5880791586615800039

`A278908(A007947(A383764(n+1))²)`
-/

namespace A383762.P5880791586615800039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278908 (A007947 (A383764 (n + 1)).toNat ^ 2).toNat

end

end A383762.P5880791586615800039

namespace A383762

/-- `A278908(A007947(A383764(n+1))²)` -/
def P5880791586615800039.Spec : Prop :=
  ∀ n, P5880791586615800039.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P6452121301537450467

`A046951(A335324(A402244(n+1)²))`
-/

namespace A383762.P6452121301537450467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A335324 (A402244 (n + 1) ^ 2).toNat).toNat

end

end A383762.P6452121301537450467

namespace A383762

/-- `A046951(A335324(A402244(n+1)²))` -/
def P6452121301537450467.Spec : Prop :=
  ∀ n, P6452121301537450467.a n = A383762 (n + 1)

end A383762

/-! ## A383762.P16234291297689071270

`A055076(A000188((n+1)*A350389(n+1)))`
-/

namespace A383762.P16234291297689071270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055076 (A000188 ((n + 1 : ℤ) * A350389 (n + 1)).toNat).toNat

end

end A383762.P16234291297689071270

namespace A383762

/-- `A055076(A000188((n+1)*A350389(n+1)))` -/
def P16234291297689071270.Spec : Prop :=
  ∀ n, P16234291297689071270.a n = A383762 (n + 1)

end A383762

/-!
# A383763: The sum of unitary divisors of n that are exponentially squarefree numbers.

The programs for A383763, there is no canonical definition to state claims against.
-/

/-! ## A383763.P17979865597561142856

`A034448(A383764(1+n))`
-/

namespace A383763.P17979865597561142856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (A383764 (1 + n)).toNat

end

end A383763.P17979865597561142856

/-! ## A383763.P17983827745984298625

`A371242(n+1)*A385048(A383764(n+1))`
-/

namespace A383763.P17983827745984298625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371242 (n + 1) * A385048 (A383764 (n + 1)).toNat

end

end A383763.P17983827745984298625

/-! ## A383763.P7379499481398896932

`A034448(n+1)%A334333(A269526(2*n+3))`
-/

namespace A383763.P7379499481398896932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034448 (n + 1)) (A334333 (A269526 (2 * n + 3)).toNat)

end

end A383763.P7379499481398896932

/-! ## A383763.P10935620471563391930

`A034448(n+1)%A033431(A331309(n+1))`
-/

namespace A383763.P10935620471563391930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034448 (n + 1)) (A033431 (A331309 (n + 1)).toNat)

end

end A383763.P10935620471563391930

/-! ## A383763.P2319605908618595303

`gcd(A034448(n+1), A214081(A186472(n+1)))`
-/

namespace A383763.P2319605908618595303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034448 (n + 1)) (A214081 (A186472 (n + 1)).toNat)

end

end A383763.P2319605908618595303

/-!
# A383764: The largest unitary divisor of n that is an exponentially squarefree number.

The programs for A383764, there is no canonical definition to state claims against.
-/

/-! ## A383764.P4000777454404002987

`A071974((n+1)*A365683(n+1))`
-/

namespace A383764.P4000777454404002987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 ((n + 1 : ℤ) * A365683 (n + 1)).toNat

end

end A383764.P4000777454404002987

/-! ## A383764.P17504360587412247818

`(n+1)%A217964(A383763(n+1))`
-/

namespace A383764.P17504360587412247818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A217964 (A383763 (n + 1)).toNat)

end

end A383764.P17504360587412247818

/-! ## A383764.P5752241818425499949

`A365684(n+1)%A319829(n+1)`
-/

namespace A383764.P5752241818425499949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365684 (n + 1)) (A319829 (n + 1))

end

end A383764.P5752241818425499949

/-! ## A383764.P2003731098805048736

`gcd((A268335(n+1)+A316430(n+1))*A053165(n+1), n+1)`
-/

namespace A383764.P2003731098805048736
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((A268335 (n + 1) + A316430 (n + 1)) * A053165 (n + 1)) (n + 1 : ℤ)

end

end A383764.P2003731098805048736

/-! ## A383764.P953769656310173753

`(n+1)%A019278(A129227(n+1))`
-/

namespace A383764.P953769656310173753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A019278 (A129227 (n + 1)).toNat)

end

end A383764.P953769656310173753

/-!
# A383765: Number of compositions of n such that between any pair of equal adjacent parts there can be a pair of brackets enclosing a new nonempty composition with the same rules.

The programs for A383765, there is no canonical definition to state claims against.
-/

/-! ## A383765.P7742169994911301053

`A024417(A289612(n))`
-/

namespace A383765.P7742169994911301053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A289612 n).toNat

end

end A383765.P7742169994911301053

/-! ## A383765.P16993950181780893719

`A401118(A246563(n))`
-/

namespace A383765.P16993950181780893719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401118 (A246563 n).toNat

end

end A383765.P16993950181780893719

/-! ## A383765.P18191736704848951779

`A226190(A249561(n+1))`
-/

namespace A383765.P18191736704848951779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A249561 (n + 1)).toNat

end

end A383765.P18191736704848951779

/-!
# A383766: a(n) is the number of numbers k (0 <= k < n) such that there exist solutions of x^3 + x == y^2 + 1 == k (mod n).

The programs for A383766, there is no canonical definition to state claims against.
-/

/-! ## A383766.P12842657323931146961

`A241597(∑{d}[n+1, #%2]*A043320(n+1))`
-/

namespace A383766.P12842657323931146961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241597 (((∑ d ∈ Nat.divisors (f1 n), d % 2 : ℕ) : ℤ) * A043320 (n + 1)).toNat

end

end A383766.P12842657323931146961

/-! ## A383766.P1819486452798841781

`lcm(A329312(n+1), A333632((n+1)²/∏{p}[n+1, #]))`
-/

namespace A383766.P1819486452798841781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A329312 (n + 1)) (A333632 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat)

end

end A383766.P1819486452798841781

/-! ## A383766.P1639844893719083485

`A355731(n+1)+A194591(A396086(n))`
-/

namespace A383766.P1639844893719083485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355731 (n + 1) + A194591 (A396086 n).toNat

end

end A383766.P1639844893719083485

/-! ## A383766.P7448293784949671930

`A000120(n+1)*A053150(A113384(n))`
-/

namespace A383766.P7448293784949671930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) * A053150 (A113384 n).toNat

end

end A383766.P7448293784949671930

/-! ## A383766.P14798408903362079867

`A355731(n+1)+A322437(A028257(n+1))`
-/

namespace A383766.P14798408903362079867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355731 (n + 1) + A322437 (A028257 (n + 1)).toNat

end

end A383766.P14798408903362079867

/-!
# A383767: a(n) = [x^n] Product_{k=0..n-1} (1 + k*x)/(1 - k*x).

The programs for A383767, there is no canonical definition to state claims against.
-/

/-! ## A383767.P16963647533146547386

`A383900(2*n²)`
-/

namespace A383767.P16963647533146547386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383900 (2 * n ^ 2)

end

end A383767.P16963647533146547386

/-!
# A383768: Numerators of the sequence whose Dirichlet convolution with itself yields cubes (A000578).

The programs for A383768, there is no canonical definition to state claims against.
-/

/-! ## A383768.P662317493845171680

`A000005(A000079(n))*A318649(n+1)`
-/

namespace A383768.P662317493845171680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000079 n).toNat * A318649 (n + 1)

end

end A383768.P662317493845171680

/-! ## A383768.P8268963718847589061

`(A000007(A057977(n))+n+1)*A318649(n+1)`
-/

namespace A383768.P8268963718847589061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 (A057977 n).toNat + (n + 1 : ℤ)) * A318649 (n + 1)

end

end A383768.P8268963718847589061

/-! ## A383768.P804952438890495076

`(A000007(A249275(n+1))+n+1)*A318649(n+1)`
-/

namespace A383768.P804952438890495076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 (A249275 (n + 1)).toNat + (n + 1 : ℤ)) * A318649 (n + 1)

end

end A383768.P804952438890495076

/-! ## A383768.P7330949875416050401

`A318649(n+1)*A371733(A000079(n+1))`
-/

namespace A383768.P7330949875416050401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318649 (n + 1) * A371733 (A000079 (n + 1)).toNat

end

end A383768.P7330949875416050401

/-! ## A383768.P1172332832741492739

`(A000007(A154525(n+1))+n+1)*A318649(n+1)`
-/

namespace A383768.P1172332832741492739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 (A154525 (n + 1)).toNat + (n + 1 : ℤ)) * A318649 (n + 1)

end

end A383768.P1172332832741492739

/-!
# A383769: Denominators of the sequence whose Dirichlet convolution with itself yields cubes (A000578).

The programs for A383769, the canonical program `A383769.P6860072968184239956` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383769 has offset 1).

The definition of A383769 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383769.P11406854060680008032

`ceil(A318512(n+1)/2^val(n+1, 2))`
-/

namespace A383769.P11406854060680008032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A318512 (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌉

end

end A383769.P11406854060680008032

namespace A383769

/-- `ceil(A318512(n+1)/2^val(n+1, 2))` -/
def P11406854060680008032.Spec : Prop :=
  ∀ n, P11406854060680008032.a n = A383769 (n + 1)

end A383769

/-! ## A383769.P1522980756739229980

`lcm(169*(n+1)², A299150(n+1))/(169*(n+1)²)`
-/

namespace A383769.P1522980756739229980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (169 * (n + 1) ^ 2 : ℤ) (A299150 (n + 1)) : ℚ) / (169 * (n + 1) ^ 2 : ℚ)

end

end A383769.P1522980756739229980

namespace A383769

/-- `lcm(169*(n+1)², A299150(n+1))/(169*(n+1)²)` -/
def P1522980756739229980.Spec : Prop :=
  ∀ n, P1522980756739229980.a n = (A383769 (n + 1) : ℚ)

end A383769

/-! ## A383769.P6860072968184239956

`ceil(A318512(n+1)/A006519(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A383769

/-- `ceil(A318512(n+1)/A006519(n+1))` -/
def P6860072968184239956.Spec : Prop :=
  ∀ n, P6860072968184239956.a n = A383769 (n + 1)

theorem P6860072968184239956.correct : P6860072968184239956.Spec := by
  intro n
  simp only [A383769, Nat.add_sub_cancel]

end A383769

/-! ## A383769.P12923984547509022256

`A318658(n+1)*A330098(A000203(n+1))`
-/

namespace A383769.P12923984547509022256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318658 (n + 1) * A330098 (A000203 (n + 1)).toNat

end

end A383769.P12923984547509022256

namespace A383769

/-- `A318658(n+1)*A330098(A000203(n+1))` -/
def P12923984547509022256.Spec : Prop :=
  ∀ n, P12923984547509022256.a n = A383769 (n + 1)

end A383769

/-! ## A383769.P7165373870400121098

`A353475(A089840(3*n+4))+A318658(n+1)`
-/

namespace A383769.P7165373870400121098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353475 (A089840 (3 * n + 4)).toNat + A318658 (n + 1)

end

end A383769.P7165373870400121098

namespace A383769

/-- `A353475(A089840(3*n+4))+A318658(n+1)` -/
def P7165373870400121098.Spec : Prop :=
  ∀ n, P7165373870400121098.a n = A383769 (n + 1)

end A383769

/-!
# A383770: Number of nonnesting permutations of [n] avoiding 231 (and by symmetry 132, 213, or 312).

The programs for A383770, there is no canonical definition to state claims against.
-/

/-! ## A383770.P4240464011417272657

`A260734(A202830(n)-n)`
-/

namespace A383770.P4240464011417272657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260734 (A202830 n - (n : ℤ)).toNat

end

end A383770.P4240464011417272657

/-! ## A383770.P358458710734248078

`A275864(n)+A054899(5^n)`
-/

namespace A383770.P358458710734248078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275864 n + A054899 (5 ^ n)

end

end A383770.P358458710734248078

/-!
# A383771: Number of noncrossing permutations of [n] avoiding 213 (and by symmetry 132, 213, or 312).

The programs for A383771, there is no canonical definition to state claims against.
-/

/-! ## A383771.P3358262369696957438

`A008620(A351128(n+2)+n!)`
-/

namespace A383771.P3358262369696957438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A351128 (n + 2) + (Nat.factorial n : ℤ)).toNat

end

end A383771.P3358262369696957438

/-! ## A383771.P12054134370790175642

`A027870(A010099(n))+A007564(n)`
-/

namespace A383771.P12054134370790175642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (A010099 n).toNat + A007564 n

end

end A383771.P12054134370790175642

/-!
# A383772: a(n) = neg(M(n)), where M(n) is the n X n circulant matrix with (row 1) = (1, 2, ... , n), and neg(M(n)) is the negative part of the determinant of M(n); see A380661.

The programs for A383772, there is no canonical definition to state claims against.
-/

/-! ## A383772.P15400824614596358841

`A052182(n+1)-A383773(n+1)`
-/

namespace A383772.P15400824614596358841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052182 (n + 1) - A383773 (n + 1)

end

end A383772.P15400824614596358841

/-! ## A383772.P2666742327490645906

`A383773(n+1)-A085719(n+1)`
-/

namespace A383772.P2666742327490645906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383773 (n + 1) - A085719 (n + 1)

end

end A383772.P2666742327490645906

/-! ## A383772.P3202509787467855357

`A081132(n)/Δ[A001057(n)]-A383773(n+1)`
-/

namespace A383772.P3202509787467855357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081132 n : ℚ) / (f1 (n + 1) - f1 n : ℚ) - (A383773 (n + 1) : ℚ)

end

end A383772.P3202509787467855357

/-!
# A383773: a(n) = pos(M(n)), where M(n) is the n X n circulant matrix with (row 1) = (1, 2, ... , n), and pos(M(n)) is the positive part of the determinant of M(n); see A380661.

The programs for A383773, there is no canonical definition to state claims against.
-/

/-! ## A383773.P4818210053390980826

`A383772(n+1)+A085719(n+1)`
-/

namespace A383773.P4818210053390980826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383772 (n + 1) + A085719 (n + 1)

end

end A383773.P4818210053390980826

/-! ## A383773.P1088460217196555301

`A052182(n+1)-A383772(n+1)`
-/

namespace A383773.P1088460217196555301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052182 (n + 1) - A383772 (n + 1)

end

end A383773.P1088460217196555301

/-! ## A383773.P16234228305142345437

`A081132(n)/Δ[A001057(n)]-A383772(n+1)`
-/

namespace A383773.P16234228305142345437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081132 n : ℚ) / (f1 (n + 1) - f1 n : ℚ) - (A383772 (n + 1) : ℚ)

end

end A383773.P16234228305142345437

/-!
# A383774: a(n) = neg(M(n)), where M(n) is the n X n left circulant matrix with (row 1) = (1, 2, ... , n), and neg(M(n)) is the negative part of the determinant of M(n); see A380661.

The programs for A383774, there is no canonical definition to state claims against.
-/

/-! ## A383774.P10822668953612078927

`A383775(n+1)-A085719(n+1)`
-/

namespace A383774.P10822668953612078927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383775 (n + 1) - A085719 (n + 1)

end

end A383774.P10822668953612078927

/-!
# A383775: a(n) = pos(M(n)), where M(n) is the n X n left circulant matrix with (row 1) = (1, 2, ... , n), and pos(M(n)) is the positive part of the determinant of M(n); see A380661.

The programs for A383775, there is no canonical definition to state claims against.
-/

/-! ## A383775.P1661630099125360163

`A383774(n+1)+A085719(n+1)`
-/

namespace A383775.P1661630099125360163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383774 (n + 1) + A085719 (n + 1)

end

end A383775.P1661630099125360163

/-!
# A383776: a(n) = (11*n + 3 + 6/(n+2)) * Catalan(n).

The programs for A383776, the canonical program `A383776.P7136280431778039087` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383776 has offset 0).

The definition of A383776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383776.P7136280431778039087

`(11*n+3+6/(n+2))*A000108(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383776

/-- `(11*n+3+6/(n+2))*A000108(n)` -/
def P7136280431778039087.Spec : Prop :=
  ∀ n, P7136280431778039087.a n = (A383776 n : ℚ)

end A383776

/-! ## A383776.P17838389210219820466

`A088218(n+2)+record[a(n-1)/(floor(n/2)/n-1)]` with `a(0)=3`
-/

namespace A383776.P17838389210219820466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088218 (n + 2) : ℚ) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383776.P17838389210219820466

namespace A383776

/-- `A088218(n+2)+record[a(n-1)/(floor(n/2)/n-1)]` -/
def P17838389210219820466.Spec : Prop :=
  ∀ n, P17838389210219820466.a n = (A383776 n : ℚ)

end A383776

/-! ## A383776.P15602197704102991375

`A028322(n+1)+A001791(n+1)`
-/

namespace A383776.P15602197704102991375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028322 (n + 1) + A001791 (n + 1)

end

end A383776.P15602197704102991375

namespace A383776

/-- `A028322(n+1)+A001791(n+1)` -/
def P15602197704102991375.Spec : Prop :=
  ∀ n, P15602197704102991375.a n = A383776 n

end A383776

/-! ## A383776.P498288519129441269

`A051960(n+1)+A000108(n)-A001791(n)`
-/

namespace A383776.P498288519129441269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051960 (n + 1) + (A000108 n - A001791 n)

end

end A383776.P498288519129441269

namespace A383776

/-- `A051960(n+1)+A000108(n)-A001791(n)` -/
def P498288519129441269.Spec : Prop :=
  ∀ n, P498288519129441269.a n = A383776 n

end A383776

/-! ## A383776.P3277862332913772918

`A051960(n+1)+A000984(n)-A162551(n)`
-/

namespace A383776.P3277862332913772918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051960 (n + 1) + A000984 n - A162551 n

end

end A383776.P3277862332913772918

namespace A383776

/-- `A051960(n+1)+A000984(n)-A162551(n)` -/
def P3277862332913772918.Spec : Prop :=
  ∀ n, P3277862332913772918.a n = A383776 n

end A383776

/-! ## A383776.P1802280973332920216

`A001791(n+1)+A028283(n+1)+A000984(n)`
-/

namespace A383776.P1802280973332920216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 (n + 1) + (A028283 (n + 1) + A000984 n)

end

end A383776.P1802280973332920216

namespace A383776

/-- `A001791(n+1)+A028283(n+1)+A000984(n)` -/
def P1802280973332920216.Spec : Prop :=
  ∀ n, P1802280973332920216.a n = A383776 n

end A383776

/-! ## A383776.P11328625887026123910

`A184937(n+1)-(A276666(n)+A088218(n+1))`
-/

namespace A383776.P11328625887026123910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184937 (n + 1) - (A276666 n + A088218 (n + 1))

end

end A383776.P11328625887026123910

namespace A383776

/-- `A184937(n+1)-(A276666(n)+A088218(n+1))` -/
def P11328625887026123910.Spec : Prop :=
  ∀ n, P11328625887026123910.a n = A383776 n

end A383776

/-! ## A383776.P2224637870553640326

`A028283(n+1)+A024482(n+2)-A001791(n)`
-/

namespace A383776.P2224637870553640326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028283 (n + 1) + A024482 (n + 2) - A001791 n

end

end A383776.P2224637870553640326

namespace A383776

/-- `A028283(n+1)+A024482(n+2)-A001791(n)` -/
def P2224637870553640326.Spec : Prop :=
  ∀ n, P2224637870553640326.a n = A383776 n

end A383776

/-!
# A383778: a(n) = n*(n^2 - 3*n + 10)*2^(n-4).

The programs for A383778, the canonical program `A383778.P11699419562034053400` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383778 has offset 0).

The definition of A383778 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A383778.anchor (n : ℕ) : (A383778 n : ℚ) = ((n : ℤ) * ((n ^ 2 : ℤ) - (3 * n : ℤ) + 10) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ)` in `Proof.A383.A383778`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383778.P11699419562034053400

`n*(n²-3*n+10)*2^(n-4)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383778

/-- `n*(n²-3*n+10)*2^(n-4)` -/
def P11699419562034053400.Spec : Prop :=
  ∀ n, P11699419562034053400.a n = (A383778 n : ℚ)

end A383778

/-! ## A383778.P17994302776157293316

`ogf((x-4x^2+7x^3)/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A383778.P17994302776157293316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, 7] [1, -8, 24, -32, 16] n

end

end A383778.P17994302776157293316

namespace A383778

/-- `ogf((x-4x^2+7x^3)/(1-8x+24x^2-32x^3+16x^4))` -/
def P17994302776157293316.Spec : Prop :=
  ∀ n, P17994302776157293316.a n = A383778 n

end A383778

/-! ## A383778.P9536767944967192249

`∑{#}[n-2, n*A072863(#)]+n`
-/

namespace A383778.P9536767944967192249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (n : ℤ) * A072863 k + (n : ℤ)

end

end A383778.P9536767944967192249

namespace A383778

/-- `∑{#}[n-2, n*A072863(#)]+n` -/
def P9536767944967192249.Spec : Prop :=
  ∀ n, P9536767944967192249.a n = A383778 n

end A383778

/-! ## A383778.P879680980902979520

`A046718(n+4)-A104270(n+1)`
-/

namespace A383778.P879680980902979520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046718 (n + 4) - A104270 (n + 1)

end

end A383778.P879680980902979520

namespace A383778

/-- `A046718(n+4)-A104270(n+1)` -/
def P879680980902979520.Spec : Prop :=
  ∀ n, P879680980902979520.a n = A383778 n

end A383778

/-! ## A383778.P10614417335094781239

`2*A384243(n+1)/(n+1)`
-/

namespace A383778.P10614417335094781239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A384243 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A383778.P10614417335094781239

namespace A383778

/-- `2*A384243(n+1)/(n+1)` -/
def P10614417335094781239.Spec : Prop :=
  ∀ n, P10614417335094781239.a n = (A383778 n : ℚ)

end A383778

/-! ## A383778.P5996305560294862813

`∑{#}[n, C(n, #)*A060354(#)]`
-/

namespace A383778.P5996305560294862813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A060354 k

end

end A383778.P5996305560294862813

namespace A383778

/-- `∑{#}[n, C(n, #)*A060354(#)]` -/
def P5996305560294862813.Spec : Prop :=
  ∀ n, P5996305560294862813.a n = A383778 n

end A383778

/-!
# A383781: Primes where successively deleting the most significant digit yields a sequence that alternates between a prime and a nonprime at every step until a single-digit number remains.

The programs for A383781, there is no canonical definition to state claims against.
-/

/-! ## A383781.P5461640319149127458

`p?[lcm(11*floor(n/10)-n, ceil(9*n/10))]`
-/

namespace A383781.P5461640319149127458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)) ⌈9 * ((n : ℚ) / 10)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A383781.P5461640319149127458

/-! ## A383781.P13275612223819803955

`p?[lt[A004086(n+2), 40]]`
-/

namespace A383781.P13275612223819803955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A383781.P13275612223819803955

/-! ## A383781.P2078310193095441659

`p?[∑[A174354(A052947(n))]]`
-/

namespace A383781.P2078310193095441659
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174354 (A052947 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A383781.P2078310193095441659

/-! ## A383781.P4334661341384621354

`p?[record[A375548(n)]]`
-/

namespace A383781.P4334661341384621354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375548 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A383781.P4334661341384621354

/-!
# A383782: a(n) is the number of n-digit terms in A383781.

The programs for A383782, there is no canonical definition to state claims against.
-/

/-! ## A383782.P16858381937522085866

`A299634(A151374(n)/A026725(n))`
-/

namespace A383782.P16858381937522085866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299634 (SequenceMachineLib.roundAway ((A151374 n : ℚ) / (A026725 n : ℚ))).toNat

end

end A383782.P16858381937522085866

/-!
# A383783: a(n) = Sum_{k=1..2^n} mu(k) * (floor(2^n/k)^4 - floor((2^n-1)/k)^4).

The programs for A383783, the canonical program `A383783.P9434858666287389407` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383783 has offset 0).

The definition of A383783 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383783.P9434858666287389407

`A344597(2^n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A383783

/-- `A344597(2^n)` -/
def P9434858666287389407.Spec : Prop :=
  ∀ n, P9434858666287389407.a n = A383783 n

theorem P9434858666287389407.correct : P9434858666287389407.Spec := by
  intro n
  simp only [A383783]

end A383783

/-! ## A383783.P2248804677231294145

`Δ[A000918(n)*A134169(n)]`
-/

namespace A383783.P2248804677231294145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n * A134169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A383783.P2248804677231294145

namespace A383783

/-- `Δ[A000918(n)*A134169(n)]` -/
def P2248804677231294145.Spec : Prop :=
  ∀ n, P2248804677231294145.a n = A383783 n

end A383783

/-! ## A383783.P6634347251147533325

`A100171(2^n)`
-/

namespace A383783.P6634347251147533325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100171 (2 ^ n)

end

end A383783.P6634347251147533325

namespace A383783

/-- `A100171(2^n)` -/
def P6634347251147533325.Spec : Prop :=
  ∀ n, P6634347251147533325.a n = A383783 n

end A383783

/-! ## A383783.P12437382899704217129

`record[A344597(A354169(n+1))]`
-/

namespace A383783.P12437382899704217129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344597 (A354169 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A383783.P12437382899704217129

namespace A383783

/-- `record[A344597(A354169(n+1))]` -/
def P12437382899704217129.Spec : Prop :=
  ∀ n, P12437382899704217129.a n = A383783 n

end A383783

/-! ## A383783.P6818672899277946319

`A064412(∑[2^n])`
-/

namespace A383783.P6818672899277946319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064412 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A383783.P6818672899277946319

namespace A383783

/-- `A064412(∑[2^n])` -/
def P6818672899277946319.Spec : Prop :=
  ∀ n, P6818672899277946319.a n = A383783 n

end A383783

/-!
# A383784: Norms of vectors in any regular planar tiling (square or A2 lattice).

The programs for A383784, the canonical program `A383784.P10667840819489389519` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383784 has offset 1).

The definition of A383784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383784.P10667840819489389519

`∪[A000404(1+n), A003136(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A383784

/-- `∪[A000404(1+n), A003136(n+1)]` -/
def P10667840819489389519.Spec : Prop :=
  ∀ n, (P10667840819489389519.a n : ℤ) = A383784 (n + 1)

theorem P10667840819489389519.correct : P10667840819489389519.Spec := by
  intro n
  simp only [A383784, Nat.add_sub_cancel]

end A383784

/-! ## A383784.P14737093035221427095

`∪[A000415(n+1), A003136(n+1)]`
-/

namespace A383784.P14737093035221427095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A383784.P14737093035221427095

namespace A383784

/-- `∪[A000415(n+1), A003136(n+1)]` -/
def P14737093035221427095.Spec : Prop :=
  ∀ n, (P14737093035221427095.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P16953834981621599068

`∪[A001481(1+n), A003136(n+1)]`
-/

namespace A383784.P16953834981621599068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A383784.P16953834981621599068

namespace A383784

/-- `∪[A001481(1+n), A003136(n+1)]` -/
def P16953834981621599068.Spec : Prop :=
  ∀ n, (P16953834981621599068.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P16957640247018345980

`∪[A003136(n+1), A005792(n+1)]`
-/

namespace A383784.P16957640247018345980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005792 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A383784.P16957640247018345980

namespace A383784

/-- `∪[A003136(n+1), A005792(n+1)]` -/
def P16957640247018345980.Spec : Prop :=
  ∀ n, (P16957640247018345980.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P15107689315530091863

`∪[A001481(n+1), A024614(n+1)]`
-/

namespace A383784.P15107689315530091863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A383784.P15107689315530091863

namespace A383784

/-- `∪[A001481(n+1), A024614(n+1)]` -/
def P15107689315530091863.Spec : Prop :=
  ∀ n, (P15107689315530091863.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P9804030861768227619

`comp[A383785(n+1)]`
-/

namespace A383784.P9804030861768227619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A383784.P9804030861768227619

namespace A383784

/-- `comp[A383785(n+1)]` -/
def P9804030861768227619.Spec : Prop :=
  ∀ n, (P9804030861768227619.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P16782287775376931266

`comp[eq[A004016(n), A025426(n)]]`
-/

namespace A383784.P16782287775376931266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A383784.P16782287775376931266

namespace A383784

/-- `comp[eq[A004016(n), A025426(n)]]` -/
def P16782287775376931266.Spec : Prop :=
  ∀ n, (P16782287775376931266.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P17201136227004298464

`comp[eq[A004016(n), A063725(n)]]`
-/

namespace A383784.P17201136227004298464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A383784.P17201136227004298464

namespace A383784

/-- `comp[eq[A004016(n), A063725(n)]]` -/
def P17201136227004298464.Spec : Prop :=
  ∀ n, (P17201136227004298464.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P12992640022423564324

`comp[eq[A033716(n), A037214(n)]]`
-/

namespace A383784.P12992640022423564324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A383784.P12992640022423564324

namespace A383784

/-- `comp[eq[A033716(n), A037214(n)]]` -/
def P12992640022423564324.Spec : Prop :=
  ∀ n, (P12992640022423564324.a n : ℤ) = A383784 (n + 1)

end A383784

/-! ## A383784.P11832619386130813144

`comp[eq[A037214(n), A088534(n)]]`
-/

namespace A383784.P11832619386130813144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A383784.P11832619386130813144

namespace A383784

/-- `comp[eq[A037214(n), A088534(n)]]` -/
def P11832619386130813144.Spec : Prop :=
  ∀ n, (P11832619386130813144.a n : ℤ) = A383784 (n + 1)

end A383784

/-!
# A383785: Numbers not occurring as norms of vectors in any regular planar lattice.

The programs for A383785, the canonical program `A383785.P9174165813630133873` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383785 has offset 1).

The definition of A383785 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383785.P9174165813630133873

`comp[A383784(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A383785

/-- `comp[A383784(n+1)]` -/
def P9174165813630133873.Spec : Prop :=
  ∀ n, (P9174165813630133873.a n : ℤ) = A383785 (n + 1)

theorem P9174165813630133873.correct : P9174165813630133873.Spec := by
  intro n
  simp only [A383785, Nat.add_sub_cancel]

end A383785

/-! ## A383785.P7351509251408668077

`∩[A018825(n+1), A034020(n+1)]`
-/

namespace A383785.P7351509251408668077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383785.P7351509251408668077

namespace A383785

/-- `∩[A018825(n+1), A034020(n+1)]` -/
def P7351509251408668077.Spec : Prop :=
  ∀ n, (P7351509251408668077.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P3083913625947383652

`∩[A022544(n+1), A034020(n+1)]`
-/

namespace A383785.P3083913625947383652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A383785.P3083913625947383652

namespace A383785

/-- `∩[A022544(n+1), A034020(n+1)]` -/
def P3083913625947383652.Spec : Prop :=
  ∀ n, (P3083913625947383652.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P8814989437064466104

`eq[A004016(n), A025426(n)]`
-/

namespace A383785.P8814989437064466104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P8814989437064466104

namespace A383785

/-- `eq[A004016(n), A025426(n)]` -/
def P8814989437064466104.Spec : Prop :=
  ∀ n, (P8814989437064466104.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P4789676296827200445

`eq[A005928(n), A025426(n)]`
-/

namespace A383785.P4789676296827200445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P4789676296827200445

namespace A383785

/-- `eq[A005928(n), A025426(n)]` -/
def P4789676296827200445.Spec : Prop :=
  ∀ n, (P4789676296827200445.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P1719435755570020525

`eq[A005928(n), A037214(n)]`
-/

namespace A383785.P1719435755570020525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P1719435755570020525

namespace A383785

/-- `eq[A005928(n), A037214(n)]` -/
def P1719435755570020525.Spec : Prop :=
  ∀ n, (P1719435755570020525.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P9274077379060774935

`eq[A004016(n), A063725(n)]`
-/

namespace A383785.P9274077379060774935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P9274077379060774935

namespace A383785

/-- `eq[A004016(n), A063725(n)]` -/
def P9274077379060774935.Spec : Prop :=
  ∀ n, (P9274077379060774935.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P11220220828786533838

`eq[A005928(n), A063725(n)]`
-/

namespace A383785.P11220220828786533838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P11220220828786533838

namespace A383785

/-- `eq[A005928(n), A063725(n)]` -/
def P11220220828786533838.Spec : Prop :=
  ∀ n, (P11220220828786533838.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P14619080540694992300

`eq[A033716(n), A037214(n)]`
-/

namespace A383785.P14619080540694992300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033716 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P14619080540694992300

namespace A383785

/-- `eq[A033716(n), A037214(n)]` -/
def P14619080540694992300.Spec : Prop :=
  ∀ n, (P14619080540694992300.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P5783128496587308093

`eq[A037214(n), A088534(n)]`
-/

namespace A383785.P5783128496587308093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088534 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P5783128496587308093

namespace A383785

/-- `eq[A037214(n), A088534(n)]` -/
def P5783128496587308093.Spec : Prop :=
  ∀ n, (P5783128496587308093.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P8085816142505888519

`eq[A037214(n), A097109(n)]`
-/

namespace A383785.P8085816142505888519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P8085816142505888519

namespace A383785

/-- `eq[A037214(n), A097109(n)]` -/
def P8085816142505888519.Spec : Prop :=
  ∀ n, (P8085816142505888519.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P1042318298661697181

`eq[A025426(n), A113062(n)]`
-/

namespace A383785.P1042318298661697181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P1042318298661697181

namespace A383785

/-- `eq[A025426(n), A113062(n)]` -/
def P1042318298661697181.Spec : Prop :=
  ∀ n, (P1042318298661697181.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P8581591790683293186

`eq[A025426(n), A115978(n)]`
-/

namespace A383785.P8581591790683293186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115978 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P8581591790683293186

namespace A383785

/-- `eq[A025426(n), A115978(n)]` -/
def P8581591790683293186.Spec : Prop :=
  ∀ n, (P8581591790683293186.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P7653158325417234111

`eq[A004016(n), A143574(n)]`
-/

namespace A383785.P7653158325417234111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143574 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P7653158325417234111

namespace A383785

/-- `eq[A004016(n), A143574(n)]` -/
def P7653158325417234111.Spec : Prop :=
  ∀ n, (P7653158325417234111.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P10069012304897728712

`eq[A005928(n), A143574(n)]`
-/

namespace A383785.P10069012304897728712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143574 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P10069012304897728712

namespace A383785

/-- `eq[A005928(n), A143574(n)]` -/
def P10069012304897728712.Spec : Prop :=
  ∀ n, (P10069012304897728712.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P7483504491121267880

`eq[A037214(n), A113062(n)]`
-/

namespace A383785.P7483504491121267880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P7483504491121267880

namespace A383785

/-- `eq[A037214(n), A113062(n)]` -/
def P7483504491121267880.Spec : Prop :=
  ∀ n, (P7483504491121267880.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P4761901186065482896

`eq[A037214(n), A115978(n)]`
-/

namespace A383785.P4761901186065482896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115978 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P4761901186065482896

namespace A383785

/-- `eq[A037214(n), A115978(n)]` -/
def P4761901186065482896.Spec : Prop :=
  ∀ n, (P4761901186065482896.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P2688589875254782024

`eq[A037214(n), A119395(n)]`
-/

namespace A383785.P2688589875254782024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P2688589875254782024

namespace A383785

/-- `eq[A037214(n), A119395(n)]` -/
def P2688589875254782024.Spec : Prop :=
  ∀ n, (P2688589875254782024.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P2201019134585706657

`eq[A004016(n), A302771(n)]`
-/

namespace A383785.P2201019134585706657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P2201019134585706657

namespace A383785

/-- `eq[A004016(n), A302771(n)]` -/
def P2201019134585706657.Spec : Prop :=
  ∀ n, (P2201019134585706657.a n : ℤ) = A383785 (n + 1)

end A383785

/-! ## A383785.P13291869732624556623

`eq[A005928(n), A302771(n)]`
-/

namespace A383785.P13291869732624556623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302771 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A383785.P13291869732624556623

namespace A383785

/-- `eq[A005928(n), A302771(n)]` -/
def P13291869732624556623.Spec : Prop :=
  ∀ n, (P13291869732624556623.a n : ℤ) = A383785 (n + 1)

end A383785

/-!
# A383786: Number of polyforms with n cells on the faces of a pentagonal hexecontahedron up to rotation.

The programs for A383786, there is no canonical definition to state claims against.
-/

/-! ## A383786.P3947013313740325140

`A289497(A151162(n))`
-/

namespace A383786.P3947013313740325140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289497 (A151162 n).toNat

end

end A383786.P3947013313740325140

/-! ## A383786.P18307478507413819517

`A289494(A007858(n+2))`
-/

namespace A383786.P18307478507413819517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (A007858 (n + 2)).toNat

end

end A383786.P18307478507413819517

/-! ## A383786.P1907650340195373931

`A106432(A392266(n))+A077285(2*n+3)%A390479(n)`
-/

namespace A383786.P1907650340195373931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A392266 n).toNat + Int.tmod (A077285 (2 * n + 3)) (A390479 n)

end

end A383786.P1907650340195373931

/-!
# A383787: Largest number obtainable by either keeping each decimal digit d in n or replacing it with 9-d.

The programs for A383787, there is no canonical definition to state claims against.
-/

/-! ## A383787.P13091751860040662774

`A061601(A383788(1+n))`
-/

namespace A383787.P13091751860040662774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 (A383788 (1 + n)).toNat

end

end A383787.P13091751860040662774

/-! ## A383787.P1462909276186522452

`A178914(A383788(n+1)+1)`
-/

namespace A383787.P1462909276186522452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178914 (A383788 (n + 1) + 1).toNat

end

end A383787.P1462909276186522452

/-!
# A383788: Smallest number obtainable by either keeping each decimal digit d in n or replacing it with 9-d.

The programs for A383788, there is no canonical definition to state claims against.
-/

/-! ## A383788.P9765023238956137240

`A167831(A167831(1+n))`
-/

namespace A383788.P9765023238956137240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167831 (A167831 (1 + n)).toNat

end

end A383788.P9765023238956137240

/-! ## A383788.P17069657581600024151

`A061601(A383787(1+n))`
-/

namespace A383788.P17069657581600024151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 (A383787 (1 + n)).toNat

end

end A383788.P17069657581600024151

/-! ## A383788.P16775026106990998281

`A178914(A383787(n+1))-1`
-/

namespace A383788.P16775026106990998281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178914 (A383787 (n + 1)).toNat - 1

end

end A383788.P16775026106990998281

/-! ## A383788.P13104713880577511908

`A106747(A118757(2*n+3)%A114315(n+2))`
-/

namespace A383788.P13104713880577511908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106747 (Int.tmod (A118757 (2 * n + 3)) (A114315 (n + 2))).toNat

end

end A383788.P13104713880577511908

/-!
# A383789: a(1) = 1; for n > 1, a(n) is the smallest positive integer not already in the sequence such that it shares at least one digit with a(n-1), and it has a different number of digits from a(n-1).

The programs for A383789, there is no canonical definition to state claims against.
-/

/-! ## A383789.P11258465344839087785

`A185169(A082605(n+1))`
-/

namespace A383789.P11258465344839087785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185169 (A082605 (n + 1)).toNat

end

end A383789.P11258465344839087785

/-!
# A383790: Prime numbers in order of occurrence as substrings in the concatenation of natural numbers 123456789101112....

The programs for A383790, there is no canonical definition to state claims against.
-/

/-! ## A383790.P5672175234023562198

`A006055(A153229(n)+A063987(2*(n+1)))`
-/

namespace A383790.P5672175234023562198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006055 (A153229 n + A063987 (2 * (n + 1))).toNat

end

end A383790.P5672175234023562198

/-!
# A383791: Numerators of the sequence whose Dirichlet convolution with itself yields fourth powers (A000583).

The programs for A383791, there is no canonical definition to state claims against.
-/

/-! ## A383791.P12265266141318739112

`A000005(A000079(n))*A383768(n+1)`
-/

namespace A383791.P12265266141318739112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000079 n).toNat * A383768 (n + 1)

end

end A383791.P12265266141318739112

/-! ## A383791.P48653491925679435

`A000120(A000225(n+1))*A383768(n+1)`
-/

namespace A383791.P48653491925679435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000225 (n + 1)).toNat * A383768 (n + 1)

end

end A383791.P48653491925679435

/-! ## A383791.P11465999681245219104

`A000005(A000244(n))*A383768(n+1)`
-/

namespace A383791.P11465999681245219104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000244 n).toNat * A383768 (n + 1)

end

end A383791.P11465999681245219104

/-! ## A383791.P10465180831511561275

`A032563(A032563(n+1))*A383768(n+1)`
-/

namespace A383791.P10465180831511561275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032563 (A032563 (n + 1)).toNat * A383768 (n + 1)

end

end A383791.P10465180831511561275

/-!
# A383792: Denominators of the sequence whose Dirichlet convolution with itself yields fourth powers (A000583).

The programs for A383792, there is no canonical definition to state claims against.
-/

/-! ## A383792.P13568869060432116608

`A383769((n+1)*A299150(A318651(n+1)))`
-/

namespace A383792.P13568869060432116608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383769 ((n + 1 : ℤ) * A299150 (A318651 (n + 1)).toNat).toNat

end

end A383792.P13568869060432116608

/-!
# A383793: Numerators of Dirichlet g.f.: Sum_{n>=1} a(n)/n^s = zeta(s-1)^(1/3).

The programs for A383793, the canonical program `A383793.P8012503440223215475` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383793 has offset 1).

The definition of A383793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383793.P8012503440223215475

`A038502(n+1)*A256688(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A383793

/-- `A038502(n+1)*A256688(n+1)` -/
def P8012503440223215475.Spec : Prop :=
  ∀ n, P8012503440223215475.a n = A383793 (n + 1)

theorem P8012503440223215475.correct : P8012503440223215475.Spec := by
  intro n
  simp only [A383793, Nat.add_sub_cancel]

end A383793

/-!
# A383794: Denominators of Dirichlet g.f.: Sum_{n>=1} a(n)/n^s = zeta(s-1)^(1/3).

The programs for A383794, the canonical program `A383794.P14355268900012724645` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383794 has offset 1).

The definition of A383794 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A383794.P14355268900012724645

`A256689(n+1)/A038500(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A383794

/-- `A256689(n+1)/A038500(n+1)` -/
def P14355268900012724645.Spec : Prop :=
  ∀ n, P14355268900012724645.a n = (A383794 (n + 1) : ℚ)

end A383794

/-! ## A383794.P1804601399912394809

`A060828(n)*A256689(n+1)/A060828(n+1)`
-/

namespace A383794.P1804601399912394809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060828 n * A256689 (n + 1) : ℚ) / (A060828 (n + 1) : ℚ)

end

end A383794.P1804601399912394809

namespace A383794

/-- `A060828(n)*A256689(n+1)/A060828(n+1)` -/
def P1804601399912394809.Spec : Prop :=
  ∀ n, P1804601399912394809.a n = (A383794 (n + 1) : ℚ)

end A383794

/-!
# A383795: Dirichlet g.f.: zeta(2*s-2) * zeta(s)^2.

The programs for A383795, the canonical program `A383795.P16741410828582272731` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383795 has offset 1).

The definition of A383795 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A383795.P16741410828582272731

`∑{d}[n+1, A001157(gcd(#, (n+1)/#))]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A383795

/-- `∑{d}[n+1, A001157(gcd(#, (n+1)/#))]` -/
def P16741410828582272731.Spec : Prop :=
  ∀ n, P16741410828582272731.a n = A383795 (n + 1)

theorem P16741410828582272731.correct : P16741410828582272731.Spec := by
  intro n
  simp only [A383795, Nat.add_sub_cancel]

end A383795

/-! ## A383795.P3558208371980409772

`∑{d}[n+1, A046951(#)*A008833((n+1)/#)]`
-/

namespace A383795.P3558208371980409772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A008833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P3558208371980409772

namespace A383795

/-- `∑{d}[n+1, A046951(#)*A008833((n+1)/#)]` -/
def P3558208371980409772.Spec : Prop :=
  ∀ n, P3558208371980409772.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P6878868627241894083

`∑{d}[n+1, A010052(#)*A068976((n+1)/#)]`
-/

namespace A383795.P6878868627241894083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A068976 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P6878868627241894083

namespace A383795

/-- `∑{d}[n+1, A010052(#)*A068976((n+1)/#)]` -/
def P6878868627241894083.Spec : Prop :=
  ∀ n, P6878868627241894083.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P15991192800206920610

`∑{d}[n+1, A055210(#)*A069290((n+1)/#)]`
-/

namespace A383795.P15991192800206920610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055210 d * A069290 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P15991192800206920610

namespace A383795

/-- `∑{d}[n+1, A055210(#)*A069290((n+1)/#)]` -/
def P15991192800206920610.Spec : Prop :=
  ∀ n, P15991192800206920610.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P16015603645784179377

`∑{d}[n+1, A007425(#)*A358272((n+1)/#)]`
-/

namespace A383795.P16015603645784179377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007425 d * A358272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P16015603645784179377

namespace A383795

/-- `∑{d}[n+1, A007425(#)*A358272((n+1)/#)]` -/
def P16015603645784179377.Spec : Prop :=
  ∀ n, P16015603645784179377.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P17197706533601517134

`∑{d}[n+1, #*A010052(#)*A000005((n+1)/#)]`
-/

namespace A383795.P17197706533601517134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A010052 d * A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P17197706533601517134

namespace A383795

/-- `∑{d}[n+1, #*A010052(#)*A000005((n+1)/#)]` -/
def P17197706533601517134.Spec : Prop :=
  ∀ n, P17197706533601517134.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P7961179423190940325

`∑{d}[n+1, A035316(#)]`
-/

namespace A383795.P7961179423190940325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035316 d

end

end A383795.P7961179423190940325

namespace A383795

/-- `∑{d}[n+1, A035316(#)]` -/
def P7961179423190940325.Spec : Prop :=
  ∀ n, P7961179423190940325.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P14812962537457056485

`∑{d}[n+1, A008833(#)*A046951((n+1)/#)]`
-/

namespace A383795.P14812962537457056485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008833 d * A046951 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P14812962537457056485

namespace A383795

/-- `∑{d}[n+1, A008833(#)*A046951((n+1)/#)]` -/
def P14812962537457056485.Spec : Prop :=
  ∀ n, P14812962537457056485.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P11294884751358461811

`∑{d}[n+1, A000203(#)*A061020((n+1)/#)]`
-/

namespace A383795.P11294884751358461811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A061020 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P11294884751358461811

namespace A383795

/-- `∑{d}[n+1, A000203(#)*A061020((n+1)/#)]` -/
def P11294884751358461811.Spec : Prop :=
  ∀ n, P11294884751358461811.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P2583133115178924486

`∑{d}[n+1, A007429(#)*A061019((n+1)/#)]`
-/

namespace A383795.P2583133115178924486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007429 d * A061019 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P2583133115178924486

namespace A383795

/-- `∑{d}[n+1, A007429(#)*A061019((n+1)/#)]` -/
def P2583133115178924486.Spec : Prop :=
  ∀ n, P2583133115178924486.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P13803605490988912022

`∑{d}[n+1, A007430(#)*A158523((n+1)/#)]`
-/

namespace A383795.P13803605490988912022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007430 d * A158523 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P13803605490988912022

namespace A383795

/-- `∑{d}[n+1, A007430(#)*A158523((n+1)/#)]` -/
def P13803605490988912022.Spec : Prop :=
  ∀ n, P13803605490988912022.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P7277512001237818661

`∑{d}[n+1, A076792(#)*A198286((n+1)/#)]`
-/

namespace A383795.P7277512001237818661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A076792 d * A198286 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P7277512001237818661

namespace A383795

/-- `∑{d}[n+1, A076792(#)*A198286((n+1)/#)]` -/
def P7277512001237818661.Spec : Prop :=
  ∀ n, P7277512001237818661.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P4940176919303308884

`∑{d}[n+1, A034761(#)*A298473((n+1)/#)]`
-/

namespace A383795.P4940176919303308884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034761 d * A298473 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P4940176919303308884

namespace A383795

/-- `∑{d}[n+1, A034761(#)*A298473((n+1)/#)]` -/
def P4940176919303308884.Spec : Prop :=
  ∀ n, P4940176919303308884.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P9692617053610538713

`∑{d}[n+1, A038712(#)*A300853((n+1)/#)]`
-/

namespace A383795.P9692617053610538713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038712 d * A300853 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P9692617053610538713

namespace A383795

/-- `∑{d}[n+1, A038712(#)*A300853((n+1)/#)]` -/
def P9692617053610538713.Spec : Prop :=
  ∀ n, P9692617053610538713.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P11677105307000521633

`∑{d}[n+1, A008966(#)*A401085((n+1)/#)]`
-/

namespace A383795.P11677105307000521633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A401085 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P11677105307000521633

namespace A383795

/-- `∑{d}[n+1, A008966(#)*A401085((n+1)/#)]` -/
def P11677105307000521633.Spec : Prop :=
  ∀ n, P11677105307000521633.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P5970028894606393761

`∑{d}[n+1, A300909(#)*A370239((n+1)/#)]`
-/

namespace A383795.P5970028894606393761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A300909 d * A370239 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P5970028894606393761

namespace A383795

/-- `∑{d}[n+1, A300909(#)*A370239((n+1)/#)]` -/
def P5970028894606393761.Spec : Prop :=
  ∀ n, P5970028894606393761.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P9401998826574342521

`∑{d}[n+1, A323921(#)*A360159((n+1)/#)]`
-/

namespace A383795.P9401998826574342521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A323921 d * A360159 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P9401998826574342521

namespace A383795

/-- `∑{d}[n+1, A323921(#)*A360159((n+1)/#)]` -/
def P9401998826574342521.Spec : Prop :=
  ∀ n, P9401998826574342521.a n = A383795 (n + 1)

end A383795

/-! ## A383795.P7932234725838574407

`∑{d}[n+1, A358347(#)*A361793((n+1)/#)]`
-/

namespace A383795.P7932234725838574407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A358347 d * A361793 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A383795.P7932234725838574407

namespace A383795

/-- `∑{d}[n+1, A358347(#)*A361793((n+1)/#)]` -/
def P7932234725838574407.Spec : Prop :=
  ∀ n, P7932234725838574407.a n = A383795 (n + 1)

end A383795

/-!
# A383797: a(n) = 10*binomial(n,5) + 4*binomial(n,3) + n.

The programs for A383797, the canonical program `A383797.P4684990636784939626` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A383797 has offset 0).

The definition of A383797 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*C(n, 5)+4*C(n, 3)+n` (program `A383797.P4684990636784939626`, by `A383797.P4684990636784939626.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A383797.P4684990636784939626

`10*C(n, 5)+4*C(n, 3)+n`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A383797

/-- `10*C(n, 5)+4*C(n, 3)+n` -/
def P4684990636784939626.Spec : Prop :=
  ∀ n, (P4684990636784939626.a n : ℤ) = A383797 n

theorem P4684990636784939626.correct : P4684990636784939626.Spec := by
  intro n
  simp only [A383797]

end A383797

/-! ## A383797.P12244433622115653798

`ogf((x-4x^2+10x^3-12x^4+15x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A383797.P12244433622115653798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, 10, -12, 15] [1, -6, 15, -20, 15, -6, 1] n

end

end A383797.P12244433622115653798

namespace A383797

/-- `ogf((x-4x^2+10x^3-12x^4+15x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12244433622115653798.Spec : Prop :=
  ∀ n, P12244433622115653798.a n = A383797 n

/-- Found by the tactic `generating_function`. -/
theorem P12244433622115653798.correct : P12244433622115653798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A383797, Nat.add_sub_cancel, A383797.P12244433622115653798.a, A383797.P4684990636784939626.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A383797

/-! ## A383797.P8056900417639483466

`A329673(n)-A000120(A000670(n))`
-/

namespace A383797.P8056900417639483466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329673 n - A000120 (A000670 n).toNat

end

end A383797.P8056900417639483466

namespace A383797

/-- `A329673(n)-A000120(A000670(n))` -/
def P8056900417639483466.Spec : Prop :=
  ∀ n, P8056900417639483466.a n = A383797 n

end A383797

