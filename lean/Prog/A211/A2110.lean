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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A211000: Coordinates (x,y) of the endpoint of a structure (or curve) formed by Q-toothpicks in which the inflection points are the prime numbers A000040.

The programs for A211000, there is no canonical definition to state claims against.
-/

/-! ## A211000.P3625085641209569926

`A047742(n+2)-A334796(A287904(n))`
-/

namespace A211000.P3625085641209569926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047742 (n + 2) - A334796 (A287904 n).toNat

end

end A211000.P3625085641209569926

/-!
# A211001: Numbers congruent to 2 in the structure of A211000.

The programs for A211001, there is no canonical definition to state claims against.
-/

/-! ## A211001.P2720698529400987363

`eq[A004532(n), A211011(n)]`
-/

namespace A211001.P2720698529400987363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004532 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211001.P2720698529400987363

/-! ## A211001.P13742384938531021948

`eq[A004534(n), A211011(n)]`
-/

namespace A211001.P13742384938531021948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004534 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211001.P13742384938531021948

/-! ## A211001.P2236911943341482991

`eq[A008434(n), A211011(n)]`
-/

namespace A211001.P2236911943341482991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008434 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211001.P2236911943341482991

/-! ## A211001.P17227936542724588956

`eq[A014017(n), A211011(n)]`
-/

namespace A211001.P17227936542724588956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211001.P17227936542724588956

/-! ## A211001.P10386258541993445141

`eq[A035444(n), A211011(n)]`
-/

namespace A211001.P10386258541993445141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211001.P10386258541993445141

/-!
# A211002: Numbers congruent to 3 in the structure (or curve) of A211000.

The programs for A211002, there is no canonical definition to state claims against.
-/

/-! ## A211002.P18188671411402114256

`eq[0, A211011(n)+1]`
-/

namespace A211002.P18188671411402114256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A211002.P18188671411402114256

/-! ## A211002.P14185923359420071626

`eq[A033999(n), A211011(n)]`
-/

namespace A211002.P14185923359420071626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211002.P14185923359420071626

/-! ## A211002.P7901670925938419641

`eq[A081729(n), A211011(n)]`
-/

namespace A211002.P7901670925938419641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211002.P7901670925938419641

/-! ## A211002.P8917908693992061286

`eq[A211011(n), A260196(n)]`
-/

namespace A211002.P8917908693992061286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211002.P8917908693992061286

/-! ## A211002.P12848764781889630765

`eq[A211011(n), A260148(A211011(n)²)]`
-/

namespace A211002.P12848764781889630765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260148 (A211011 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211002.P12848764781889630765

/-!
# A211003: Primes congruent to 3 in the structure (or curve) of A211000.

The programs for A211003, there is no canonical definition to state claims against.
-/

/-! ## A211003.P12535490777307302221

`p?[A211002(n+1)]`
-/

namespace A211003.P12535490777307302221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A211003.P12535490777307302221

/-! ## A211003.P8008265043255680457

`eq[A211011(n), A260148(n)]`
-/

namespace A211003.P8008265043255680457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260148 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A211003.P8008265043255680457

/-! ## A211003.P3030596260989214856

`record[A020639(A211002(n+2))]`
-/

namespace A211003.P3030596260989214856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A211002 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211003.P3030596260989214856

/-! ## A211003.P4632749846122252183

`filter[A211002(n+1), A010051(#)]`
-/

namespace A211003.P4632749846122252183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A211003.P4632749846122252183

/-! ## A211003.P16161766212318146581

`filter[A211002(n+1), A032741(#)]`
-/

namespace A211003.P16161766212318146581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A032741 (f1 j).toNat = 1) n)

end

end A211003.P16161766212318146581

/-!
# A211004: Number of distinct regions in the set of partitions of n.

The programs for A211004, the canonical program `A211004.P16854945816788444723` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211004 has offset 1).

The definition of A211004 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211004.P5583949562511887520

`∑[∑[char[3*n]]]`
-/

namespace A211004.P5583949562511887520
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P5583949562511887520

namespace A211004

/-- `∑[∑[char[3*n]]]` -/
def P5583949562511887520.Spec : Prop :=
  ∀ n, (P5583949562511887520.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P16854945816788444723

`floor(C(3+n, 2)/3)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211004

/-- `floor(C(3+n, 2)/3)` -/
def P16854945816788444723.Spec : Prop :=
  ∀ n, P16854945816788444723.a n = A211004 (n + 1)

theorem P16854945816788444723.correct : P16854945816788444723.Spec := by
  intro n
  simp only [A211004, Nat.add_sub_cancel]

end A211004

/-! ## A211004.P13927577726918782873

`round(C(3+n, 2)/3)`
-/

namespace A211004.P13927577726918782873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (3 + n) 2 : ℚ) / 3)

end

end A211004.P13927577726918782873

namespace A211004

/-- `round(C(3+n, 2)/3)` -/
def P13927577726918782873.Spec : Prop :=
  ∀ n, P13927577726918782873.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P14655401214738808290

`ceil(cot(3/∑[n+2]))`
-/

namespace A211004.P14655401214738808290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (3 / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) : ℝ)⌉

end

end A211004.P14655401214738808290

namespace A211004

/-- `ceil(cot(3/∑[n+2]))` -/
def P14655401214738808290.Spec : Prop :=
  ∀ n, P14655401214738808290.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P8376739834860983379

`∑[comp[lcm(4, n)]]-∑[n]`
-/

namespace A211004.P8376739834860983379
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A211004.P8376739834860983379

namespace A211004

/-- `∑[comp[lcm(4, n)]]-∑[n]` -/
def P8376739834860983379.Spec : Prop :=
  ∀ n, P8376739834860983379.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P17780386277275805214

`∑[∑[gcd(3, n)-1]]/2`
-/

namespace A211004.P17780386277275805214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 3 n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A211004.P17780386277275805214

namespace A211004

/-- `∑[∑[gcd(3, n)-1]]/2` -/
def P17780386277275805214.Spec : Prop :=
  ∀ n, P17780386277275805214.a n = (A211004 (n + 1) : ℚ)

end A211004

/-! ## A211004.P3223856742121230300

`ogf(1/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A211004.P3223856742121230300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 1, -1, 2, -1] n

end

end A211004.P3223856742121230300

namespace A211004

/-- `ogf(1/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P3223856742121230300.Spec : Prop :=
  ∀ n, P3223856742121230300.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P7499882372352909924

`∑[a(n-3)+1]` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A211004.P7499882372352909924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  f1 (n - 3) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P7499882372352909924

namespace A211004

/-- `∑[a(n-3)+1]` -/
def P7499882372352909924.Spec : Prop :=
  ∀ n, (P7499882372352909924.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P4119680293385206516

`ceil((C(n+3, 2)-1)/3)`
-/

namespace A211004.P4119680293385206516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose (n + 3) 2 : ℤ) - 1 : ℚ) / 3⌉

end

end A211004.P4119680293385206516

namespace A211004

/-- `ceil((C(n+3, 2)-1)/3)` -/
def P4119680293385206516.Spec : Prop :=
  ∀ n, P4119680293385206516.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P13818376841264494673

`∑[∑[abs(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A211004.P13818376841264494673
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P13818376841264494673

namespace A211004

/-- `∑[∑[abs(a(n-3))]]` -/
def P13818376841264494673.Spec : Prop :=
  ∀ n, (P13818376841264494673.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P2597272678907598874

`∑[∑[a(n-3)²]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A211004.P2597272678907598874
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 3) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P2597272678907598874

namespace A211004

/-- `∑[∑[a(n-3)²]]` -/
def P2597272678907598874.Spec : Prop :=
  ∀ n, (P2597272678907598874.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P16330030556109689313

`∑[∑[sqrt(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A211004.P16330030556109689313
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  Real.sqrt (f2 (n - 3))

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P16330030556109689313

namespace A211004

/-- `∑[∑[sqrt(a(n-3))]]` -/
def P16330030556109689313.Spec : Prop :=
  ∀ n, P16330030556109689313.a n = (A211004 (n + 1) : ℝ)

end A211004

/-! ## A211004.P108670014396274029

`∑[∑[dr(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A211004.P108670014396274029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P108670014396274029

namespace A211004

/-- `∑[∑[dr(a(n-3))]]` -/
def P108670014396274029.Spec : Prop :=
  ∀ n, (P108670014396274029.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P6719199500728286348

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A211004.P6719199500728286348
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P6719199500728286348

namespace A211004

/-- `∑[∑[floor(a(n-3))]]` -/
def P6719199500728286348.Spec : Prop :=
  ∀ n, (P6719199500728286348.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P7479651011871576477

`∑[∑[ceil(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A211004.P7479651011871576477
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P7479651011871576477

namespace A211004

/-- `∑[∑[ceil(a(n-3))]]` -/
def P7479651011871576477.Spec : Prop :=
  ∀ n, (P7479651011871576477.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P12439982911885220113

`∑[∑[round(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=0`

`round` is left out, it is the identity on integers.
-/

namespace A211004.P12439982911885220113
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211004.P12439982911885220113

namespace A211004

/-- `∑[∑[round(a(n-3))]]` -/
def P12439982911885220113.Spec : Prop :=
  ∀ n, (P12439982911885220113.a n : ℤ) = A211004 (n + 1)

end A211004

/-! ## A211004.P6200531821252232535

`floor(lcm(n+2, n+3)/6)`
-/

namespace A211004.P6200531821252232535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm (n + 2) (n + 3) : ℚ) / 6⌋

end

end A211004.P6200531821252232535

namespace A211004

/-- `floor(lcm(n+2, n+3)/6)` -/
def P6200531821252232535.Spec : Prop :=
  ∀ n, P6200531821252232535.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P17730795559465790099

`∑[n+3-n%3]/3`
-/

namespace A211004.P17730795559465790099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - ((n % 3 : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A211004.P17730795559465790099

namespace A211004

/-- `∑[n+3-n%3]/3` -/
def P17730795559465790099.Spec : Prop :=
  ∀ n, P17730795559465790099.a n = (A211004 (n + 1) : ℚ)

end A211004

/-! ## A211004.P7120722161332587020

`record[floor((5/2-n)²/6)]`
-/

namespace A211004.P7120722161332587020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((5 : ℚ) / 2 - (n : ℚ)) ^ 2 / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211004.P7120722161332587020

namespace A211004

/-- `record[floor((5/2-n)²/6)]` -/
def P7120722161332587020.Spec : Prop :=
  ∀ n, P7120722161332587020.a n = A211004 (n + 1)

end A211004

/-! ## A211004.P5479045087212922798

`a(n-3)+1+n` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A211004.P5479045087212922798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 3) + 1 + n

end

end A211004.P5479045087212922798

namespace A211004

/-- `a(n-3)+1+n` -/
def P5479045087212922798.Spec : Prop :=
  ∀ n, (P5479045087212922798.a n : ℤ) = A211004 (n + 1)

end A211004

/-!
# A211005: Pair (i, j) where i = number of adjacent nonprimes and j = number of adjacent primes.

The programs for A211005, the canonical program `A211005.P5330250249772574894` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211005 has offset 1).

The definition of A211005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211005.P5330250249772574894

`runs[A005171(1+n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A211005

/-- `runs[A005171(1+n)]` -/
def P5330250249772574894.Spec : Prop :=
  ∀ n, (P5330250249772574894.a n : ℤ) = A211005 (n + 1)

theorem P5330250249772574894.correct : P5330250249772574894.Spec := by
  intro n
  simp only [A211005, Nat.add_sub_cancel]

end A211005

/-! ## A211005.P2911371205329574650

`runs[A010051(1+n)]`
-/

namespace A211005.P2911371205329574650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P2911371205329574650

namespace A211005

/-- `runs[A010051(1+n)]` -/
def P2911371205329574650.Spec : Prop :=
  ∀ n, (P2911371205329574650.a n : ℤ) = A211005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2911371205329574650.correct : P2911371205329574650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211005] [A211005.P2911371205329574650.f1, A211005.P2911371205329574650.a, A211005.P5330250249772574894.f1, A211005.P5330250249772574894.a] [A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A211005

/-! ## A211005.P12847279930195349412

`runs[A029833(n+1)]`
-/

namespace A211005.P12847279930195349412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029833 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P12847279930195349412

namespace A211005

/-- `runs[A029833(n+1)]` -/
def P12847279930195349412.Spec : Prop :=
  ∀ n, (P12847279930195349412.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P12571175297582754488

`runs[A292936(n+1)]`
-/

namespace A211005.P12571175297582754488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292936 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P12571175297582754488

namespace A211005

/-- `runs[A292936(n+1)]` -/
def P12571175297582754488.Spec : Prop :=
  ∀ n, (P12571175297582754488.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P8484399199029211658

`runs[A324642(n+1)]`
-/

namespace A211005.P8484399199029211658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324642 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P8484399199029211658

namespace A211005

/-- `runs[A324642(n+1)]` -/
def P8484399199029211658.Spec : Prop :=
  ∀ n, (P8484399199029211658.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P10203142936056192218

`runs[C(2, A000005(n+1))]`
-/

namespace A211005.P10203142936056192218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P10203142936056192218

namespace A211005

/-- `runs[C(2, A000005(n+1))]` -/
def P10203142936056192218.Spec : Prop :=
  ∀ n, (P10203142936056192218.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P21458020287600039

`runs[ceil(atan(A001222(n+1)))]`
-/

namespace A211005.P21458020287600039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (A001222 (n + 1) : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P21458020287600039

namespace A211005

/-- `runs[ceil(atan(A001222(n+1)))]` -/
def P21458020287600039.Spec : Prop :=
  ∀ n, (P21458020287600039.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P11361675352251663634

`runs[C(2, A001222(2*(n+1)))]`
-/

namespace A211005.P11361675352251663634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A001222 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P11361675352251663634

namespace A211005

/-- `runs[C(2, A001222(2*(n+1)))]` -/
def P11361675352251663634.Spec : Prop :=
  ∀ n, (P11361675352251663634.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P10126426664504224745

`runs[C(n+2, A000203(n+1))]`
-/

namespace A211005.P10126426664504224745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) (A000203 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P10126426664504224745

namespace A211005

/-- `runs[C(n+2, A000203(n+1))]` -/
def P10126426664504224745.Spec : Prop :=
  ∀ n, (P10126426664504224745.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P13376044721488055736

`runs[round(A006530(n+1)/(n+3))]`
-/

namespace A211005.P13376044721488055736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A006530 (n + 1) : ℚ) / (n + 3 : ℚ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P13376044721488055736

namespace A211005

/-- `runs[round(A006530(n+1)/(n+3))]` -/
def P13376044721488055736.Spec : Prop :=
  ∀ n, (P13376044721488055736.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P6615189114826395733

`runs[round(A020639(n+1)/(n+3))]`
-/

namespace A211005.P6615189114826395733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020639 (n + 1) : ℚ) / (n + 3 : ℚ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P6615189114826395733

namespace A211005

/-- `runs[round(A020639(n+1)/(n+3))]` -/
def P6615189114826395733.Spec : Prop :=
  ∀ n, (P6615189114826395733.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P4296941294465598573

`runs[A263013(A000005(n+1))]`
-/

namespace A211005.P4296941294465598573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263013 (A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P4296941294465598573

namespace A211005

/-- `runs[A263013(A000005(n+1))]` -/
def P4296941294465598573.Spec : Prop :=
  ∀ n, (P4296941294465598573.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P18245150806453909172

`runs[and(2, A000005(n+1)*A008683(n+1))]`
-/

namespace A211005.P18245150806453909172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000005 (n + 1) * A008683 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P18245150806453909172

namespace A211005

/-- `runs[and(2, A000005(n+1)*A008683(n+1))]` -/
def P18245150806453909172.Spec : Prop :=
  ∀ n, (P18245150806453909172.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P685667113482966576

`runs[A056171(2*n+1)-A056171(2*(n+1))]`
-/

namespace A211005.P685667113482966576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (2 * n + 1) - A056171 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P685667113482966576

namespace A211005

/-- `runs[A056171(2*n+1)-A056171(2*(n+1))]` -/
def P685667113482966576.Spec : Prop :=
  ∀ n, (P685667113482966576.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P14917176311100332978

`runs[A064911(2*(n+1))]`
-/

namespace A211005.P14917176311100332978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P14917176311100332978

namespace A211005

/-- `runs[A064911(2*(n+1))]` -/
def P14917176311100332978.Spec : Prop :=
  ∀ n, (P14917176311100332978.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P5084672747932456632

`runs[abs(A129950(n+1))]`
-/

namespace A211005.P5084672747932456632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A129950 (n + 1)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P5084672747932456632

namespace A211005

/-- `runs[abs(A129950(n+1))]` -/
def P5084672747932456632.Spec : Prop :=
  ∀ n, (P5084672747932456632.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P5625935801107865823

`runs[n²*A096501(n+1)]`
-/

namespace A211005.P5625935801107865823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A096501 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P5625935801107865823

namespace A211005

/-- `runs[n²*A096501(n+1)]` -/
def P5625935801107865823.Spec : Prop :=
  ∀ n, (P5625935801107865823.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P5910684441289428942

`runs[ceil(atan(∑{e}[n+1, #]))]`
-/

namespace A211005.P5910684441289428942
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P5910684441289428942

namespace A211005

/-- `runs[ceil(atan(∑{e}[n+1, #]))]` -/
def P5910684441289428942.Spec : Prop :=
  ∀ n, (P5910684441289428942.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P11914225935664760001

`runs[round(acot(∑{e}[n+1, #]))]`
-/

namespace A211005.P11914225935664760001
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P11914225935664760001

namespace A211005

/-- `runs[round(acot(∑{e}[n+1, #]))]` -/
def P11914225935664760001.Spec : Prop :=
  ∀ n, (P11914225935664760001.a n : ℤ) = A211005 (n + 1)

end A211005

/-! ## A211005.P6769526733152264553

`runs[∑{p}[n+1, val(#, n+1)]]`
-/

namespace A211005.P6769526733152264553
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211005.P6769526733152264553

namespace A211005

/-- `runs[∑{p}[n+1, val(#, n+1)]]` -/
def P6769526733152264553.Spec : Prop :=
  ∀ n, (P6769526733152264553.a n : ℤ) = A211005 (n + 1)

end A211005

/-!
# A211006: Pair (n,p) where n is the sum of adjacent nonprimes and p is the sum of adjacent primes.

The programs for A211006, there is no canonical definition to state claims against.
-/

/-! ## A211006.P12546809331194657223

`runs[A143536(n+1)]`
-/

namespace A211006.P12546809331194657223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143536 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211006.P12546809331194657223

/-! ## A211006.P7117304390374390048

`runs[A143544(n+1)]`
-/

namespace A211006.P7117304390374390048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143544 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A211006.P7117304390374390048

/-! ## A211006.P4053729654812220684

`Δ[A147846(n+1)-C(2, n²)]`
-/

namespace A211006.P4053729654812220684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147846 (n + 1) - (Nat.choose 2 (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211006.P4053729654812220684

/-! ## A211006.P1607376723206598237

`A109921(2-A260196(n)+n)`
-/

namespace A211006.P1607376723206598237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109921 (2 - A260196 n + (n : ℤ)).toNat

end

end A211006.P1607376723206598237

/-! ## A211006.P3135000339176390105

`Δ[A147846(n+1)-A130706(n)]`
-/

namespace A211006.P3135000339176390105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147846 (n + 1) - A130706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211006.P3135000339176390105

/-! ## A211006.P10745375056456145265

`Δ[A147846(n+1)-A134824(n)]`
-/

namespace A211006.P10745375056456145265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147846 (n + 1) - A134824 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211006.P10745375056456145265

/-! ## A211006.P4951981342967107825

`A147846(n+2)-A147846(n%a(n-1)+1)` with `a(0)=1`
-/

namespace A211006.P4951981342967107825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A147846 (n + 2) - A147846 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A211006.P4951981342967107825

/-! ## A211006.P16966202674060068623

`A000007(n)+Δ[A288469(A147846(n+1))]`
-/

namespace A211006.P16966202674060068623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (A147846 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A211006.P16966202674060068623

/-!
# A211007: Surface area of the first n faces of the structure mentioned in A211006.

The programs for A211007, there is no canonical definition to state claims against.
-/

/-! ## A211007.P3441322934919669848

`C(p?[or(1, n)]-floor(cos(2)^n), 2)`
-/

namespace A211007.P3441322934919669848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - ⌊Real.cos (2 : ℝ) ^ n⌋).toNat 2

end

end A211007.P3441322934919669848

/-! ## A211007.P15121155076679342559

`∑[A211006(1+n)]`
-/

namespace A211007.P15121155076679342559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211006 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211007.P15121155076679342559

/-! ## A211007.P2235011868039959142

`C(A111688(n+1), 2)`
-/

namespace A211007.P2235011868039959142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A111688 (n + 1)).toNat 2

end

end A211007.P2235011868039959142

/-! ## A211007.P3709477289986467584

`∑[runs[A143536(n+1)]]`
-/

namespace A211007.P3709477289986467584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143536 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211007.P3709477289986467584

/-! ## A211007.P17065310137134993867

`∑[runs[A143544(n+1)]]`
-/

namespace A211007.P17065310137134993867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143544 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211007.P17065310137134993867

/-!
# A211009: Triangle read by rows: T(n,k) = number of cells in the k-column of the n-th region of j in the list of colexicographically ordered partitions of j, if 1<=n<=A000041(j), 1<=k<=A141285(n).

The programs for A211009, there is no canonical definition to state claims against.
-/

/-! ## A211009.P8562953142260150378

`gcd(A047878(n), A096859(A119766(n+1)))`
-/

namespace A211009.P8562953142260150378
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A047878 n) (A096859 (A119766 (n + 1)).toNat)

end

end A211009.P8562953142260150378

/-!
# A211010: Value on the axis "x" of the endpoint of the structure of A211000 at n-th stage.

The programs for A211010, the canonical program `A211010.P6474418905751734875` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211010 has offset 0).

The definition of A211010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211010.P6474418905751734875

`ogf((x+x^2+2x^3+2x^4)/(1-x+x^2-x^3))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211010

/-- `ogf((x+x^2+2x^3+2x^4)/(1-x+x^2-x^3))` -/
def P6474418905751734875.Spec : Prop :=
  ∀ n, P6474418905751734875.a n = A211010 n

theorem P6474418905751734875.correct : P6474418905751734875.Spec := by
  intro n
  simp only [A211010]

end A211010

/-!
# A211011: Value on the axis "y" of the endpoint of the structure (or curve) of A211000 at n-th stage.

The programs for A211011, there is no canonical definition to state claims against.
-/

/-! ## A211011.P13705340485367511306

`A211000(Δ[n²])`
-/

namespace A211011.P13705340485367511306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211000 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A211011.P13705340485367511306

/-!
# A211012: Total area of all squares and rectangles after 2^n stages in the toothpick structure of A139250, assuming the toothpicks have length 2.

The programs for A211012, the canonical program `A211012.P17370443621923581390` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211012 has offset 0).

The definition of A211012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211012.P3092417464213562640

`ogf(8x^2/(1-6x+8x^2))`
-/

namespace A211012.P3092417464213562640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8] [1, -6, 8] n

end

end A211012.P3092417464213562640

namespace A211012

/-- `ogf(8x^2/(1-6x+8x^2))` -/
def P3092417464213562640.Spec : Prop :=
  ∀ n, P3092417464213562640.a n = A211012 n

/-- Found by the tactic `generating_function`. -/
theorem P3092417464213562640.correct : P3092417464213562640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211012, Nat.add_sub_cancel, A211012.P3092417464213562640.a, A211012.P17370443621923581390.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211012

/-! ## A211012.P17370443621923581390

`6*a(n-1)-8*a(n-2)` with `a(0)=0, a(1)=0, a(2)=8`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211012

/-- `6*a(n-1)-8*a(n-2)` -/
def P17370443621923581390.Spec : Prop :=
  ∀ n, P17370443621923581390.a n = A211012 n

theorem P17370443621923581390.correct : P17370443621923581390.Spec := by
  intro n
  simp only [A211012]

end A211012

/-! ## A211012.P9415004891813818764

`and((1-2^n)², -2)`
-/

namespace A211012.P9415004891813818764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((1 - (2 ^ n : ℤ)) ^ 2) (-2)

end

end A211012.P9415004891813818764

namespace A211012

/-- `and((1-2^n)², -2)` -/
def P9415004891813818764.Spec : Prop :=
  ∀ n, P9415004891813818764.a n = A211012 n

end A211012

/-! ## A211012.P6104476054089524033

`or(1, -2^n)²-1`
-/

namespace A211012.P6104476054089524033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(2 ^ n : ℤ)) ^ 2 - 1

end

end A211012.P6104476054089524033

namespace A211012

/-- `or(1, -2^n)²-1` -/
def P6104476054089524033.Spec : Prop :=
  ∀ n, P6104476054089524033.a n = A211012 n

end A211012

/-! ## A211012.P14709873661172708139

`xor(1, or(1, -2^n)²)`
-/

namespace A211012.P14709873661172708139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.lor 1 (-(2 ^ n : ℤ)) ^ 2)

end

end A211012.P14709873661172708139

namespace A211012

/-- `xor(1, or(1, -2^n)²)` -/
def P14709873661172708139.Spec : Prop :=
  ∀ n, P14709873661172708139.a n = A211012 n

end A211012

/-! ## A211012.P9275489251030396604

`8*C(ceil(2^(n-1)), 2)`
-/

namespace A211012.P9275489251030396604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat 2

end

end A211012.P9275489251030396604

namespace A211012

/-- `8*C(ceil(2^(n-1)), 2)` -/
def P9275489251030396604.Spec : Prop :=
  ∀ n, (P9275489251030396604.a n : ℤ) = A211012 n

end A211012

/-! ## A211012.P1676359049706677744

`xor(1, (ceil(acot(n))-2^n)²)`
-/

namespace A211012.P1676359049706677744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((⌈SequenceMachineLib.acot (n : ℝ)⌉ - (2 ^ n : ℤ)) ^ 2)

end

end A211012.P1676359049706677744

namespace A211012

/-- `xor(1, (ceil(acot(n))-2^n)²)` -/
def P1676359049706677744.Spec : Prop :=
  ∀ n, P1676359049706677744.a n = A211012 n

end A211012

/-! ## A211012.P12779486128988428905

`lcm(2, 4^n)-2^(n+1)`
-/

namespace A211012.P12779486128988428905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (4 ^ n) : ℤ) - (2 ^ (n + 1) : ℤ)

end

end A211012.P12779486128988428905

namespace A211012

/-- `lcm(2, 4^n)-2^(n+1)` -/
def P12779486128988428905.Spec : Prop :=
  ∀ n, P12779486128988428905.a n = A211012 n

end A211012

/-! ## A211012.P1906580780993151369

`(2^n-2)*and(-2, 2^n)`
-/

namespace A211012.P1906580780993151369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - 2) * Int.land (-2) (2 ^ n : ℤ)

end

end A211012.P1906580780993151369

namespace A211012

/-- `(2^n-2)*and(-2, 2^n)` -/
def P1906580780993151369.Spec : Prop :=
  ∀ n, P1906580780993151369.a n = A211012 n

end A211012

/-! ## A211012.P13348105902576277663

`∑[2*a(n-1)]²-1` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A211012.P13348105902576277663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 1

end

end A211012.P13348105902576277663

namespace A211012

/-- `∑[2*a(n-1)]²-1` -/
def P13348105902576277663.Spec : Prop :=
  ∀ n, P13348105902576277663.a n = A211012 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13348105902576277663.correct : P13348105902576277663.Spec := by
  sequence_tactic Tactics.keepers_merged [A211012] [A211012.P13348105902576277663.f1, A211012.P13348105902576277663.a, A211012.P17370443621923581390.a] []

end A211012

/-! ## A211012.P422392714279886054

`(4^n-2^(n+1))%(4^n)`
-/

namespace A211012.P422392714279886054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((4 ^ n : ℤ) - (2 ^ (n + 1) : ℤ)) (4 ^ n : ℤ)

end

end A211012.P422392714279886054

namespace A211012

/-- `(4^n-2^(n+1))%(4^n)` -/
def P422392714279886054.Spec : Prop :=
  ∀ n, P422392714279886054.a n = A211012 n

end A211012

/-! ## A211012.P15611578236911152338

`2^(n+1)+4*a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A211012.P15611578236911152338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  2 ^ (n + 1) + 4 * a (n - 1)

end

end A211012.P15611578236911152338

namespace A211012

/-- `2^(n+1)+4*a(n-1)` -/
def P15611578236911152338.Spec : Prop :=
  ∀ n, (P15611578236911152338.a n : ℤ) = A211012 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15611578236911152338.correct : P15611578236911152338.Spec := by
  sequence_tactic Tactics.keepers_merged [A211012] [A211012.P15611578236911152338.a, A211012.P17370443621923581390.a] []

end A211012

/-! ## A211012.P13593232081264582695

`∑{#}[n-2, 2^(#+2)*2^(n-1)]`
-/

namespace A211012.P13593232081264582695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 ^ (k + 2) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A211012.P13593232081264582695

namespace A211012

/-- `∑{#}[n-2, 2^(#+2)*2^(n-1)]` -/
def P13593232081264582695.Spec : Prop :=
  ∀ n, P13593232081264582695.a n = (A211012 n : ℚ)

end A211012

/-! ## A211012.P11573730635816348904

`A255047(n)²-1`
-/

namespace A211012.P11573730635816348904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n ^ 2 - 1

end

end A211012.P11573730635816348904

namespace A211012

/-- `A255047(n)²-1` -/
def P11573730635816348904.Spec : Prop :=
  ∀ n, P11573730635816348904.a n = A211012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11573730635816348904.correct : P11573730635816348904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211012] [A211012.P11573730635816348904.a, A211012.P17370443621923581390.a] [A255047, A255047.P15151361186674472798.a]

end A211012

/-! ## A211012.P15084972732977951053

`Δ[A132045(n)]²-1`
-/

namespace A211012.P15084972732977951053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 1

end

end A211012.P15084972732977951053

namespace A211012

/-- `Δ[A132045(n)]²-1` -/
def P15084972732977951053.Spec : Prop :=
  ∀ n, P15084972732977951053.a n = A211012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15084972732977951053.correct : P15084972732977951053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211012] [A211012.P15084972732977951053.f1, A211012.P15084972732977951053.a, A211012.P17370443621923581390.a] [A132045, A132045.P7577447969113283511.a]

end A211012

/-! ## A211012.P1421902727913075306

`A155543(n)-2^(n+1)`
-/

namespace A211012.P1421902727913075306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155543 n - (2 ^ (n + 1) : ℤ)

end

end A211012.P1421902727913075306

namespace A211012

/-- `A155543(n)-2^(n+1)` -/
def P1421902727913075306.Spec : Prop :=
  ∀ n, P1421902727913075306.a n = A211012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1421902727913075306.correct : P1421902727913075306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211012] [A211012.P1421902727913075306.a, A211012.P17370443621923581390.a] [A155543, A155543.P14544471182699445358.a, A081294, A081294.P14054507065107062197.a]

end A211012

/-! ## A211012.P383624085631933057

`A208901(A004277(n))`
-/

namespace A211012.P383624085631933057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208901 (A004277 n).toNat

end

end A211012.P383624085631933057

namespace A211012

/-- `A208901(A004277(n))` -/
def P383624085631933057.Spec : Prop :=
  ∀ n, P383624085631933057.a n = A211012 n

end A211012

/-! ## A211012.P3880862672043994761

`A297619(A004274(n+1))`
-/

namespace A211012.P3880862672043994761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297619 (A004274 (n + 1)).toNat

end

end A211012.P3880862672043994761

namespace A211012

/-- `A297619(A004274(n+1))` -/
def P3880862672043994761.Spec : Prop :=
  ∀ n, P3880862672043994761.a n = A211012 n

end A211012

/-! ## A211012.P2527139776051798858

`A020515(n)-A083318(n)`
-/

namespace A211012.P2527139776051798858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020515 n - A083318 n

end

end A211012.P2527139776051798858

namespace A211012

/-- `A020515(n)-A083318(n)` -/
def P2527139776051798858.Spec : Prop :=
  ∀ n, P2527139776051798858.a n = A211012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2527139776051798858.correct : P2527139776051798858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211012] [A211012.P2527139776051798858.a, A211012.P17370443621923581390.a] [A020515, A020515.P9986950794544563724.a, A083318, A083318.P12261063635234226654.a]

end A211012

/-!
# A211013: Second 13-gonal numbers: a(n) = n*(11*n+9)/2.

The programs for A211013, the canonical program `A211013.P8757857130538096310` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211013 has offset 0).

The definition of A211013 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(11*n+9)/2` (program `A211013.P5339200538880773339`, by `A211013.P5339200538880773339.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A211013.P5339200538880773339

`n*(11*n+9)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A211013.P5339200538880773339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (11 * n + 9) : ℚ) / 2

end

end A211013.P5339200538880773339

namespace A211013

/-- `n*(11*n+9)/2` -/
def P5339200538880773339.Spec : Prop :=
  ∀ n, P5339200538880773339.a n = (A211013 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5339200538880773339.correct : P5339200538880773339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A211013, Nat.add_sub_cancel, A211013.P5339200538880773339.a, A211013.P8757857130538096310.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A211013, Nat.add_sub_cancel, A211013.P5339200538880773339.a, A211013.P8757857130538096310.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A211013

/-! ## A211013.P14657986296286372586

`ogf((10x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A211013.P14657986296286372586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 1] [1, -3, 3, -1] n

end

end A211013.P14657986296286372586

namespace A211013

/-- `ogf((10x+x^2)/(1-3x+3x^2-x^3))` -/
def P14657986296286372586.Spec : Prop :=
  ∀ n, P14657986296286372586.a n = A211013 n

/-- Found by the tactic `generating_function`. -/
theorem P14657986296286372586.correct : P14657986296286372586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211013, Nat.add_sub_cancel, A211013.P14657986296286372586.a, A211013.P8757857130538096310.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211013

/-! ## A211013.P8757857130538096310

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=10, a(2)=31`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211013

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P8757857130538096310.Spec : Prop :=
  ∀ n, P8757857130538096310.a n = A211013 n

theorem P8757857130538096310.correct : P8757857130538096310.Spec := by
  intro n
  simp only [A211013]

end A211013

/-! ## A211013.P13388499304284213549

`A152740(n)-n`
-/

namespace A211013.P13388499304284213549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152740 n - (n : ℤ)

end

end A211013.P13388499304284213549

namespace A211013

/-- `A152740(n)-n` -/
def P13388499304284213549.Spec : Prop :=
  ∀ n, P13388499304284213549.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13388499304284213549.correct : P13388499304284213549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P13388499304284213549.a, A211013.P8757857130538096310.a] [A152740, A152740.P17073623935816506137.a]

end A211013

/-! ## A211013.P9504412053404643702

`A022269(n)+4*n`
-/

namespace A211013.P9504412053404643702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022269 n + (4 * n : ℤ)

end

end A211013.P9504412053404643702

namespace A211013

/-- `A022269(n)+4*n` -/
def P9504412053404643702.Spec : Prop :=
  ∀ n, P9504412053404643702.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9504412053404643702.correct : P9504412053404643702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P9504412053404643702.a, A211013.P8757857130538096310.a] [A022269, A022269.P5798965338642264025.a]

end A211013

/-! ## A211013.P9548245371843472319

`A022268(n)+5*n`
-/

namespace A211013.P9548245371843472319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022268 n + (5 * n : ℤ)

end

end A211013.P9548245371843472319

namespace A211013

/-- `A022268(n)+5*n` -/
def P9548245371843472319.Spec : Prop :=
  ∀ n, P9548245371843472319.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9548245371843472319.correct : P9548245371843472319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P9548245371843472319.a, A211013.P8757857130538096310.a] [A022268, A022268.P10958892736804617201.a]

end A211013

/-! ## A211013.P2890075051328109837

`A180223(n)+8*n`
-/

namespace A211013.P2890075051328109837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180223 n + (8 * n : ℤ)

end

end A211013.P2890075051328109837

namespace A211013

/-- `A180223(n)+8*n` -/
def P2890075051328109837.Spec : Prop :=
  ∀ n, P2890075051328109837.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2890075051328109837.correct : P2890075051328109837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P2890075051328109837.a, A211013.P8757857130538096310.a] [A180223, A180223.P16620297182991990532.a]

end A211013

/-! ## A211013.P14337821631496904686

`A051865(n)+9*n`
-/

namespace A211013.P14337821631496904686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051865 n + (9 * n : ℤ)

end

end A211013.P14337821631496904686

namespace A211013

/-- `A051865(n)+9*n` -/
def P14337821631496904686.Spec : Prop :=
  ∀ n, P14337821631496904686.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14337821631496904686.correct : P14337821631496904686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P14337821631496904686.a, A211013.P8757857130538096310.a] [A051865, A051865.P6403725485047841460.a]

end A211013

/-! ## A211013.P17935844301342267942

`A218530(11*n+9)`
-/

namespace A211013.P17935844301342267942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218530 (11 * n + 9)

end

end A211013.P17935844301342267942

namespace A211013

/-- `A218530(11*n+9)` -/
def P17935844301342267942.Spec : Prop :=
  ∀ n, P17935844301342267942.a n = A211013 n

end A211013

/-! ## A211013.P5714181798087414076

`∑[a(n-1)+11]` with `a(0)=0, a(1)=10`
-/

namespace A211013.P5714181798087414076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 10] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211013.P5714181798087414076

namespace A211013

/-- `∑[a(n-1)+11]` -/
def P5714181798087414076.Spec : Prop :=
  ∀ n, (P5714181798087414076.a n : ℤ) = A211013 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5714181798087414076.correct : P5714181798087414076.Spec := by
  sequence_tactic Tactics.keepers_merged [A211013] [A211013.P5714181798087414076.f1, A211013.P5714181798087414076.a, A211013.P8757857130538096310.a] []

end A211013

/-! ## A211013.P184503657281143149

`11*C(n+1, 2)-n`
-/

namespace A211013.P184503657281143149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * Nat.choose (n + 1) 2 : ℤ) - (n : ℤ)

end

end A211013.P184503657281143149

namespace A211013

/-- `11*C(n+1, 2)-n` -/
def P184503657281143149.Spec : Prop :=
  ∀ n, P184503657281143149.a n = A211013 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P184503657281143149.correct : P184503657281143149.Spec := by
  sequence_tactic Tactics.offset_window_closers [A211013] [A211013.P184503657281143149.a, A211013.P8757857130538096310.a] []

end A211013

/-! ## A211013.P2307577222233242185

`∑[ogf((10x+x^2)/(1-2x+x^2))]`
-/

namespace A211013.P2307577222233242185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211013.P2307577222233242185

namespace A211013

/-- `∑[ogf((10x+x^2)/(1-2x+x^2))]` -/
def P2307577222233242185.Spec : Prop :=
  ∀ n, P2307577222233242185.a n = A211013 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2307577222233242185.correct : P2307577222233242185.Spec := by
  sequence_tactic Tactics.keepers_merged [A211013] [A211013.P2307577222233242185.f1, A211013.P2307577222233242185.a, A211013.P8757857130538096310.a] []

end A211013

/-! ## A211013.P16599300968353838573

`1-∑[a(n-1)-11]` with `a(0)=1`
-/

namespace A211013.P16599300968353838573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211013.P16599300968353838573

namespace A211013

/-- `1-∑[a(n-1)-11]` -/
def P16599300968353838573.Spec : Prop :=
  ∀ n, P16599300968353838573.a n = A211013 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16599300968353838573.correct : P16599300968353838573.Spec := by
  sequence_tactic Tactics.keepers_merged [A211013] [A211013.P16599300968353838573.f1, A211013.P16599300968353838573.a, A211013.P8757857130538096310.a] []

end A211013

/-! ## A211013.P17289501757776072073

`11*n+a(n-1)-1` with `a(0)=0`
-/

namespace A211013.P17289501757776072073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (11 * n : ℤ) + a (n - 1) - 1

end

end A211013.P17289501757776072073

namespace A211013

/-- `11*n+a(n-1)-1` -/
def P17289501757776072073.Spec : Prop :=
  ∀ n, P17289501757776072073.a n = A211013 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17289501757776072073.correct : P17289501757776072073.Spec := by
  sequence_tactic Tactics.keepers_merged [A211013] [A211013.P17289501757776072073.a, A211013.P8757857130538096310.a] []

end A211013

/-! ## A211013.P3346777591932545358

`A027468(n)+n²`
-/

namespace A211013.P3346777591932545358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027468 n + (n ^ 2 : ℤ)

end

end A211013.P3346777591932545358

namespace A211013

/-- `A027468(n)+n²` -/
def P3346777591932545358.Spec : Prop :=
  ∀ n, P3346777591932545358.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3346777591932545358.correct : P3346777591932545358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P3346777591932545358.a, A211013.P8757857130538096310.a] [A027468, A027468.P13680370174338496106.a]

end A211013

/-! ## A211013.P1376243050531104975

`A254963(n)+3*n`
-/

namespace A211013.P1376243050531104975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254963 n + (3 * n : ℤ)

end

end A211013.P1376243050531104975

namespace A211013

/-- `A254963(n)+3*n` -/
def P1376243050531104975.Spec : Prop :=
  ∀ n, P1376243050531104975.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1376243050531104975.correct : P1376243050531104975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P1376243050531104975.a, A211013.P8757857130538096310.a] [A254963, A254963.P14413098843753197950.a]

end A211013

/-! ## A211013.P3360000323320064902

`A164136(n)/2-n`
-/

namespace A211013.P3360000323320064902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164136 n : ℚ) / 2 - (n : ℚ)

end

end A211013.P3360000323320064902

namespace A211013

/-- `A164136(n)/2-n` -/
def P3360000323320064902.Spec : Prop :=
  ∀ n, P3360000323320064902.a n = (A211013 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3360000323320064902.correct : P3360000323320064902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A211013, Nat.add_sub_cancel, A211013.P3360000323320064902.a, A211013.P8757857130538096310.a, A164136, A164136.P8976148698682902853.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A211013, Nat.add_sub_cancel, A211013.P3360000323320064902.a, A211013.P8757857130538096310.a, A164136, A164136.P8976148698682902853.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A211013

/-! ## A211013.P10636354216807309137

`n/2*A017497(n)`
-/

namespace A211013.P10636354216807309137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A017497 n : ℚ)

end

end A211013.P10636354216807309137

namespace A211013

/-- `n/2*A017497(n)` -/
def P10636354216807309137.Spec : Prop :=
  ∀ n, P10636354216807309137.a n = (A211013 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10636354216807309137.correct : P10636354216807309137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A211013, Nat.add_sub_cancel, A211013.P10636354216807309137.a, A211013.P8757857130538096310.a, A017497, A017497.P15469120572134644275.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A211013, Nat.add_sub_cancel, A211013.P10636354216807309137.a, A211013.P8757857130538096310.a, A017497, A017497.P15469120572134644275.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A211013

/-! ## A211013.P4867810990940958884

`∑[A004273(n)+9*n]`
-/

namespace A211013.P4867810990940958884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n + (9 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211013.P4867810990940958884

namespace A211013

/-- `∑[A004273(n)+9*n]` -/
def P4867810990940958884.Spec : Prop :=
  ∀ n, P4867810990940958884.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4867810990940958884.correct : P4867810990940958884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P4867810990940958884.f1, A211013.P4867810990940958884.a, A211013.P8757857130538096310.a] [A004273, A004273.P9524693812682207658.a]

end A211013

/-! ## A211013.P12992601125192503378

`A069125(n+1)-(n+1)`
-/

namespace A211013.P12992601125192503378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069125 (n + 1) - (n + 1 : ℤ)

end

end A211013.P12992601125192503378

namespace A211013

/-- `A069125(n+1)-(n+1)` -/
def P12992601125192503378.Spec : Prop :=
  ∀ n, P12992601125192503378.a n = A211013 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12992601125192503378.correct : P12992601125192503378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211013] [A211013.P12992601125192503378.a, A211013.P8757857130538096310.a] [A069125, A069125.P7085178367733847533.a]

end A211013

/-!
# A211014: Second 14-gonal numbers: n*(6*n+5).

The programs for A211014, the canonical program `A211014.P12672984575473909047` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211014 has offset 0).

The definition of A211014 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(6*n+5)` (program `A211014.P12672984575473909047`, by `A211014.P12672984575473909047.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A211014.P12672984575473909047

`n*(6*n+5)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211014

/-- `n*(6*n+5)` -/
def P12672984575473909047.Spec : Prop :=
  ∀ n, (P12672984575473909047.a n : ℤ) = A211014 n

theorem P12672984575473909047.correct : P12672984575473909047.Spec := by
  intro n
  simp only [A211014]

end A211014

/-! ## A211014.P7923234333529821900

`ogf((11x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A211014.P7923234333529821900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 1] [1, -3, 3, -1] n

end

end A211014.P7923234333529821900

namespace A211014

/-- `ogf((11x+x^2)/(1-3x+3x^2-x^3))` -/
def P7923234333529821900.Spec : Prop :=
  ∀ n, P7923234333529821900.a n = A211014 n

/-- Found by the tactic `generating_function`. -/
theorem P7923234333529821900.correct : P7923234333529821900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211014, Nat.add_sub_cancel, A211014.P7923234333529821900.a, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211014

/-! ## A211014.P11041577073880975205

`A003154(n+1)-n-1`
-/

namespace A211014.P11041577073880975205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003154 (n + 1) - (n : ℤ) - 1

end

end A211014.P11041577073880975205

namespace A211014

/-- `A003154(n+1)-n-1` -/
def P11041577073880975205.Spec : Prop :=
  ∀ n, P11041577073880975205.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P11041577073880975205.correct : P11041577073880975205.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P11041577073880975205.a, A211014.P12672984575473909047.a, A003154, A003154.P12292724974289202885.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P6119402223236489444

`∑[lcm(2, 12*n)]-n`
-/

namespace A211014.P6119402223236489444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (12 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A211014.P6119402223236489444

namespace A211014

/-- `∑[lcm(2, 12*n)]-n` -/
def P6119402223236489444.Spec : Prop :=
  ∀ n, P6119402223236489444.a n = A211014 n

end A211014

/-! ## A211014.P7730235082111014468

`12*and(∑[n], -1)-n`
-/

namespace A211014.P7730235082111014468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1) - (n : ℤ)

end

end A211014.P7730235082111014468

namespace A211014

/-- `12*and(∑[n], -1)-n` -/
def P7730235082111014468.Spec : Prop :=
  ∀ n, P7730235082111014468.a n = A211014 n

end A211014

/-! ## A211014.P128893242402046582

`∑[12+a(n-1)]` with `a(0)=0, a(1)=11`
-/

namespace A211014.P128893242402046582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f1 =>
  12 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211014.P128893242402046582

namespace A211014

/-- `∑[12+a(n-1)]` -/
def P128893242402046582.Spec : Prop :=
  ∀ n, (P128893242402046582.a n : ℤ) = A211014 n

/-- Found by the tactic `keepers_merged`. -/
theorem P128893242402046582.correct : P128893242402046582.Spec := by
  sequence_tactic Tactics.keepers_merged [A211014] [A211014.P128893242402046582.f1, A211014.P128893242402046582.a, A211014.P12672984575473909047.a] []

end A211014

/-! ## A211014.P18279893140072924782

`∑[ogf((11x+x^2)/(1-2x+x^2))]`
-/

namespace A211014.P18279893140072924782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211014.P18279893140072924782

namespace A211014

/-- `∑[ogf((11x+x^2)/(1-2x+x^2))]` -/
def P18279893140072924782.Spec : Prop :=
  ∀ n, P18279893140072924782.a n = A211014 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18279893140072924782.correct : P18279893140072924782.Spec := by
  sequence_tactic Tactics.keepers_merged [A211014] [A211014.P18279893140072924782.f1, A211014.P18279893140072924782.a, A211014.P12672984575473909047.a] []

end A211014

/-! ## A211014.P3023960698641660161

`1-∑[a(n-1)-12]` with `a(0)=1`
-/

namespace A211014.P3023960698641660161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211014.P3023960698641660161

namespace A211014

/-- `1-∑[a(n-1)-12]` -/
def P3023960698641660161.Spec : Prop :=
  ∀ n, P3023960698641660161.a n = A211014 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3023960698641660161.correct : P3023960698641660161.Spec := by
  sequence_tactic Tactics.keepers_merged [A211014] [A211014.P3023960698641660161.f1, A211014.P3023960698641660161.a, A211014.P12672984575473909047.a] []

end A211014

/-! ## A211014.P10225592803746529272

`Δ[C(n, 2)*or(3, 4*n)]`
-/

namespace A211014.P10225592803746529272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 * Nat.lor 3 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A211014.P10225592803746529272

namespace A211014

/-- `Δ[C(n, 2)*or(3, 4*n)]` -/
def P10225592803746529272.Spec : Prop :=
  ∀ n, P10225592803746529272.a n = A211014 n

end A211014

/-! ## A211014.P18443255055911231480

`12*n-(1-a(n-1))` with `a(0)=0`
-/

namespace A211014.P18443255055911231480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (12 * n : ℤ) - (1 - a (n - 1))

end

end A211014.P18443255055911231480

namespace A211014

/-- `12*n-(1-a(n-1))` -/
def P18443255055911231480.Spec : Prop :=
  ∀ n, P18443255055911231480.a n = A211014 n

/-- Found by the tactic `induction_first_order`. -/
theorem P18443255055911231480.correct : P18443255055911231480.Spec := by
  intro n
  induction n with
  | zero => simp [A211014, A211014.P18443255055911231480.a, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A211014, Nat.add_sub_cancel, A211014.P18443255055911231480.a, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A211014

/-! ## A211014.P8636075088082527614

`n*Δ[(2*n)²]-C(2*n, 2)`
-/

namespace A211014.P8636075088082527614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) - (Nat.choose (2 * n) 2 : ℤ)

end

end A211014.P8636075088082527614

namespace A211014

/-- `n*Δ[(2*n)²]-C(2*n, 2)` -/
def P8636075088082527614.Spec : Prop :=
  ∀ n, P8636075088082527614.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P8636075088082527614.correct : P8636075088082527614.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P8636075088082527614.f1, A211014.P8636075088082527614.a, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P9522123669375010177

`Δ[lcm(n-1+n, n²)]+n-1`
-/

namespace A211014.P9522123669375010177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1 + (n : ℤ)) (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1)

end

end A211014.P9522123669375010177

namespace A211014

/-- `Δ[lcm(n-1+n, n²)]+n-1` -/
def P9522123669375010177.Spec : Prop :=
  ∀ n, P9522123669375010177.a n = A211014 n

end A211014

/-! ## A211014.P9027194494568941048

`A033570(n)-1`
-/

namespace A211014.P9027194494568941048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033570 n - 1

end

end A211014.P9027194494568941048

namespace A211014

/-- `A033570(n)-1` -/
def P9027194494568941048.Spec : Prop :=
  ∀ n, P9027194494568941048.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P9027194494568941048.correct : P9027194494568941048.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P9027194494568941048.a, A211014.P12672984575473909047.a, A033570, A033570.P8308357737011808276.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P12089380326688220829

`A202804(n)+n`
-/

namespace A211014.P12089380326688220829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202804 n + (n : ℤ)

end

end A211014.P12089380326688220829

namespace A211014

/-- `A202804(n)+n` -/
def P12089380326688220829.Spec : Prop :=
  ∀ n, P12089380326688220829.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P12089380326688220829.correct : P12089380326688220829.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P12089380326688220829.a, A211014.P12672984575473909047.a, A202804, A202804.P11278304754932210698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P9604979583944749654

`A049598(n)-n`
-/

namespace A211014.P9604979583944749654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049598 n - (n : ℤ)

end

end A211014.P9604979583944749654

namespace A211014

/-- `A049598(n)-n` -/
def P9604979583944749654.Spec : Prop :=
  ∀ n, P9604979583944749654.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P9604979583944749654.correct : P9604979583944749654.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P9604979583944749654.a, A211014.P12672984575473909047.a, A049598, A049598.P15670095646145140517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P16070329269245833794

`A080859(n)-1+n`
-/

namespace A211014.P16070329269245833794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080859 n - 1 + (n : ℤ)

end

end A211014.P16070329269245833794

namespace A211014

/-- `A080859(n)-1+n` -/
def P16070329269245833794.Spec : Prop :=
  ∀ n, P16070329269245833794.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P16070329269245833794.correct : P16070329269245833794.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P16070329269245833794.a, A211014.P12672984575473909047.a, A080859, A080859.P14823795919072812333.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P14884207120336928012

`2*A045944(n)+n`
-/

namespace A211014.P14884207120336928012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045944 n + (n : ℤ)

end

end A211014.P14884207120336928012

namespace A211014

/-- `2*A045944(n)+n` -/
def P14884207120336928012.Spec : Prop :=
  ∀ n, P14884207120336928012.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P14884207120336928012.correct : P14884207120336928012.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P14884207120336928012.a, A211014.P12672984575473909047.a, A045944, A045944.P1947840734344051753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P13710939275912252663

`A195319(n)+2*n`
-/

namespace A211014.P13710939275912252663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195319 n + (2 * n : ℤ)

end

end A211014.P13710939275912252663

namespace A211014

/-- `A195319(n)+2*n` -/
def P13710939275912252663.Spec : Prop :=
  ∀ n, P13710939275912252663.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P13710939275912252663.correct : P13710939275912252663.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P13710939275912252663.a, A211014.P12672984575473909047.a, A195319, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P12593896409290481265

`2*A028896(n)-n`
-/

namespace A211014.P12593896409290481265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028896 n - (n : ℤ)

end

end A211014.P12593896409290481265

namespace A211014

/-- `2*A028896(n)-n` -/
def P12593896409290481265.Spec : Prop :=
  ∀ n, P12593896409290481265.a n = A211014 n

/-- Found by the tactic `unfold_references`. -/
theorem P12593896409290481265.correct : P12593896409290481265.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P12593896409290481265.a, A211014.P12672984575473909047.a, A028896, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-! ## A211014.P1354555103441101125

`n*A017641(n)/2`
-/

namespace A211014.P1354555103441101125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A017641 n : ℚ) / 2

end

end A211014.P1354555103441101125

namespace A211014

/-- `n*A017641(n)/2` -/
def P1354555103441101125.Spec : Prop :=
  ∀ n, P1354555103441101125.a n = (A211014 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1354555103441101125.correct : P1354555103441101125.Spec := by
  intro n
  simp only [A211014, Nat.add_sub_cancel, A211014.P1354555103441101125.a, A211014.P12672984575473909047.a, A017641, A017641.P7179824184075428685.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211014

/-!
# A211016: Triangle read by rows: T(n,k) = number of squares and rectangles of area 2^(k-1) after 2^n stages in the toothpick structure of A139250, n>=1, k>=1, assuming the toothpicks have length 2.

The programs for A211016, there is no canonical definition to state claims against.
-/

/-! ## A211016.P15454921214978038104

`4*A211019(n+1)`
-/

namespace A211016.P15454921214978038104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A211019 (n + 1)

end

end A211016.P15454921214978038104

/-! ## A211016.P10823231654512359493

`8*A211018(n+1)/A059268(n)`
-/

namespace A211016.P10823231654512359493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  8 * ((A211018 (n + 1) : ℚ) / (A059268 n : ℚ))

end

end A211016.P10823231654512359493

/-! ## A211016.P2203667865096703090

`A211019(1+n)/(1/A040000(n))²`
-/

namespace A211016.P2203667865096703090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211019 (1 + n) : ℚ) / (1 / (A040000 n : ℚ)) ^ 2

end

end A211016.P2203667865096703090

/-! ## A211016.P791323772235623718

`A211017(n+1)/2^col(n)`
-/

namespace A211016.P791323772235623718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211017 (n + 1) : ℚ) / (2 ^ SequenceMachineLib.triCol n : ℚ)

end

end A211016.P791323772235623718

/-! ## A211016.P13327355646675053995

`A211017(n+1)/A059268(n)`
-/

namespace A211016.P13327355646675053995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211017 (n + 1) : ℚ) / (A059268 n : ℚ)

end

end A211016.P13327355646675053995

/-!
# A211017: T(n,k) = total area of all squares and rectangles of area 2^(k-1) after 2^n stages in the toothpick structure of A139250, n>=1, k>=1, assuming the toothpicks have length 2. Triangle read by rows.

The programs for A211017, there is no canonical definition to state claims against.
-/

/-! ## A211017.P1384358329960242730

`A211016(C(row(n)+1, 2)+col(n)+1)*2^col(n)`
-/

namespace A211017.P1384358329960242730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211016 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) * (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A211017.P1384358329960242730

/-! ## A211017.P16487740856831203931

`8*A211018(n+1)`
-/

namespace A211017.P16487740856831203931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A211018 (n + 1)

end

end A211017.P16487740856831203931

/-! ## A211017.P16141348505746310083

`A059268(n)*A211016(n+1)`
-/

namespace A211017.P16141348505746310083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A211016 (n + 1)

end

end A211017.P16141348505746310083

/-! ## A211017.P3365781875254947037

`A000079(A025668(n+1))*A211016(n+1)`
-/

namespace A211017.P3365781875254947037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A025668 (n + 1)).toNat * A211016 (n + 1)

end

end A211017.P3365781875254947037

/-! ## A211017.P14943220820556539255

`A008590(A211018(n+1))`
-/

namespace A211017.P14943220820556539255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008590 (A211018 (n + 1)).toNat

end

end A211017.P14943220820556539255

/-!
# A211018: Triangle read by rows: T(n,k) = total area of all squares and rectangles of area 2^(k-1) after 2^n stages in the toothpick structure of A139250, divided by 8, n>=1, k>=1, assuming the toothpicks have length 2.

The programs for A211018, there is no canonical definition to state claims against.
-/

/-! ## A211018.P15003231384160063639

`A211017(C(row(n)+1, 2)+col(n)+1)/8`
-/

namespace A211018.P15003231384160063639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211017 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ) / 8

end

end A211018.P15003231384160063639

/-! ## A211018.P8323349348021550087

`A211019(n+1)/2*A059268(n)`
-/

namespace A211018.P8323349348021550087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211019 (n + 1) : ℚ) / 2 * (A059268 n : ℚ)

end

end A211018.P8323349348021550087

/-! ## A211018.P13586390288712126741

`lcm(A059268(n), A211019(n+1))/A040000(n)`
-/

namespace A211018.P13586390288712126741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A059268 n) (A211019 (n + 1)) : ℚ) / (A040000 n : ℚ)

end

end A211018.P13586390288712126741

/-! ## A211018.P14683425556945158958

`A014682(A059268(n)*A211019(n+1))`
-/

namespace A211018.P14683425556945158958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A059268 n * A211019 (n + 1)).toNat

end

end A211018.P14683425556945158958

/-! ## A211018.P2170022153937172454

`A211017(n+1)/8`
-/

namespace A211018.P2170022153937172454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211017 (n + 1) : ℚ) / 8

end

end A211018.P2170022153937172454

/-!
# A211019: Triangle read by rows: T(n,k) = number of squares and rectangles of area 2^(k-1) after 2^n stages in the toothpick structure of A139250, divided by 4, n>=1, k>=1, assuming the toothpicks have length 2.

The programs for A211019, there is no canonical definition to state claims against.
-/

/-! ## A211019.P10443073467933795187

`A211016(C(row(n)+1, 2)+col(n)+1)/4`
-/

namespace A211019.P10443073467933795187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211016 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ) / 4

end

end A211019.P10443073467933795187

/-! ## A211019.P14361439480186072928

`A211016(1+n)/4`
-/

namespace A211019.P14361439480186072928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211016 (1 + n) : ℚ) / 4

end

end A211019.P14361439480186072928

/-! ## A211019.P1021834263717130231

`2*A211018(1+n)/A059268(n)`
-/

namespace A211019.P1021834263717130231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A211018 (1 + n) : ℚ) / (A059268 n : ℚ))

end

end A211019.P1021834263717130231

/-! ## A211019.P2469250209513292853

`floor(A211016(A029579(2*n))/2)/2`
-/

namespace A211019.P2469250209513292853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A211016 (A029579 (2 * n)).toNat : ℚ) / 2⌋ : ℚ) / 2

end

end A211019.P2469250209513292853

/-! ## A211019.P10281652482323426412

`A110962(A211016(n+1))`
-/

namespace A211019.P10281652482323426412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (A211016 (n + 1)).toNat

end

end A211019.P10281652482323426412

/-!
# A211020: Number of circles in the structure of A211000 after n-th stage.

The programs for A211020, there is no canonical definition to state claims against.
-/

/-! ## A211020.P10464332917067053715

`fp[A211021(n+1)]`
-/

namespace A211020.P10464332917067053715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211021 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A211020.P10464332917067053715

/-! ## A211020.P3870152601739263249

`∑[char[A211021(1+n)]]`
-/

namespace A211020.P3870152601739263249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211021 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211020.P3870152601739263249

/-! ## A211020.P1731062744907865770

`∑[val(A043707(A048315(3*(n+1))), 7)]`
-/

namespace A211020.P1731062744907865770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A043707 (A048315 (3 * (n + 1))).toNat).toNat 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211020.P1731062744907865770

/-! ## A211020.P3957190590671231682

`∑[n%A305936(A330727(n+6))]`
-/

namespace A211020.P3957190590671231682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A305936 (A330727 (n + 6)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211020.P3957190590671231682

/-! ## A211020.P5597488438974387179

`∑[A328981(A228326(2*(n+2)))]`
-/

namespace A211020.P5597488438974387179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328981 (A228326 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211020.P5597488438974387179

/-!
# A211021: Numbers n such that a new circle appears in the structure of A211000.

The programs for A211021, there is no canonical definition to state claims against.
-/

/-! ## A211021.P1733806894992647803

`fp[A211020(n)]`
-/

namespace A211021.P1733806894992647803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211020 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A211021.P1733806894992647803

/-!
# A211022: Value on the axis "y" of the center of the n-th circle formed in the structure of A211000.

The programs for A211022, there is no canonical definition to state claims against.
-/

/-! ## A211022.P2581309948263884806

`A211011(and(A211021(n+1), -2))`
-/

namespace A211022.P2581309948263884806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 (Int.land (A211021 (n + 1)) (-2)).toNat

end

end A211022.P2581309948263884806

/-!
# A211023: Value on the axis "y" of the endpoint of the structure of A211000 if the index is prime.

The programs for A211023, there is no canonical definition to state claims against.
-/

/-! ## A211023.P1968835995317877801

`A211011(A000040(n+1))`
-/

namespace A211023.P1968835995317877801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 (A000040 (n + 1)).toNat

end

end A211023.P1968835995317877801

/-! ## A211023.P8976307871115848252

`A211011(record[A051698(n)])`
-/

namespace A211023.P8976307871115848252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211011 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A211023.P8976307871115848252

/-! ## A211023.P9895310634183991449

`A211000(A072055(n+1))`
-/

namespace A211023.P9895310634183991449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211000 (A072055 (n + 1)).toNat

end

end A211023.P9895310634183991449

/-!
# A211024: Sum of all visible nodes in the structure of A211000 at n-th stage.

The programs for A211024, there is no canonical definition to state claims against.
-/

/-! ## A211024.P8515001770724225999

`∑[n%A360297(n+3)]`
-/

namespace A211024.P8515001770724225999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A360297 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211024.P8515001770724225999

/-! ## A211024.P543337464450729818

`∑[A330240(∑[A140281(n)])]`
-/

namespace A211024.P543337464450729818
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140281 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330240 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211024.P543337464450729818

/-! ## A211024.P11276024022292354361

`∑[A330240(∑[A249873(n)])]`
-/

namespace A211024.P11276024022292354361
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249873 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330240 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211024.P11276024022292354361

/-! ## A211024.P6859677419134481346

`∑[A227193(A213248(n+1))]`
-/

namespace A211024.P6859677419134481346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227193 (A213248 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211024.P6859677419134481346

/-! ## A211024.P5364682323741914844

`∑[n-A321379(A282264(n))]`
-/

namespace A211024.P5364682323741914844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A321379 (A282264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211024.P5364682323741914844

/-!
# A211026: Number of segments needed to draw on the infinite square grid a diagram of regions and partitions of n.

The programs for A211026, there is no canonical definition to state claims against.
-/

/-! ## A211026.P4372532138507406567

`A139582(n+1)+2`
-/

namespace A211026.P4372532138507406567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139582 (n + 1) + 2

end

end A211026.P4372532138507406567

/-! ## A211026.P8343234354902823959

`2*A052810(n+1)`
-/

namespace A211026.P8343234354902823959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052810 (n + 1)

end

end A211026.P8343234354902823959

/-! ## A211026.P7798332282846631005

`2*A000041(n+1)+2`
-/

namespace A211026.P7798332282846631005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000041 (n + 1) + 2

end

end A211026.P7798332282846631005

/-! ## A211026.P10191204998355510027

`2*(1+A000041(n+1))`
-/

namespace A211026.P10191204998355510027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + A000041 (n + 1))

end

end A211026.P10191204998355510027

/-! ## A211026.P2669175123097065686

`2*(A000065(n+1)+2)`
-/

namespace A211026.P2669175123097065686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000065 (n + 1) + 2)

end

end A211026.P2669175123097065686

/-! ## A211026.P8162105623654432544

`2*(A133041(n+1)-n)`
-/

namespace A211026.P8162105623654432544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A133041 (n + 1) - (n : ℤ))

end

end A211026.P8162105623654432544

/-! ## A211026.P8565232775526443796

`A052810(A028310(n+1))+A052810(n+1)`
-/

namespace A211026.P8565232775526443796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052810 (A028310 (n + 1)).toNat + A052810 (n + 1)

end

end A211026.P8565232775526443796

/-! ## A211026.P12534977968165106709

`A299474(n+1)/2+2`
-/

namespace A211026.P12534977968165106709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299474 (n + 1) : ℚ) / 2 + 2

end

end A211026.P12534977968165106709

/-! ## A211026.P3396273072670897338

`A299475(n+1)+A299475(n+1)-A299474(n+1)`
-/

namespace A211026.P3396273072670897338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299475 (n + 1) + (A299475 (n + 1) - A299474 (n + 1))

end

end A211026.P3396273072670897338

/-! ## A211026.P9951129097032786171

`2*(1+Δ[A000070(n)])`
-/

namespace A211026.P9951129097032786171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + (f1 (n + 1) - f1 n))

end

end A211026.P9951129097032786171

/-! ## A211026.P15926592135617228295

`A220909(n+1)/(n+1)+2`
-/

namespace A211026.P15926592135617228295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220909 (n + 1) : ℚ) / (n + 1 : ℚ) + 2

end

end A211026.P15926592135617228295

/-! ## A211026.P14899364577408228775

`(A183009(n+1)+A008606(n+1))/A008594(n+1)`
-/

namespace A211026.P14899364577408228775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183009 (n + 1) + A008606 (n + 1) : ℚ) / (A008594 (n + 1) : ℚ)

end

end A211026.P14899364577408228775

/-! ## A211026.P10468717498241290627

`2*(1+record[A035363(n)])`
-/

namespace A211026.P10468717498241290627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A211026.P10468717498241290627

/-! ## A211026.P4199880307959476351

`2*record[A035444(n)+1]`
-/

namespace A211026.P4199880307959476351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211026.P4199880307959476351

/-! ## A211026.P16611565221067030436

`2*record[A035377(n)+1]`
-/

namespace A211026.P16611565221067030436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211026.P16611565221067030436

/-! ## A211026.P7655399091092837830

`(A327550(n+1)+A000079(n+1))/A000079(n)`
-/

namespace A211026.P7655399091092837830
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327550 (n + 1) + A000079 (n + 1) : ℚ) / (A000079 n : ℚ)

end

end A211026.P7655399091092837830

/-!
# A211027: Triangle of binary numbers >= 1 with no initial repeats.

The programs for A211027, there is no canonical definition to state claims against.
-/

/-! ## A211027.P16629894673780117228

`A007088(A211967(n+1))`
-/

namespace A211027.P16629894673780117228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A211967 (n + 1)).toNat

end

end A211027.P16629894673780117228

/-! ## A211027.P270006657800389548

`A185544(2*A211967(1+n))`
-/

namespace A211027.P270006657800389548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A211967 (1 + n)).toNat

end

end A211027.P270006657800389548

/-! ## A211027.P4755942659892440830

`A328072(A076084(n+2))`
-/

namespace A211027.P4755942659892440830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328072 (A076084 (n + 2)).toNat

end

end A211027.P4755942659892440830

/-! ## A211027.P9315380612674329493

`A328072(A043320(n+2))`
-/

namespace A211027.P9315380612674329493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328072 (A043320 (n + 2)).toNat

end

end A211027.P9315380612674329493

/-!
# A211028: A list of ordered partitions of the positive integers.

The programs for A211028, there is no canonical definition to state claims against.
-/

/-! ## A211028.P1070359822086753310

`A059806(A026792(n+1)^A002487(n))`
-/

namespace A211028.P1070359822086753310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (SequenceMachineLib.roundAway ((A026792 (n + 1) : ℚ) ^ (A002487 n : ℤ))).toNat

end

end A211028.P1070359822086753310

/-! ## A211028.P17873111417470765659

`gcd(A267121(2*n+3), A267121(A362667(2*n+5)))`
-/

namespace A211028.P17873111417470765659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A267121 (2 * n + 3)) (A267121 (A362667 (2 * n + 5)).toNat)

end

end A211028.P17873111417470765659

/-! ## A211028.P4799259365206745637

`A026792(A332808(n+1)%A246544(n+1))`
-/

namespace A211028.P4799259365206745637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026792 (Int.tmod (A332808 (n + 1)) (A246544 (n + 1))).toNat

end

end A211028.P4799259365206745637

/-! ## A211028.P914982200961967474

`A124734(A345168(2*(n+2))+A000975(n))`
-/

namespace A211028.P914982200961967474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124734 (A345168 (2 * (n + 2)) + A000975 n).toNat

end

end A211028.P914982200961967474

/-!
# A211029: Triangle read by rows in which row n lists the binary words of length n over the alphabet {1,2} with no initial repeats.

The programs for A211029, there is no canonical definition to state claims against.
-/

/-! ## A211029.P4239986228287778216

`∩[A213969(n+1), A241158(n+1)]`
-/

namespace A211029.P4239986228287778216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A211029.P4239986228287778216

/-! ## A211029.P5981808354667238989

`eq[n, A182287(A305458(n))]`
-/

namespace A211029.P5981808354667238989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182287 (A305458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A211029.P5981808354667238989

/-! ## A211029.P9261757534231318817

`eq[n, A182287(A305463(n))]`
-/

namespace A211029.P9261757534231318817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182287 (A305463 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A211029.P9261757534231318817

/-! ## A211029.P153976542348538331

`record[gcd(A213969(n+1), A339165(n))]`
-/

namespace A211029.P153976542348538331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A213969 (n + 1)) (A339165 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211029.P153976542348538331

/-!
# A211030: Sum of all parts in the structure of the modular table of partitions of A135010 after n-th stage.

The programs for A211030, there is no canonical definition to state claims against.
-/

/-! ## A211030.P17704522683186253871

`∑[A135010(1+n)]`
-/

namespace A211030.P17704522683186253871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P17704522683186253871

/-! ## A211030.P3837298085439440762

`∑[sqrt(A206438(1+n))]`
-/

namespace A211030.P3837298085439440762
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A206438 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P3837298085439440762

/-! ## A211030.P2108672754290728327

`∑[dr(A135010(Δ[n²]-n))]`
-/

namespace A211030.P2108672754290728327
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A135010 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P2108672754290728327

/-! ## A211030.P5296906830419459432

`A135010(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A211030.P5296906830419459432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135010 (n + 1) + a (n - 1)

end

end A211030.P5296906830419459432

/-! ## A211030.P15024870160881067764

`∑[A000194(A206438(n+1))]`
-/

namespace A211030.P15024870160881067764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A206438 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P15024870160881067764

/-! ## A211030.P16829042915971976313

`∑[A015052(A206438(n+1)²)]`
-/

namespace A211030.P16829042915971976313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015052 (A206438 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P16829042915971976313

/-! ## A211030.P15614182237571026887

`∑[A015053(A206438(n+1)²)]`
-/

namespace A211030.P15614182237571026887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015053 (A206438 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P15614182237571026887

/-! ## A211030.P267900679157134926

`∑[A053150(A206438(n+1)²)]`
-/

namespace A211030.P267900679157134926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (A206438 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P267900679157134926

/-! ## A211030.P153736236088485718

`∑[A000196(A206438(n+1)+1)]`
-/

namespace A211030.P153736236088485718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A206438 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P153736236088485718

/-! ## A211030.P427678022644979607

`∑[A000188(2*A206438(n+1))]`
-/

namespace A211030.P427678022644979607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (2 * A206438 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211030.P427678022644979607

/-!
# A211031: Number of 2 X 2 matrices having all elements in {0,1,...,n} and determinant in the closed interval [-n,n].

The programs for A211031, there is no canonical definition to state claims against.
-/

/-! ## A211031.P10093283644852629985

`(n+1)^4-2*A210291(n)`
-/

namespace A211031.P10093283644852629985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - 2 * A210291 n

end

end A211031.P10093283644852629985

/-! ## A211031.P651351381202282678

`A000583(n+1)-(A210291(n)+A210291(n))`
-/

namespace A211031.P651351381202282678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (n + 1) - (A210291 n + A210291 n)

end

end A211031.P651351381202282678

/-! ## A211031.P1305680158143476525

`2*A209995(n)-A059306(n)`
-/

namespace A211031.P1305680158143476525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A209995 n - A059306 n

end

end A211031.P1305680158143476525

/-! ## A211031.P2315350917365849434

`A004277(A209995(n))-A059306(n)`
-/

namespace A211031.P2315350917365849434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A209995 n).toNat - A059306 n

end

end A211031.P2315350917365849434

/-! ## A211031.P12068375473751971546

`A004277(A210290(n)-A210291(n))-A059306(n)`
-/

namespace A211031.P12068375473751971546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A210290 n - A210291 n).toNat - A059306 n

end

end A211031.P12068375473751971546

/-!
# A211032: Number of 2 X 2 matrices having all elements in {0,1,...,n} and determinant in the open interval (-n,n).

The programs for A211032, there is no canonical definition to state claims against.
-/

/-! ## A211032.P2579754653831493347

`A211031(n+1)-2*A210282(n+1)`
-/

namespace A211032.P2579754653831493347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211031 (n + 1) - 2 * A210282 (n + 1)

end

end A211032.P2579754653831493347

/-!
# A211033: Number of 2 X 2 matrices having all elements in {0,1,...,n} and determinant = 0 (mod 3).

The programs for A211033, the canonical program `A211033.P11057444123036853901` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211033 has offset 0).

The definition of A211033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211033.P11057444123036853901

`ogf((1+9x+23x^2+115x^3+109x^4+139x^5+219x^6+91x^7+53x^8+25x^9+7x^10+x^11)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211033

/-- `ogf((1+9x+23x^2+115x^3+109x^4+139x^5+219x^6+91x^7+53x^8+25x^9+7x^10+x^11)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))` -/
def P11057444123036853901.Spec : Prop :=
  ∀ n, P11057444123036853901.a n = A211033 n

theorem P11057444123036853901.correct : P11057444123036853901.Spec := by
  intro n
  simp only [A211033]

end A211033

/-!
# A211034: Number of 2 X 2 matrices having all elements in {0,1,...,n} and determinant = 1 (mod 3).

The programs for A211034, the canonical program `A211034.P12739454144302288154` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211034 has offset 0).

The definition of A211034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211034.P12739454144302288154

`ogf((3x+21x^2+28x^3+100x^4+136x^5+96x^6+109x^7+59x^8+20x^9+4x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211034

/-- `ogf((3x+21x^2+28x^3+100x^4+136x^5+96x^6+109x^7+59x^8+20x^9+4x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))` -/
def P12739454144302288154.Spec : Prop :=
  ∀ n, P12739454144302288154.a n = A211034 n

theorem P12739454144302288154.correct : P12739454144302288154.Spec := by
  intro n
  simp only [A211034]

end A211034

/-!
# A211035: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero or one horizontal or vertical neighbor.

The programs for A211035, there is no canonical definition to state claims against.
-/

/-! ## A211035.P9989578977051967792

`A040000(n)*A210896(n+1)`
-/

namespace A211035.P9989578977051967792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A210896 (n + 1)

end

end A211035.P9989578977051967792

/-! ## A211035.P7615358182437581452

`A000122(n²)*A210896(n+1)`
-/

namespace A211035.P7615358182437581452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) * A210896 (n + 1)

end

end A211035.P7615358182437581452

/-! ## A211035.P15892290773684176032

`2*A210896(n+1)-A058343(n)`
-/

namespace A211035.P15892290773684176032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210896 (n + 1) - A058343 n

end

end A211035.P15892290773684176032

/-! ## A211035.P4614534201981667037

`A014963(A000079(n))*A210896(n+1)`
-/

namespace A211035.P4614534201981667037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000079 n).toNat * A210896 (n + 1)

end

end A211035.P4614534201981667037

/-! ## A211035.P17869910967296385127

`A014963(A001316(n))*A210896(n+1)`
-/

namespace A211035.P17869910967296385127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A210896 (n + 1)

end

end A211035.P17869910967296385127

/-!
# A211036: 1/3 the number of (2n) X (2n) 0..2 symmetric matrices with every element equal to two horizontal and vertical neighbors.

The programs for A211036, there is no canonical definition to state claims against.
-/

/-! ## A211036.P367328172351725169

`A040000(n)*A210897(n+1)`
-/

namespace A211036.P367328172351725169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A210897 (n + 1)

end

end A211036.P367328172351725169

/-! ## A211036.P9385901217610307440

`(A050782(n)+1)*A210897(n+1)`
-/

namespace A211036.P9385901217610307440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A050782 n + 1) * A210897 (n + 1)

end

end A211036.P9385901217610307440

/-! ## A211036.P826281941208080575

`2*A210897(n+1)-A010894(n)`
-/

namespace A211036.P826281941208080575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210897 (n + 1) - A010894 (n + 21)

end

end A211036.P826281941208080575

/-! ## A211036.P8511304010811221473

`A005918(n)%3*A210897(n+1)`
-/

namespace A211036.P8511304010811221473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005918 n) 3 * A210897 (n + 1)

end

end A211036.P8511304010811221473

/-! ## A211036.P2196269882521459430

`A000032(C(2, n+2))*A210897(n+1)`
-/

namespace A211036.P2196269882521459430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Nat.choose 2 (n + 2)) * A210897 (n + 1)

end

end A211036.P2196269882521459430

/-!
# A211037: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero or two horizontal and vertical neighbors.

The programs for A211037, there is no canonical definition to state claims against.
-/

/-! ## A211037.P1712809109428434107

`A190200(A210898(n+1))`
-/

namespace A211037.P1712809109428434107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190200 (A210898 (n + 1)).toNat

end

end A211037.P1712809109428434107

/-!
# A211038: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to one or two horizontal and vertical neighbors.

The programs for A211038, there is no canonical definition to state claims against.
-/

/-! ## A211038.P17186669943049582902

`gcd(2, A011782(n))*A210899(n+1)`
-/

namespace A211038.P17186669943049582902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A011782 n) : ℤ) * A210899 (n + 1)

end

end A211038.P17186669943049582902

/-! ## A211038.P7606294191867511915

`A007947(A011782(n))*A210899(n+1)`
-/

namespace A211038.P7606294191867511915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A011782 n).toNat * A210899 (n + 1)

end

end A211038.P7606294191867511915

/-! ## A211038.P16042857343263336865

`A007947(A291778(n))*A210899(n+1)`
-/

namespace A211038.P16042857343263336865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A291778 n).toNat * A210899 (n + 1)

end

end A211038.P16042857343263336865

/-! ## A211038.P11396247947021592229

`A000005(A326843(n))*A210899(n+1)`
-/

namespace A211038.P11396247947021592229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A326843 n).toNat * A210899 (n + 1)

end

end A211038.P11396247947021592229

/-! ## A211038.P5998034383973990724

`A060594(A326843(n)²)*A210899(n+1)`
-/

namespace A211038.P5998034383973990724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 (A326843 n ^ 2).toNat * A210899 (n + 1)

end

end A211038.P5998034383973990724

/-!
# A211040: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, one or three horizontal and vertical neighbors.

The programs for A211040, there is no canonical definition to state claims against.
-/

/-! ## A211040.P17014108423018003218

`A040000(n)*A210901(n+1)`
-/

namespace A211040.P17014108423018003218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A210901 (n + 1)

end

end A211040.P17014108423018003218

/-! ## A211040.P8223758182063501779

`gcd(2, A000302(n))*A210901(n+1)`
-/

namespace A211040.P8223758182063501779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000302 n) : ℤ) * A210901 (n + 1)

end

end A211040.P8223758182063501779

/-! ## A211040.P14725870725901720013

`A014963(A001316(n))*A210901(n+1)`
-/

namespace A211040.P14725870725901720013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A210901 (n + 1)

end

end A211040.P14725870725901720013

/-! ## A211040.P13833208555728117871

`A020639(A002445(n))*A210901(n+1)`
-/

namespace A211040.P13833208555728117871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A002445 n).toNat * A210901 (n + 1)

end

end A211040.P13833208555728117871

/-!
# A211041: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to two or three horizontal and vertical neighbors.

The programs for A211041, there is no canonical definition to state claims against.
-/

/-! ## A211041.P18338172069356614429

`A339612(or(n, a(n-1)))+5` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A211041.P18338172069356614429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n a =>
  A339612 (Int.lor (n : ℤ) (a (n - 1))).toNat + 5

end

end A211041.P18338172069356614429

/-! ## A211041.P13319031134131001265

`A295989(2*A348590(n))`
-/

namespace A211041.P13319031134131001265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295989 (2 * A348590 n).toNat

end

end A211041.P13319031134131001265

/-!
# A211042: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, two or three horizontal and vertical neighbors.

The programs for A211042, there is no canonical definition to state claims against.
-/

/-! ## A211042.P14696848069889552692

`A026491(A210902(n+1)-1)`
-/

namespace A211042.P14696848069889552692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026491 (A210902 (n + 1) - 1).toNat

end

end A211042.P14696848069889552692

/-!
# A211043: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to one, two or three horizontal and vertical neighbors.

The programs for A211043, there is no canonical definition to state claims against.
-/

/-! ## A211043.P4357935653932875842

`A040001(n²-n)*A210903(n+1)`
-/

namespace A211043.P4357935653932875842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n ^ 2 - n) * A210903 (n + 1)

end

end A211043.P4357935653932875842

/-! ## A211043.P14404752382165529712

`A014963(A011782(n))*A210903(n+1)`
-/

namespace A211043.P14404752382165529712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A011782 n).toNat * A210903 (n + 1)

end

end A211043.P14404752382165529712

/-! ## A211043.P16981717188850329149

`A020639(A105696(n))*A210903(n+1)`
-/

namespace A211043.P16981717188850329149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A105696 n).toNat * A210903 (n + 1)

end

end A211043.P16981717188850329149

/-! ## A211043.P12779557543331954623

`A020639(A000061(n+1))*A210903(n+1)`
-/

namespace A211043.P12779557543331954623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000061 (n + 1)).toNat * A210903 (n + 1)

end

end A211043.P12779557543331954623

/-! ## A211043.P12642785011429820002

`A020639(A327644(n))*A210903(n+1)`
-/

namespace A211043.P12642785011429820002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A327644 n).toNat * A210903 (n + 1)

end

end A211043.P12642785011429820002

/-!
# A211045: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, one or four horizontal and vertical neighbors.

The programs for A211045, there is no canonical definition to state claims against.
-/

/-! ## A211045.P1910348366517947965

`A000122(n²)*A210905(n+1)`
-/

namespace A211045.P1910348366517947965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) * A210905 (n + 1)

end

end A211045.P1910348366517947965

/-! ## A211045.P11905040820454644037

`(A057427(n)+1)*A210905(n+1)`
-/

namespace A211045.P11905040820454644037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 1) * A210905 (n + 1)

end

end A211045.P11905040820454644037

/-! ## A211045.P8170714827533005452

`gcd(2, A000122(n))*A210905(n+1)`
-/

namespace A211045.P8170714827533005452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000122 n) : ℤ) * A210905 (n + 1)

end

end A211045.P8170714827533005452

/-! ## A211045.P5263376322417316641

`A014963(A000079(n))*A210905(n+1)`
-/

namespace A211045.P5263376322417316641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000079 n).toNat * A210905 (n + 1)

end

end A211045.P5263376322417316641

/-! ## A211045.P1732516773899671101

`A014963(A001316(n))*A210905(n+1)`
-/

namespace A211045.P1732516773899671101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A210905 (n + 1)

end

end A211045.P1732516773899671101

/-!
# A211046: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, two or four horizontal and vertical neighbors.

The programs for A211046, there is no canonical definition to state claims against.
-/

/-! ## A211046.P17613615287727208857

`A319703(n+1)+A004273(A210906(n+1))`
-/

namespace A211046.P17613615287727208857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319703 (n + 1) + A004273 (A210906 (n + 1)).toNat

end

end A211046.P17613615287727208857

/-!
# A211047: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to one, two or four horizontal and vertical neighbors.

The programs for A211047, there is no canonical definition to state claims against.
-/

/-! ## A211047.P1250042518763443988

`∑[char[A082639(n+1)]]*A210907(n+1)`
-/

namespace A211047.P1250042518763443988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082639 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A210907 (n + 1)

end

end A211047.P1250042518763443988

/-! ## A211047.P14278029750581049114

`∑[char[A110131(n+1)]]*A210907(n+1)`
-/

namespace A211047.P14278029750581049114
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110131 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A210907 (n + 1)

end

end A211047.P14278029750581049114

/-! ## A211047.P14138868145643174778

`A020639(ceil(2^(n-1)))*A210907(n+1)`
-/

namespace A211047.P14138868145643174778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat * A210907 (n + 1)

end

end A211047.P14138868145643174778

/-! ## A211047.P12332781746653837302

`(char[A114233(n+3)]+1)*A210907(n+1)`
-/

namespace A211047.P12332781746653837302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114233 (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℤ) * A210907 (n + 1)

end

end A211047.P12332781746653837302

/-! ## A211047.P12835987639187656111

`A001221(A003945(n))*A210907(n+1)`
-/

namespace A211047.P12835987639187656111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A003945 n).toNat * A210907 (n + 1)

end

end A211047.P12835987639187656111

/-!
# A211049: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, one, three or four horizontal and vertical neighbors.

The programs for A211049, there is no canonical definition to state claims against.
-/

/-! ## A211049.P2148106440953135764

`2*A210909(n+1)-A000007(n)`
-/

namespace A211049.P2148106440953135764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210909 (n + 1) - A000007 n

end

end A211049.P2148106440953135764

/-! ## A211049.P16123681771978466437

`gcd(2, A002457(n))*A210909(n+1)`
-/

namespace A211049.P16123681771978466437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A002457 n) : ℤ) * A210909 (n + 1)

end

end A211049.P16123681771978466437

/-! ## A211049.P9497716582153113761

`gcd(6, A015889(n+1))*A210909(n+1)`
-/

namespace A211049.P9497716582153113761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 6 (A015889 (n + 1)) : ℤ) * A210909 (n + 1)

end

end A211049.P9497716582153113761

/-! ## A211049.P5292517321972110984

`∏{e}[A020639(n+1)², #*A210909(n+1)]`
-/

namespace A211049.P5292517321972110984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p : ℤ) * A210909 (n + 1)

end

end A211049.P5292517321972110984

/-! ## A211049.P1490025691624464802

`A020639(∏{e}[n+1, 2^#])*A210909(n+1)`
-/

namespace A211049.P1490025691624464802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) * A210909 (n + 1)

end

end A211049.P1490025691624464802

/-!
# A211050: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to two, three or four horizontal and vertical neighbors.

The programs for A211050, there is no canonical definition to state claims against.
-/

/-! ## A211050.P14459116140461093528

`A057428(n)+2*A192996(n+1)`
-/

namespace A211050.P14459116140461093528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + 2 * A192996 (n + 1)

end

end A211050.P14459116140461093528

/-! ## A211050.P12080657600164819671

`2*A192996(n+1)-A057427(n)`
-/

namespace A211050.P12080657600164819671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192996 (n + 1) - A057427 n

end

end A211050.P12080657600164819671

/-!
# A211051: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to zero, two, three or four horizontal and vertical neighbors.

The programs for A211051, there is no canonical definition to state claims against.
-/

/-! ## A211051.P2053530577164640146

`2*A210910(n+1)-1`
-/

namespace A211051.P2053530577164640146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210910 (n + 1) - 1

end

end A211051.P2053530577164640146

/-! ## A211051.P3259490857865288664

`A008683(A051698(n))+2*A210910(n+1)`
-/

namespace A211051.P3259490857865288664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A051698 n).toNat + 2 * A210910 (n + 1)

end

end A211051.P3259490857865288664

/-! ## A211051.P13261758008476162007

`A008683(A072828(n+1))+2*A210910(n+1)`
-/

namespace A211051.P13261758008476162007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A072828 (n + 1)).toNat + 2 * A210910 (n + 1)

end

end A211051.P13261758008476162007

/-! ## A211051.P10519492892993622234

`A008683(A181758(n+1))+2*A210910(n+1)`
-/

namespace A211051.P10519492892993622234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A181758 (n + 1)).toNat + 2 * A210910 (n + 1)

end

end A211051.P10519492892993622234

/-! ## A211051.P8572849364609644170

`A008683(A270310(n+1))+2*A210910(n+1)`
-/

namespace A211051.P8572849364609644170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A270310 (n + 1)).toNat + 2 * A210910 (n + 1)

end

end A211051.P8572849364609644170

/-!
# A211052: 1/3 the number of n X n 0..2 symmetric matrices with every element equal to one, two, three or four horizontal and vertical neighbors.

The programs for A211052, there is no canonical definition to state claims against.
-/

/-! ## A211052.P4718122167275842833

`A004273(A192639(n+1))`
-/

namespace A211052.P4718122167275842833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A192639 (n + 1)).toNat

end

end A211052.P4718122167275842833

/-!
# A211053: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant n.

The programs for A211053, there is no canonical definition to state claims against.
-/

/-! ## A211053.P10008401118535280203

`A211061(1+n)-A211060(n+1)`
-/

namespace A211053.P10008401118535280203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211061 (1 + n) - A211060 (n + 1)

end

end A211053.P10008401118535280203

/-! ## A211053.P7038613490443452672

`A211057(n+1)+A211061(n+1)-A211058(n+1)`
-/

namespace A211053.P7038613490443452672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211057 (n + 1) + (A211061 (n + 1) - A211058 (n + 1))

end

end A211053.P7038613490443452672

/-! ## A211053.P15324636564524835187

`(n+1)^4-A212108(n+1)-A211060(n+1)`
-/

namespace A211053.P15324636564524835187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A212108 (n + 1) - A211060 (n + 1)

end

end A211053.P15324636564524835187

/-! ## A211053.P13148539105661410915

`A000290(n+1)²%A212108(n+1)-A211060(n+1)`
-/

namespace A211053.P13148539105661410915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (n + 1) ^ 2) (A212108 (n + 1)) - A211060 (n + 1)

end

end A211053.P13148539105661410915

/-! ## A211053.P15446124899106512123

`A241496(2*n)²%A212108(n+1)-A211060(n+1)`
-/

namespace A211053.P15446124899106512123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241496 (2 * n) ^ 2) (A212108 (n + 1)) - A211060 (n + 1)

end

end A211053.P15446124899106512123

/-! ## A211053.P13343567031139412743

`A212109(n+1)-A212108(n+1)`
-/

namespace A211053.P13343567031139412743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212109 (n + 1) - A212108 (n + 1)

end

end A211053.P13343567031139412743

/-! ## A211053.P8717917461959109653

`A212109(A028310(n+1))%A212108(n+1)`
-/

namespace A211053.P8717917461959109653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212109 (A028310 (n + 1)).toNat) (A212108 (n + 1))

end

end A211053.P8717917461959109653

/-! ## A211053.P3825024894506726142

`(A211069(n+1)-A211070(n+1))/2`
-/

namespace A211053.P3825024894506726142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211069 (n + 1) - A211070 (n + 1) : ℚ) / 2

end

end A211053.P3825024894506726142

/-! ## A211053.P3883917235153461424

`A014682(A211069(n+1)-A211070(n+1))`
-/

namespace A211053.P3883917235153461424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A211069 (n + 1) - A211070 (n + 1)).toNat

end

end A211053.P3883917235153461424

/-!
# A211056: Number of 2 X 2 nonsingular matrices having all terms in {1,...,n}.

The programs for A211056, the canonical program `A211056.P4517017241335993892` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211056 has offset 1).

The definition of A211056 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 255 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211056.P13223917266757987131

`∑[Δ[n^4]-Δ[A134506(n)]]`
-/

namespace A211056.P13223917266757987131
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (f3 (n + 1) - f3 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211056.P13223917266757987131

namespace A211056

/-- `∑[Δ[n^4]-Δ[A134506(n)]]` -/
def P13223917266757987131.Spec : Prop :=
  ∀ n, P13223917266757987131.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P7270709236286278943

`(1+n)^4-A134506(n+1)`
-/

namespace A211056.P7270709236286278943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 4 : ℤ) - A134506 (n + 1)

end

end A211056.P7270709236286278943

namespace A211056

/-- `(1+n)^4-A134506(n+1)` -/
def P7270709236286278943.Spec : Prop :=
  ∀ n, P7270709236286278943.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P13057498409490249731

`2*((n+1)^4-A211058(n+1))`
-/

namespace A211056.P13057498409490249731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n + 1) ^ 4 : ℤ) - A211058 (n + 1))

end

end A211056.P13057498409490249731

namespace A211056

/-- `2*((n+1)^4-A211058(n+1))` -/
def P13057498409490249731.Spec : Prop :=
  ∀ n, P13057498409490249731.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P10539701943577907056

`2*(C((n+1)²+1, 2)-A018806(n+1))`
-/

namespace A211056.P10539701943577907056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose ((n + 1) ^ 2 + 1) 2 : ℤ) - A018806 (n + 1))

end

end A211056.P10539701943577907056

namespace A211056

/-- `2*(C((n+1)²+1, 2)-A018806(n+1))` -/
def P10539701943577907056.Spec : Prop :=
  ∀ n, P10539701943577907056.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P4517017241335993892

`2*(∑[A005898(n)]-A018806(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A211056

/-- `2*(∑[A005898(n)]-A018806(n+1))` -/
def P4517017241335993892.Spec : Prop :=
  ∀ n, P4517017241335993892.a n = A211056 (n + 1)

theorem P4517017241335993892.correct : P4517017241335993892.Spec := by
  intro n
  simp only [A211056, Nat.add_sub_cancel]

end A211056

/-! ## A211056.P6408224132497747305

`A211065(n+1)+2*A211067(n+1)`
-/

namespace A211056.P6408224132497747305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211065 (n + 1) + 2 * A211067 (n + 1)

end

end A211056.P6408224132497747305

namespace A211056

/-- `A211065(n+1)+2*A211067(n+1)` -/
def P6408224132497747305.Spec : Prop :=
  ∀ n, P6408224132497747305.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P15270352262147904391

`2*(A211068(n+1)+A211067(n+1))`
-/

namespace A211056.P15270352262147904391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A211068 (n + 1) + A211067 (n + 1))

end

end A211056.P15270352262147904391

namespace A211056

/-- `2*(A211068(n+1)+A211067(n+1))` -/
def P15270352262147904391.Spec : Prop :=
  ∀ n, P15270352262147904391.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P15988780932382963546

`A210369(n)+A210370(n)-A134506(n+1)`
-/

namespace A211056.P15988780932382963546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210369 n + (A210370 n - A134506 (n + 1))

end

end A211056.P15988780932382963546

namespace A211056

/-- `A210369(n)+A210370(n)-A134506(n+1)` -/
def P15988780932382963546.Spec : Prop :=
  ∀ n, P15988780932382963546.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P13769807919459413491

`A210378(n)+A210379(n)-A134506(n+1)`
-/

namespace A211056.P13769807919459413491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210378 n + (A210379 n - A134506 (n + 1))

end

end A211056.P13769807919459413491

namespace A211056

/-- `A210378(n)+A210379(n)-A134506(n+1)` -/
def P13769807919459413491.Spec : Prop :=
  ∀ n, P13769807919459413491.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P4087359017286149204

`A211064(n+1)+A211065(n+1)-A134506(n+1)`
-/

namespace A211056.P4087359017286149204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211064 (n + 1) + (A211065 (n + 1) - A134506 (n + 1))

end

end A211056.P4087359017286149204

namespace A211056

/-- `A211064(n+1)+A211065(n+1)-A134506(n+1)` -/
def P4087359017286149204.Spec : Prop :=
  ∀ n, P4087359017286149204.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P1882366048651830327

`2*A211059(n+1)`
-/

namespace A211056.P1882366048651830327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A211059 (n + 1)

end

end A211056.P1882366048651830327

namespace A211056

/-- `2*A211059(n+1)` -/
def P1882366048651830327.Spec : Prop :=
  ∀ n, P1882366048651830327.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P15667497523889464507

`4*A211059(-xor(n, -1))/2`
-/

namespace A211056.P15667497523889464507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((A211059 (-Int.xor (n : ℤ) (-1)).toNat : ℚ) / 2)

end

end A211056.P15667497523889464507

namespace A211056

/-- `4*A211059(-xor(n, -1))/2` -/
def P15667497523889464507.Spec : Prop :=
  ∀ n, P15667497523889464507.a n = (A211056 (n + 1) : ℚ)

end A211056

/-! ## A211056.P18322435295683704704

`A211059(n+1)+A211059(-xor(n, -1))`
-/

namespace A211056.P18322435295683704704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (n + 1) + A211059 (-Int.xor (n : ℤ) (-1)).toNat

end

end A211056.P18322435295683704704

namespace A211056

/-- `A211059(n+1)+A211059(-xor(n, -1))` -/
def P18322435295683704704.Spec : Prop :=
  ∀ n, P18322435295683704704.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P6078435491429083498

`A211059(A000027(n+1))+A211059(n+1)`
-/

namespace A211056.P6078435491429083498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (A000027 (n + 1)).toNat + A211059 (n + 1)

end

end A211056.P6078435491429083498

namespace A211056

/-- `A211059(A000027(n+1))+A211059(n+1)` -/
def P6078435491429083498.Spec : Prop :=
  ∀ n, P6078435491429083498.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P11054539711753200550

`A211059(A028310(n+1))+A211059(n+1)`
-/

namespace A211056.P11054539711753200550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (A028310 (n + 1)).toNat + A211059 (n + 1)

end

end A211056.P11054539711753200550

namespace A211056

/-- `A211059(A028310(n+1))+A211059(n+1)` -/
def P11054539711753200550.Spec : Prop :=
  ∀ n, P11054539711753200550.a n = A211056 (n + 1)

end A211056

/-! ## A211056.P15118028133682577436

`2*(A212054(n+1)+A196227(n+1))`
-/

namespace A211056.P15118028133682577436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A212054 (n + 1) + A196227 (n + 1))

end

end A211056.P15118028133682577436

namespace A211056

/-- `2*(A212054(n+1)+A196227(n+1))` -/
def P15118028133682577436.Spec : Prop :=
  ∀ n, P15118028133682577436.a n = A211056 (n + 1)

end A211056

/-!
# A211057: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant in the closed interval [0,n].

The programs for A211057, there is no canonical definition to state claims against.
-/

/-! ## A211057.P9151297395939459268

`A211058(1+n)-A211060(n+1)`
-/

namespace A211057.P9151297395939459268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (1 + n) - A211060 (n + 1)

end

end A211057.P9151297395939459268

/-! ## A211057.P2163813079436725891

`A018806(n+1)+C((n+1)², 2)-A211060(n+1)`
-/

namespace A211057.P2163813079436725891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018806 (n + 1) + (Nat.choose ((n + 1) ^ 2) 2 : ℤ) - A211060 (n + 1)

end

end A211057.P2163813079436725891

/-! ## A211057.P11117852442269587028

`A211058(n+1)+A057428(n)*A211060(n+1)`
-/

namespace A211057.P11117852442269587028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) + A057428 n * A211060 (n + 1)

end

end A211057.P11117852442269587028

/-! ## A211057.P2999478728010444855

`A018806(n+1)+A083374(n+1)-A211060(n+1)`
-/

namespace A211057.P2999478728010444855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018806 (n + 1) + (A083374 (n + 1) - A211060 (n + 1))

end

end A211057.P2999478728010444855

/-! ## A211057.P14698385964240051299

`A211053(n+1)+A211058(n+1)-A211061(n+1)`
-/

namespace A211057.P14698385964240051299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211053 (n + 1) + (A211058 (n + 1) - A211061 (n + 1))

end

end A211057.P14698385964240051299

/-! ## A211057.P3068565323588332457

`A211066(n+1)+A211068(n+1)-A211060(n+1)`
-/

namespace A211057.P3068565323588332457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211066 (n + 1) + (A211068 (n + 1) - A211060 (n + 1))

end

end A211057.P3068565323588332457

/-! ## A211057.P1869262598984715626

`(n+1)^4-A211059(n+1)-A211060(n+1)`
-/

namespace A211057.P1869262598984715626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A211059 (n + 1) - A211060 (n + 1)

end

end A211057.P1869262598984715626

/-! ## A211057.P5728984545043158327

`A212109(n+1)-A211059(n+1)`
-/

namespace A211057.P5728984545043158327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212109 (n + 1) - A211059 (n + 1)

end

end A211057.P5728984545043158327

/-! ## A211057.P8338002797094171212

`A211058(n+1)-((n+1)²²-A212109(n+1))`
-/

namespace A211057.P8338002797094171212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) - ((((n + 1) ^ 2) ^ 2 : ℤ) - A212109 (n + 1))

end

end A211057.P8338002797094171212

/-!
# A211058: Number of 2 X 2 matrices having all terms in {1,...,n} and nonnegative determinant.

The programs for A211058, the canonical program `A211058.P5210931366542978941` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211058 has offset 1).

The definition of A211058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211058.P5210931366542978941

`A018806(n+1)+C((n+1)², 2)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A211058

/-- `A018806(n+1)+C((n+1)², 2)` -/
def P5210931366542978941.Spec : Prop :=
  ∀ n, P5210931366542978941.a n = A211058 (n + 1)

theorem P5210931366542978941.correct : P5210931366542978941.Spec := by
  intro n
  simp only [A211058, Nat.add_sub_cancel]

end A211058

/-! ## A211058.P2615233233671846015

`∑[Δ[n^4]+Δ[A134506(n)]]/2`
-/

namespace A211058.P2615233233671846015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + (f3 (n + 1) - f3 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A211058.P2615233233671846015

namespace A211058

/-- `∑[Δ[n^4]+Δ[A134506(n)]]/2` -/
def P2615233233671846015.Spec : Prop :=
  ∀ n, P2615233233671846015.a n = (A211058 (n + 1) : ℚ)

end A211058

/-! ## A211058.P7353007334421016245

`A083374(n+1)+A018806(n+1)`
-/

namespace A211058.P7353007334421016245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + A018806 (n + 1)

end

end A211058.P7353007334421016245

namespace A211058

/-- `A083374(n+1)+A018806(n+1)` -/
def P7353007334421016245.Spec : Prop :=
  ∀ n, P7353007334421016245.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P3324402221958249101

`A211060(n+1)+A211057(n+1)`
-/

namespace A211058.P3324402221958249101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211060 (n + 1) + A211057 (n + 1)

end

end A211058.P3324402221958249101

namespace A211058

/-- `A211060(n+1)+A211057(n+1)` -/
def P3324402221958249101.Spec : Prop :=
  ∀ n, P3324402221958249101.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P10436655391466535345

`A211068(n+1)+A211066(n+1)`
-/

namespace A211058.P10436655391466535345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211068 (n + 1) + A211066 (n + 1)

end

end A211058.P10436655391466535345

namespace A211058

/-- `A211068(n+1)+A211066(n+1)` -/
def P10436655391466535345.Spec : Prop :=
  ∀ n, P10436655391466535345.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P10633115440626256809

`A210290(n+1)-A015237(n+2)`
-/

namespace A211058.P10633115440626256809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210290 (n + 1) - A015237 (n + 2)

end

end A211058.P10633115440626256809

namespace A211058

/-- `A210290(n+1)-A015237(n+2)` -/
def P10633115440626256809.Spec : Prop :=
  ∀ n, P10633115440626256809.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P16023603472448750457

`A083374(n+1)+∑[A344598(n+1)]`
-/

namespace A211058.P16023603472448750457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344598 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211058.P16023603472448750457

namespace A211058

/-- `A083374(n+1)+∑[A344598(n+1)]` -/
def P16023603472448750457.Spec : Prop :=
  ∀ n, P16023603472448750457.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P1491521576476552180

`A211066(n+1)+A211065(n+1)/2`
-/

namespace A211058.P1491521576476552180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211066 (n + 1) : ℚ) + (A211065 (n + 1) : ℚ) / 2

end

end A211058.P1491521576476552180

namespace A211058

/-- `A211066(n+1)+A211065(n+1)/2` -/
def P1491521576476552180.Spec : Prop :=
  ∀ n, P1491521576476552180.a n = (A211058 (n + 1) : ℚ)

end A211058

/-! ## A211058.P6766397696153581760

`A083374(n+1)+(A134506(n+1)+(n+1)²)/2`
-/

namespace A211058.P6766397696153581760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083374 (n + 1) : ℚ) + (A134506 (n + 1) + ((n + 1) ^ 2 : ℤ) : ℚ) / 2

end

end A211058.P6766397696153581760

namespace A211058

/-- `A083374(n+1)+(A134506(n+1)+(n+1)²)/2` -/
def P6766397696153581760.Spec : Prop :=
  ∀ n, P6766397696153581760.a n = (A211058 (n + 1) : ℚ)

end A211058

/-! ## A211058.P1436739075461359095

`A083374(n+1)+∑[2*A006579(n+1)+1+n]`
-/

namespace A211058.P1436739075461359095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006579 (n + 1) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211058.P1436739075461359095

namespace A211058

/-- `A083374(n+1)+∑[2*A006579(n+1)+1+n]` -/
def P1436739075461359095.Spec : Prop :=
  ∀ n, P1436739075461359095.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P17153330719791831658

`A083374(n+1)+∑[2*A018804(n+1)-(n+1)]`
-/

namespace A211058.P17153330719791831658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018804 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211058.P17153330719791831658

namespace A211058

/-- `A083374(n+1)+∑[2*A018804(n+1)-(n+1)]` -/
def P17153330719791831658.Spec : Prop :=
  ∀ n, P17153330719791831658.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P1521239306112443680

`A083374(n+1)+A272718(n+1)+A178881(n+1)`
-/

namespace A211058.P1521239306112443680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + (A272718 (n + 1) + A178881 (n + 1))

end

end A211058.P1521239306112443680

namespace A211058

/-- `A083374(n+1)+A272718(n+1)+A178881(n+1)` -/
def P1521239306112443680.Spec : Prop :=
  ∀ n, P1521239306112443680.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P104740533216660365

`A134506(n+1)+A211068(n+1)+A211067(n+1)`
-/

namespace A211058.P104740533216660365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 (n + 1) + (A211068 (n + 1) + A211067 (n + 1))

end

end A211058.P104740533216660365

namespace A211058

/-- `A134506(n+1)+A211068(n+1)+A211067(n+1)` -/
def P104740533216660365.Spec : Prop :=
  ∀ n, P104740533216660365.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P8436515196298210717

`A211064(n+1)+A211068(n+1)-A211067(n+1)`
-/

namespace A211058.P8436515196298210717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211064 (n + 1) + (A211068 (n + 1) - A211067 (n + 1))

end

end A211058.P8436515196298210717

namespace A211058

/-- `A211064(n+1)+A211068(n+1)-A211067(n+1)` -/
def P8436515196298210717.Spec : Prop :=
  ∀ n, P8436515196298210717.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P3536094966224644768

`A212053(n+1)-A196227(n+1)`
-/

namespace A211058.P3536094966224644768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212053 (n + 1) - A196227 (n + 1)

end

end A211058.P3536094966224644768

namespace A211058

/-- `A212053(n+1)-A196227(n+1)` -/
def P3536094966224644768.Spec : Prop :=
  ∀ n, P3536094966224644768.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P13653422200919225013

`(n+1)^4-A211059(n+1)`
-/

namespace A211058.P13653422200919225013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A211059 (n + 1)

end

end A211058.P13653422200919225013

namespace A211058

/-- `(n+1)^4-A211059(n+1)` -/
def P13653422200919225013.Spec : Prop :=
  ∀ n, P13653422200919225013.a n = A211058 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13653422200919225013.correct : P13653422200919225013.Spec := by
  intro n
  simp only [A211058, Nat.add_sub_cancel, A211058.P13653422200919225013.a, A211058.P5210931366542978941.a, A018806, A018806.P11565272913801985938.f1, A018806.P11565272913801985938.a, A211059, A211059.P885985816871605879.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A211058

/-! ## A211058.P8882391267666516494

`A211059(n+1)+A134506(n+1)`
-/

namespace A211058.P8882391267666516494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (n + 1) + A134506 (n + 1)

end

end A211058.P8882391267666516494

namespace A211058

/-- `A211059(n+1)+A134506(n+1)` -/
def P8882391267666516494.Spec : Prop :=
  ∀ n, P8882391267666516494.a n = A211058 (n + 1)

end A211058

/-! ## A211058.P2751403584841037238

`A018806(n+1)+A000217(n*(n+2))`
-/

namespace A211058.P2751403584841037238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018806 (n + 1) + A000217 (n * (n + 2))

end

end A211058.P2751403584841037238

namespace A211058

/-- `A018806(n+1)+A000217(n*(n+2))` -/
def P2751403584841037238.Spec : Prop :=
  ∀ n, P2751403584841037238.a n = A211058 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2751403584841037238.correct : P2751403584841037238.Spec := by
  intro n
  simp only [A211058, Nat.add_sub_cancel, A211058.P2751403584841037238.a, A211058.P5210931366542978941.a, A000217, A000217.P10269402890581615239.a, A018806, A018806.P11565272913801985938.f1, A018806.P11565272913801985938.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A211058

/-!
# A211059: Number of 2 X 2 matrices having all terms in {1,...,n} and positive determinant.

The programs for A211059, the canonical program `A211059.P885985816871605879` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211059 has offset 1).

The definition of A211059 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211059.P11941235192116784061

`A211056(1+n)/2`
-/

namespace A211059.P11941235192116784061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211056 (1 + n) : ℚ) / 2

end

end A211059.P11941235192116784061

namespace A211059

/-- `A211056(1+n)/2` -/
def P11941235192116784061.Spec : Prop :=
  ∀ n, P11941235192116784061.a n = (A211059 (n + 1) : ℚ)

end A211059

/-! ## A211059.P885985816871605879

`(n+1)^4-A211058(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A211059

/-- `(n+1)^4-A211058(n+1)` -/
def P885985816871605879.Spec : Prop :=
  ∀ n, P885985816871605879.a n = A211059 (n + 1)

theorem P885985816871605879.correct : P885985816871605879.Spec := by
  intro n
  simp only [A211059, Nat.add_sub_cancel]

end A211059

/-! ## A211059.P14044887305586410795

`∑[(Δ[n^4]-Δ[A134506(n)])/2]`
-/

namespace A211059.P14044887305586410795
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (f3 (n + 1) - f3 n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211059.P14044887305586410795

namespace A211059

/-- `∑[(Δ[n^4]-Δ[A134506(n)])/2]` -/
def P14044887305586410795.Spec : Prop :=
  ∀ n, P14044887305586410795.a n = (A211059 (n + 1) : ℚ)

end A211059

/-! ## A211059.P16749915386666043684

`((n+1)^4-A134506(n+1))/2`
-/

namespace A211059.P16749915386666043684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 4 : ℤ) - A134506 (n + 1) : ℚ) / 2

end

end A211059.P16749915386666043684

namespace A211059

/-- `((n+1)^4-A134506(n+1))/2` -/
def P16749915386666043684.Spec : Prop :=
  ∀ n, P16749915386666043684.a n = (A211059 (n + 1) : ℚ)

end A211059

/-! ## A211059.P11704627239890177916

`C((n+1)²+1, 2)-A018806(n+1)`
-/

namespace A211059.P11704627239890177916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((n + 1) ^ 2 + 1) 2 : ℤ) - A018806 (n + 1)

end

end A211059.P11704627239890177916

namespace A211059

/-- `C((n+1)²+1, 2)-A018806(n+1)` -/
def P11704627239890177916.Spec : Prop :=
  ∀ n, P11704627239890177916.a n = A211059 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11704627239890177916.correct : P11704627239890177916.Spec := by
  intro n
  simp only [A211059, Nat.add_sub_cancel, A211059.P11704627239890177916.a, A211059.P885985816871605879.a, A018806, A018806.P11565272913801985938.f1, A018806.P11565272913801985938.a, A211058, A211058.P5210931366542978941.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A211059

/-! ## A211059.P8797744729247165359

`∑[A005898(n)]-A018806(n+1)`
-/

namespace A211059.P8797744729247165359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A018806 (n + 1)

end

end A211059.P8797744729247165359

namespace A211059

/-- `∑[A005898(n)]-A018806(n+1)` -/
def P8797744729247165359.Spec : Prop :=
  ∀ n, P8797744729247165359.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P108041060383966306

`Δ[A000538(n)]%A211058(n+1)`
-/

namespace A211059.P108041060383966306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A211058 (n + 1))

end

end A211059.P108041060383966306

namespace A211059

/-- `Δ[A000538(n)]%A211058(n+1)` -/
def P108041060383966306.Spec : Prop :=
  ∀ n, P108041060383966306.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P289650589241172619

`A211068(n+1)+A211067(n+1)`
-/

namespace A211059.P289650589241172619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211068 (n + 1) + A211067 (n + 1)

end

end A211059.P289650589241172619

namespace A211059

/-- `A211068(n+1)+A211067(n+1)` -/
def P289650589241172619.Spec : Prop :=
  ∀ n, P289650589241172619.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P1332849437611456237

`A211058(n+1)-A134506(n+1)`
-/

namespace A211059.P1332849437611456237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) - A134506 (n + 1)

end

end A211059.P1332849437611456237

namespace A211059

/-- `A211058(n+1)-A134506(n+1)` -/
def P1332849437611456237.Spec : Prop :=
  ∀ n, P1332849437611456237.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P15989355842010709518

`A000290(n+1)²%A211058(n+1)`
-/

namespace A211059.P15989355842010709518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (n + 1) ^ 2) (A211058 (n + 1))

end

end A211059.P15989355842010709518

namespace A211059

/-- `A000290(n+1)²%A211058(n+1)` -/
def P15989355842010709518.Spec : Prop :=
  ∀ n, P15989355842010709518.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P16961144759261244314

`∑[A005917(n+1)]%A211058(n+1)`
-/

namespace A211059.P16961144759261244314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A211058 (n + 1))

end

end A211059.P16961144759261244314

namespace A211059

/-- `∑[A005917(n+1)]%A211058(n+1)` -/
def P16961144759261244314.Spec : Prop :=
  ∀ n, P16961144759261244314.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P12871867036653079641

`A211067(n+1)+A211065(n+1)/2`
-/

namespace A211059.P12871867036653079641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211067 (n + 1) : ℚ) + (A211065 (n + 1) : ℚ) / 2

end

end A211059.P12871867036653079641

namespace A211059

/-- `A211067(n+1)+A211065(n+1)/2` -/
def P12871867036653079641.Spec : Prop :=
  ∀ n, P12871867036653079641.a n = (A211059 (n + 1) : ℚ)

end A211059

/-! ## A211059.P9413467862438174838

`A211066(n+1)+A211068(n+1)-A134506(n+1)`
-/

namespace A211059.P9413467862438174838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211066 (n + 1) + (A211068 (n + 1) - A134506 (n + 1))

end

end A211059.P9413467862438174838

namespace A211059

/-- `A211066(n+1)+A211068(n+1)-A134506(n+1)` -/
def P9413467862438174838.Spec : Prop :=
  ∀ n, P9413467862438174838.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P11053638260585941962

`A211064(n+1)+A211068(n+1)-A211066(n+1)`
-/

namespace A211059.P11053638260585941962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211064 (n + 1) + (A211068 (n + 1) - A211066 (n + 1))

end

end A211059.P11053638260585941962

namespace A211059

/-- `A211064(n+1)+A211068(n+1)-A211066(n+1)` -/
def P11053638260585941962.Spec : Prop :=
  ∀ n, P11053638260585941962.a n = A211059 (n + 1)

end A211059

/-! ## A211059.P15509382154519154924

`A212054(n+1)+A196227(n+1)`
-/

namespace A211059.P15509382154519154924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212054 (n + 1) + A196227 (n + 1)

end

end A211059.P15509382154519154924

namespace A211059

/-- `A212054(n+1)+A196227(n+1)` -/
def P15509382154519154924.Spec : Prop :=
  ∀ n, P15509382154519154924.a n = A211059 (n + 1)

end A211059

/-!
# A211060: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant >n.

The programs for A211060, there is no canonical definition to state claims against.
-/

/-! ## A211060.P4952397691383153928

`A211061(1+n)-A211053(n+1)`
-/

namespace A211060.P4952397691383153928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211061 (1 + n) - A211053 (n + 1)

end

end A211060.P4952397691383153928

/-! ## A211060.P10091142436535339405

`A211058(n+1)-A211057(n+1)`
-/

namespace A211060.P10091142436535339405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) - A211057 (n + 1)

end

end A211060.P10091142436535339405

/-! ## A211060.P2424560819647285688

`A211061(n+1)+A057428(n)*A211053(n+1)`
-/

namespace A211060.P2424560819647285688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211061 (n + 1) + A057428 n * A211053 (n + 1)

end

end A211060.P2424560819647285688

/-! ## A211060.P8508435172213464531

`A018806(n+1)+A083374(n+1)-A211057(n+1)`
-/

namespace A211060.P8508435172213464531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018806 (n + 1) + (A083374 (n + 1) - A211057 (n + 1))

end

end A211060.P8508435172213464531

/-! ## A211060.P11371589321855081206

`A211066(n+1)+A211068(n+1)-A211057(n+1)`
-/

namespace A211060.P11371589321855081206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211066 (n + 1) + (A211068 (n + 1) - A211057 (n + 1))

end

end A211060.P11371589321855081206

/-! ## A211060.P17154229926146042816

`(n+1)^4-A212108(n+1)-A211053(n+1)`
-/

namespace A211060.P17154229926146042816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A212108 (n + 1) - A211053 (n + 1)

end

end A211060.P17154229926146042816

/-! ## A211060.P1930746909211504647

`A000290(n+1)²%A212108(n+1)-A211053(n+1)`
-/

namespace A211060.P1930746909211504647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (n + 1) ^ 2) (A212108 (n + 1)) - A211053 (n + 1)

end

end A211060.P1930746909211504647

/-! ## A211060.P8123627126638264108

`A241496(2*n)²%A212108(n+1)-A211053(n+1)`
-/

namespace A211060.P8123627126638264108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241496 (2 * n) ^ 2) (A212108 (n + 1)) - A211053 (n + 1)

end

end A211060.P8123627126638264108

/-! ## A211060.P10809225886875729891

`(n+1)^4-A212109(n+1)`
-/

namespace A211060.P10809225886875729891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A212109 (n + 1)

end

end A211060.P10809225886875729891

/-!
# A211061: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant >= n.

The programs for A211061, there is no canonical definition to state claims against.
-/

/-! ## A211061.P3976247423652237189

`A211060(1+n)+A211053(n+1)`
-/

namespace A211061.P3976247423652237189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211060 (1 + n) + A211053 (n + 1)

end

end A211061.P3976247423652237189

/-! ## A211061.P15367588672396122976

`A211053(n+1)+A211058(n+1)-A211057(n+1)`
-/

namespace A211061.P15367588672396122976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211053 (n + 1) + (A211058 (n + 1) - A211057 (n + 1))

end

end A211061.P15367588672396122976

/-! ## A211061.P1887395986040196345

`A211053(n+1)+A211066(n+1)+A211068(n+1)-A211057(n+1)`
-/

namespace A211061.P1887395986040196345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211053 (n + 1) + (A211066 (n + 1) + (A211068 (n + 1) - A211057 (n + 1)))

end

end A211061.P1887395986040196345

/-! ## A211061.P7948550352219688917

`(n+1)^4-A212108(n+1)`
-/

namespace A211061.P7948550352219688917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A212108 (n + 1)

end

end A211061.P7948550352219688917

/-! ## A211061.P17513306106949275328

`A000290(n+1)²%A212108(n+1)`
-/

namespace A211061.P17513306106949275328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 (n + 1) ^ 2) (A212108 (n + 1))

end

end A211061.P17513306106949275328

/-! ## A211061.P1094446802398731095

`A241496(2*n)²%A212108(n+1)`
-/

namespace A211061.P1094446802398731095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241496 (2 * n) ^ 2) (A212108 (n + 1))

end

end A211061.P1094446802398731095

/-! ## A211061.P4551660123327263642

`A212740(n)+A212741(n)-A212108(n+1)`
-/

namespace A211061.P4551660123327263642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212740 n + (A212741 n - A212108 (n + 1))

end

end A211061.P4551660123327263642

/-! ## A211061.P2304319509611108112

`A212742(n)+A212743(n)-A212108(n+1)`
-/

namespace A211061.P2304319509611108112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212742 n + (A212743 n - A212108 (n + 1))

end

end A211061.P2304319509611108112

/-! ## A211061.P4510870939091752926

`A212740(n+1)+A212743(n)-A212108(n+1)`
-/

namespace A211061.P4510870939091752926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212740 (n + 1) + (A212743 n - A212108 (n + 1))

end

end A211061.P4510870939091752926

/-! ## A211061.P5423271247233580156

`A211787(n+1)+A211797(n+1)-A212108(n+1)`
-/

namespace A211061.P5423271247233580156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211787 (n + 1) + (A211797 (n + 1) - A212108 (n + 1))

end

end A211061.P5423271247233580156

/-! ## A211061.P6553163323590861803

`A212088(n+1)+A212089(n+1)-A212108(n+1)`
-/

namespace A211061.P6553163323590861803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212088 (n + 1) + (A212089 (n + 1) - A212108 (n + 1))

end

end A211061.P6553163323590861803

/-! ## A211061.P12173420618949824560

`A212134(n+1)+A212135(n+1)-A212108(n+1)`
-/

namespace A211061.P12173420618949824560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212134 (n + 1) + (A212135 (n + 1) - A212108 (n + 1))

end

end A211061.P12173420618949824560

/-! ## A211061.P8598466146928551857

`A212249(n+1)+A212250(n+1)-A212108(n+1)`
-/

namespace A211061.P8598466146928551857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212249 (n + 1) + (A212250 (n + 1) - A212108 (n + 1))

end

end A211061.P8598466146928551857

/-! ## A211061.P17398701547888773075

`A211053(n+1)+(n+1)²²-A212109(n+1)`
-/

namespace A211061.P17398701547888773075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211053 (n + 1) + ((((n + 1) ^ 2) ^ 2 : ℤ) - A212109 (n + 1))

end

end A211061.P17398701547888773075

/-! ## A211061.P238590367544230099

`A212104(n+1)+A212105(n+1)-A212108(n+1)`
-/

namespace A211061.P238590367544230099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212104 (n + 1) + (A212105 (n + 1) - A212108 (n + 1))

end

end A211061.P238590367544230099

/-! ## A211061.P12220549189033280238

`A212106(n+1)+A212107(n+1)-A212108(n+1)`
-/

namespace A211061.P12220549189033280238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212106 (n + 1) + (A212107 (n + 1) - A212108 (n + 1))

end

end A211061.P12220549189033280238

/-! ## A211061.P11603788194603257035

`A212108(n+1)-A211070(n+1)`
-/

namespace A211061.P11603788194603257035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (n + 1) - A211070 (n + 1)

end

end A211061.P11603788194603257035

/-!
# A211062: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant >= 2n.

The programs for A211062, there is no canonical definition to state claims against.
-/

/-! ## A211062.P17898997240987704347

`A212106(n)-A001222(A303921(n))`
-/

namespace A211062.P17898997240987704347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212106 n - A001222 (A303921 n).toNat

end

end A211062.P17898997240987704347

/-!
# A211063: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant >=3n.

The programs for A211063, there is no canonical definition to state claims against.
-/

/-! ## A211063.P9696338149414555095

`A256592(A099131(n+1))`
-/

namespace A211063.P9696338149414555095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256592 (A099131 (n + 1)).toNat

end

end A211063.P9696338149414555095

/-! ## A211063.P10495295786294150404

`A348325(A395503(n+1))`
-/

namespace A211063.P10495295786294150404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348325 (A395503 (n + 1)).toNat

end

end A211063.P10495295786294150404

/-! ## A211063.P5159681626596938580

`A339171(A002981(n+2))`
-/

namespace A211063.P5159681626596938580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339171 (A002981 (n + 2)).toNat

end

end A211063.P5159681626596938580

/-!
# A211064: Number of 2 X 2 matrices having all terms in {1,...,n} and even determinant.

The programs for A211064, the canonical program `A211064.P16562971296070997972` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211064 has offset 1).

The definition of A211064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211064.P16562971296070997972

`ogf((1+9x+27x^2+83x^3+59x^4+51x^5+9x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211064

/-- `ogf((1+9x+27x^2+83x^3+59x^4+51x^5+9x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P16562971296070997972.Spec : Prop :=
  ∀ n, P16562971296070997972.a n = A211064 (n + 1)

theorem P16562971296070997972.correct : P16562971296070997972.Spec := by
  intro n
  simp only [A211064, Nat.add_sub_cancel]

end A211064

/-! ## A211064.P15653541888021010143

`(n+1)²²-A211065(n+1)`
-/

namespace A211064.P15653541888021010143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A211065 (n + 1)

end

end A211064.P15653541888021010143

namespace A211064

/-- `(n+1)²²-A211065(n+1)` -/
def P15653541888021010143.Spec : Prop :=
  ∀ n, P15653541888021010143.a n = A211064 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15653541888021010143.correct : P15653541888021010143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211064, Nat.add_sub_cancel, A211064.P15653541888021010143.a, A211064.P16562971296070997972.a, A211065, A211065.P14969319354602136171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 9, 27, 83, 59, 51, 9, 1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 6, 34, 32, 56, 10, 6] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211064

/-! ## A211064.P13014287104965376940

`A212893(n)+A210370(n)`
-/

namespace A211064.P13014287104965376940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212893 n + A210370 n

end

end A211064.P13014287104965376940

namespace A211064

/-- `A212893(n)+A210370(n)` -/
def P13014287104965376940.Spec : Prop :=
  ∀ n, P13014287104965376940.a n = A211064 (n + 1)

end A211064

/-! ## A211064.P4204837733215189279

`A211067(n+1)+A211066(n+1)`
-/

namespace A211064.P4204837733215189279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211067 (n + 1) + A211066 (n + 1)

end

end A211064.P4204837733215189279

namespace A211064

/-- `A211067(n+1)+A211066(n+1)` -/
def P4204837733215189279.Spec : Prop :=
  ∀ n, P4204837733215189279.a n = A211064 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4204837733215189279.correct : P4204837733215189279.Spec := by
  intro n
  simp only [A211064, Nat.add_sub_cancel, A211064.P4204837733215189279.a, A211064.P16562971296070997972.a, A211066, A211066.P8286299359558462828.a, A211067, A211067.P18215761913343296145.a, A018806, A018806.P11565272913801985938.f1, A018806.P11565272913801985938.a, A083374, A083374.P16457191761393268953.a, A211068, A211068.P14598889211462983504.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211064

/-! ## A211064.P7080943826478179610

`A134506(n+1)+2*A211067(n+1)`
-/

namespace A211064.P7080943826478179610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134506 (n + 1) + 2 * A211067 (n + 1)

end

end A211064.P7080943826478179610

namespace A211064

/-- `A134506(n+1)+2*A211067(n+1)` -/
def P7080943826478179610.Spec : Prop :=
  ∀ n, P7080943826478179610.a n = A211064 (n + 1)

end A211064

/-! ## A211064.P15935150638402182770

`A211066(n+1)+A211066(n+1)-A134506(n+1)`
-/

namespace A211064.P15935150638402182770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211066 (n + 1) + (A211066 (n + 1) - A134506 (n + 1))

end

end A211064.P15935150638402182770

namespace A211064

/-- `A211066(n+1)+A211066(n+1)-A134506(n+1)` -/
def P15935150638402182770.Spec : Prop :=
  ∀ n, P15935150638402182770.a n = A211064 (n + 1)

end A211064

/-!
# A211065: Number of 2 X 2 matrices having all terms in {1,...,n} and odd determinant.

The programs for A211065, the canonical program `A211065.P14969319354602136171` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211065 has offset 1).

The definition of A211065 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211065.P14969319354602136171

`ogf((6x+34x^2+32x^3+56x^4+10x^5+6x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211065

/-- `ogf((6x+34x^2+32x^3+56x^4+10x^5+6x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P14969319354602136171.Spec : Prop :=
  ∀ n, P14969319354602136171.a n = A211065 (n + 1)

theorem P14969319354602136171.correct : P14969319354602136171.Spec := by
  intro n
  simp only [A211065, Nat.add_sub_cancel]

end A211065

/-! ## A211065.P8194263181737807616

`2*(round((n-1)/2)+1)²*∑[3*n-lcm(2, n+1)+2]`
-/

namespace A211065.P8194263181737807616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - (Nat.lcm 2 (n + 1) : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2) + 1) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A211065.P8194263181737807616

namespace A211065

/-- `2*(round((n-1)/2)+1)²*∑[3*n-lcm(2, n+1)+2]` -/
def P8194263181737807616.Spec : Prop :=
  ∀ n, P8194263181737807616.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P9778907182699238141

`((n+1)²-ceil(n/2)²)²+ceil(n/2)^4-ceil((n+1)²/2)²`
-/

namespace A211065.P9778907182699238141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - ⌈(n : ℚ) / 2⌉ ^ 2) ^ 2 + ⌈(n : ℚ) / 2⌉ ^ 4 - ⌈((n + 1) ^ 2 : ℚ) / 2⌉ ^ 2

end

end A211065.P9778907182699238141

namespace A211065

/-- `((n+1)²-ceil(n/2)²)²+ceil(n/2)^4-ceil((n+1)²/2)²` -/
def P9778907182699238141.Spec : Prop :=
  ∀ n, P9778907182699238141.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P11803022705027293812

`2*A211068(1+n)`
-/

namespace A211065.P11803022705027293812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A211068 (1 + n)

end

end A211065.P11803022705027293812

namespace A211065

/-- `2*A211068(1+n)` -/
def P11803022705027293812.Spec : Prop :=
  ∀ n, P11803022705027293812.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P13688485920425581136

`2*(A212764(n)+A212761(n))`
-/

namespace A211065.P13688485920425581136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A212764 n + A212761 n)

end

end A211065.P13688485920425581136

namespace A211065

/-- `2*(A212764(n)+A212761(n))` -/
def P13688485920425581136.Spec : Prop :=
  ∀ n, P13688485920425581136.a n = A211065 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13688485920425581136.correct : P13688485920425581136.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211065, Nat.add_sub_cancel, A211065.P13688485920425581136.a, A211065.P14969319354602136171.a, A212761, A212761.P71477520557735767.a, A212764, A212764.P17268817941049726099.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 6, 34, 32, 56, 10, 6] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, 7, 4, 10, 1, 1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 2, 10, 12, 18, 4, 2] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211065

/-! ## A211065.P5053570409199947365

`2*A210433(n+1)*A114119(n)`
-/

namespace A211065.P5053570409199947365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210433 (n + 1) * A114119 n

end

end A211065.P5053570409199947365

namespace A211065

/-- `2*A210433(n+1)*A114119(n)` -/
def P5053570409199947365.Spec : Prop :=
  ∀ n, P5053570409199947365.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P14800647387374627943

`2*∑[A059029(n)]*A008794(n+2)`
-/

namespace A211065.P14800647387374627943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((∑ j ∈ Finset.range (n + 1), f1 j) * A008794 (n + 2))

end

end A211065.P14800647387374627943

namespace A211065

/-- `2*∑[A059029(n)]*A008794(n+2)` -/
def P14800647387374627943.Spec : Prop :=
  ∀ n, P14800647387374627943.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P10455697514367408069

`2*A008794(n+2)*A032438(n+1)`
-/

namespace A211065.P10455697514367408069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008794 (n + 2) * A032438 (n + 1))

end

end A211065.P10455697514367408069

namespace A211065

/-- `2*A008794(n+2)*A032438(n+1)` -/
def P10455697514367408069.Spec : Prop :=
  ∀ n, P10455697514367408069.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P6004314570846366966

`2*(A211058(n+1)-A211066(n+1))`
-/

namespace A211065.P6004314570846366966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A211058 (n + 1) - A211066 (n + 1))

end

end A211065.P6004314570846366966

namespace A211065

/-- `2*(A211058(n+1)-A211066(n+1))` -/
def P6004314570846366966.Spec : Prop :=
  ∀ n, P6004314570846366966.a n = A211065 (n + 1)

end A211065

/-! ## A211065.P12701855489404285094

`2*(A211059(n+1)-A211067(n+1))`
-/

namespace A211065.P12701855489404285094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A211059 (n + 1) - A211067 (n + 1))

end

end A211065.P12701855489404285094

namespace A211065

/-- `2*(A211059(n+1)-A211067(n+1))` -/
def P12701855489404285094.Spec : Prop :=
  ∀ n, P12701855489404285094.a n = A211065 (n + 1)

end A211065

/-!
# A211066: Number of 2 X 2 matrices having all terms in {1,...,n} and nonnegative even determinant.

The programs for A211066, the canonical program `A211066.P8286299359558462828` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211066 has offset 1).

The definition of A211066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211066.P11339963505763762539

`(A211064(n+1)+A134506(n+1))/2`
-/

namespace A211066.P11339963505763762539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211064 (n + 1) + A134506 (n + 1) : ℚ) / 2

end

end A211066.P11339963505763762539

namespace A211066

/-- `(A211064(n+1)+A134506(n+1))/2` -/
def P11339963505763762539.Spec : Prop :=
  ∀ n, P11339963505763762539.a n = (A211066 (n + 1) : ℚ)

end A211066

/-! ## A211066.P5650035409268273958

`A211067(1+n)+A134506(n+1)`
-/

namespace A211066.P5650035409268273958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211067 (1 + n) + A134506 (n + 1)

end

end A211066.P5650035409268273958

namespace A211066

/-- `A211067(1+n)+A134506(n+1)` -/
def P5650035409268273958.Spec : Prop :=
  ∀ n, P5650035409268273958.a n = A211066 (n + 1)

end A211066

/-! ## A211066.P18375229330475951874

`A211064(n+1)-A211067(n+1)`
-/

namespace A211066.P18375229330475951874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211064 (n + 1) - A211067 (n + 1)

end

end A211066.P18375229330475951874

namespace A211066

/-- `A211064(n+1)-A211067(n+1)` -/
def P18375229330475951874.Spec : Prop :=
  ∀ n, P18375229330475951874.a n = A211066 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18375229330475951874.correct : P18375229330475951874.Spec := by
  intro n
  simp only [A211066, Nat.add_sub_cancel, A211066.P18375229330475951874.a, A211066.P8286299359558462828.a, A018806, A018806.P11565272913801985938.f1, A018806.P11565272913801985938.a, A083374, A083374.P16457191761393268953.a, A211064, A211064.P16562971296070997972.a, A211067, A211067.P18215761913343296145.a, A211068, A211068.P14598889211462983504.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211066

/-! ## A211066.P3753932043719206156

`(n+1)²²-A211065(n+1)-A211067(n+1)`
-/

namespace A211066.P3753932043719206156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A211065 (n + 1) - A211067 (n + 1)

end

end A211066.P3753932043719206156

namespace A211066

/-- `(n+1)²²-A211065(n+1)-A211067(n+1)` -/
def P3753932043719206156.Spec : Prop :=
  ∀ n, P3753932043719206156.a n = A211066 (n + 1)

end A211066

/-! ## A211066.P8759220210486013202

`A210370(n)+A212893(n)-A211067(n+1)`
-/

namespace A211066.P8759220210486013202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210370 n + (A212893 n - A211067 (n + 1))

end

end A211066.P8759220210486013202

namespace A211066

/-- `A210370(n)+A212893(n)-A211067(n+1)` -/
def P8759220210486013202.Spec : Prop :=
  ∀ n, P8759220210486013202.a n = A211066 (n + 1)

end A211066

/-! ## A211066.P8286299359558462828

`A018806(n+1)+A083374(n+1)-A211068(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A211066

/-- `A018806(n+1)+A083374(n+1)-A211068(n+1)` -/
def P8286299359558462828.Spec : Prop :=
  ∀ n, P8286299359558462828.a n = A211066 (n + 1)

theorem P8286299359558462828.correct : P8286299359558462828.Spec := by
  intro n
  simp only [A211066, Nat.add_sub_cancel]

end A211066

/-! ## A211066.P8661337955145393185

`A211058(n+1)-A211068(n+1)`
-/

namespace A211066.P8661337955145393185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) - A211068 (n + 1)

end

end A211066.P8661337955145393185

namespace A211066

/-- `A211058(n+1)-A211068(n+1)` -/
def P8661337955145393185.Spec : Prop :=
  ∀ n, P8661337955145393185.a n = A211066 (n + 1)

end A211066

/-! ## A211066.P3589780913946696291

`A211057(n+1)+A211060(n+1)-A211068(n+1)`
-/

namespace A211066.P3589780913946696291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211057 (n + 1) + (A211060 (n + 1) - A211068 (n + 1))

end

end A211066.P3589780913946696291

namespace A211066

/-- `A211057(n+1)+A211060(n+1)-A211068(n+1)` -/
def P3589780913946696291.Spec : Prop :=
  ∀ n, P3589780913946696291.a n = A211066 (n + 1)

end A211066

/-!
# A211067: Number of 2 X 2 matrices having all terms in {1,...,n} and positive even determinant.

The programs for A211067, the canonical program `A211067.P18215761913343296145` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211067 has offset 1).

The definition of A211067 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211067.P17501911987298071407

`(A211064(n+1)-A134506(n+1))/2`
-/

namespace A211067.P17501911987298071407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211064 (n + 1) - A134506 (n + 1) : ℚ) / 2

end

end A211067.P17501911987298071407

namespace A211067

/-- `(A211064(n+1)-A134506(n+1))/2` -/
def P17501911987298071407.Spec : Prop :=
  ∀ n, P17501911987298071407.a n = (A211067 (n + 1) : ℚ)

end A211067

/-! ## A211067.P16135029244915567056

`A211066(n+1)-A134506(n+1)`
-/

namespace A211067.P16135029244915567056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211066 (n + 1) - A134506 (n + 1)

end

end A211067.P16135029244915567056

namespace A211067

/-- `A211066(n+1)-A134506(n+1)` -/
def P16135029244915567056.Spec : Prop :=
  ∀ n, P16135029244915567056.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P18215761913343296145

`A211064(n+1)-A211066(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A211067

/-- `A211064(n+1)-A211066(n+1)` -/
def P18215761913343296145.Spec : Prop :=
  ∀ n, P18215761913343296145.a n = A211067 (n + 1)

theorem P18215761913343296145.correct : P18215761913343296145.Spec := by
  intro n
  simp only [A211067, Nat.add_sub_cancel]

end A211067

/-! ## A211067.P1358543216036321513

`A211064(C(n+1, n))%A211066(n+1)`
-/

namespace A211067.P1358543216036321513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211064 (Nat.choose (n + 1) n)) (A211066 (n + 1))

end

end A211067.P1358543216036321513

namespace A211067

/-- `A211064(C(n+1, n))%A211066(n+1)` -/
def P1358543216036321513.Spec : Prop :=
  ∀ n, P1358543216036321513.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P11809063674747448511

`((n+1)^4-A134506(n+1))/2-A211068(n+1)`
-/

namespace A211067.P11809063674747448511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 4 : ℤ) - A134506 (n + 1) : ℚ) / 2 - (A211068 (n + 1) : ℚ)

end

end A211067.P11809063674747448511

namespace A211067

/-- `((n+1)^4-A134506(n+1))/2-A211068(n+1)` -/
def P11809063674747448511.Spec : Prop :=
  ∀ n, P11809063674747448511.a n = (A211067 (n + 1) : ℚ)

end A211067

/-! ## A211067.P13223228597199878353

`C((n+1)²+1, 2)-A018806(n+1)-A211068(n+1)`
-/

namespace A211067.P13223228597199878353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((n + 1) ^ 2 + 1) 2 : ℤ) - A018806 (n + 1) - A211068 (n + 1)

end

end A211067.P13223228597199878353

namespace A211067

/-- `C((n+1)²+1, 2)-A018806(n+1)-A211068(n+1)` -/
def P13223228597199878353.Spec : Prop :=
  ∀ n, P13223228597199878353.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P233920257739212528

`A211064(A000027(n+1))%A211066(n+1)`
-/

namespace A211067.P233920257739212528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211064 (A000027 (n + 1)).toNat) (A211066 (n + 1))

end

end A211067.P233920257739212528

namespace A211067

/-- `A211064(A000027(n+1))%A211066(n+1)` -/
def P233920257739212528.Spec : Prop :=
  ∀ n, P233920257739212528.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P625102389376553132

`A210370(n)+A212893(n)-A211066(n+1)`
-/

namespace A211067.P625102389376553132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210370 n + (A212893 n - A211066 (n + 1))

end

end A211067.P625102389376553132

namespace A211067

/-- `A210370(n)+A212893(n)-A211066(n+1)` -/
def P625102389376553132.Spec : Prop :=
  ∀ n, P625102389376553132.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P2043910737705110260

`(n+1)^4-A211058(n+1)-A211068(n+1)`
-/

namespace A211067.P2043910737705110260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - A211058 (n + 1) - A211068 (n + 1)

end

end A211067.P2043910737705110260

namespace A211067

/-- `(n+1)^4-A211058(n+1)-A211068(n+1)` -/
def P2043910737705110260.Spec : Prop :=
  ∀ n, P2043910737705110260.a n = A211067 (n + 1)

end A211067

/-! ## A211067.P17827438975249209973

`A211059(n+1)-A211068(n+1)`
-/

namespace A211067.P17827438975249209973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (n + 1) - A211068 (n + 1)

end

end A211067.P17827438975249209973

namespace A211067

/-- `A211059(n+1)-A211068(n+1)` -/
def P17827438975249209973.Spec : Prop :=
  ∀ n, P17827438975249209973.a n = A211067 (n + 1)

end A211067

/-!
# A211068: Number of 2 X 2 matrices having all terms in {1,...,n} and positive odd determinant.

The programs for A211068, the canonical program `A211068.P14598889211462983504` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211068 has offset 1).

The definition of A211068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211068.P14598889211462983504

`ogf((3x+17x^2+16x^3+28x^4+5x^5+3x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211068

/-- `ogf((3x+17x^2+16x^3+28x^4+5x^5+3x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P14598889211462983504.Spec : Prop :=
  ∀ n, P14598889211462983504.a n = A211068 (n + 1)

theorem P14598889211462983504.correct : P14598889211462983504.Spec := by
  intro n
  simp only [A211068, Nat.add_sub_cancel]

end A211068

/-! ## A211068.P13370372967634378253

`(n+1+(n+1)%2)²*(3*(n+1)+(n+1)%2)*(n+1-(n+1)%2)/16`
-/

namespace A211068.P13370372967634378253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((n + 1 + (n + 1) % 2) ^ 2 * (3 * (n + 1) + (n + 1) % 2) : ℕ) : ℤ) * ((n + 1 : ℤ) - (((n + 1) % 2 : ℕ) : ℤ)) : ℚ) / 16

end

end A211068.P13370372967634378253

namespace A211068

/-- `(n+1+(n+1)%2)²*(3*(n+1)+(n+1)%2)*(n+1-(n+1)%2)/16` -/
def P13370372967634378253.Spec : Prop :=
  ∀ n, P13370372967634378253.a n = (A211068 (n + 1) : ℚ)

end A211068

/-! ## A211068.P11930798809199669660

`A211065(n+1)/2`
-/

namespace A211068.P11930798809199669660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211065 (n + 1) : ℚ) / 2

end

end A211068.P11930798809199669660

namespace A211068

/-- `A211065(n+1)/2` -/
def P11930798809199669660.Spec : Prop :=
  ∀ n, P11930798809199669660.a n = (A211068 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11930798809199669660.correct : P11930798809199669660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211068, Nat.add_sub_cancel, A211068.P11930798809199669660.a, A211068.P14598889211462983504.a, A211065, A211065.P14969319354602136171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 3, 17, 16, 28, 5, 3] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 6, 34, 32, 56, 10, 6] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211068

/-! ## A211068.P16945078141416493464

`abs(2*(round((n-1)/2)+1)²*∑[3*n-lcm(2, n+1)+2])/2`
-/

namespace A211068.P16945078141416493464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - (Nat.lcm 2 (n + 1) : ℤ) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((|2 * (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2) + 1) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)| : ℤ) : ℚ) / 2

end

end A211068.P16945078141416493464

namespace A211068

/-- `abs(2*(round((n-1)/2)+1)²*∑[3*n-lcm(2, n+1)+2])/2` -/
def P16945078141416493464.Spec : Prop :=
  ∀ n, P16945078141416493464.a n = (A211068 (n + 1) : ℚ)

end A211068

/-! ## A211068.P10535657636693918055

`A210433(n+1)*∑[gcd(2, n)]`
-/

namespace A211068.P10535657636693918055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210433 (n + 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A211068.P10535657636693918055

namespace A211068

/-- `A210433(n+1)*∑[gcd(2, n)]` -/
def P10535657636693918055.Spec : Prop :=
  ∀ n, P10535657636693918055.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P11266755024655120445

`A212764(n)+A212761(n)`
-/

namespace A211068.P11266755024655120445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212764 n + A212761 n

end

end A211068.P11266755024655120445

namespace A211068

/-- `A212764(n)+A212761(n)` -/
def P11266755024655120445.Spec : Prop :=
  ∀ n, P11266755024655120445.a n = A211068 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11266755024655120445.correct : P11266755024655120445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211068, Nat.add_sub_cancel, A211068.P11266755024655120445.a, A211068.P14598889211462983504.a, A212761, A212761.P71477520557735767.a, A212764, A212764.P17268817941049726099.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 3, 17, 16, 28, 5, 3] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, 7, 4, 10, 1, 1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 2, 10, 12, 18, 4, 2] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] [1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211068

/-! ## A211068.P3462830348182629937

`A114119(n)*A210433(n+1)`
-/

namespace A211068.P3462830348182629937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114119 n * A210433 (n + 1)

end

end A211068.P3462830348182629937

namespace A211068

/-- `A114119(n)*A210433(n+1)` -/
def P3462830348182629937.Spec : Prop :=
  ∀ n, P3462830348182629937.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P12730251307951329049

`(A210369(n)-A212893(n))/2`
-/

namespace A211068.P12730251307951329049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210369 n - A212893 n : ℚ) / 2

end

end A211068.P12730251307951329049

namespace A211068

/-- `(A210369(n)-A212893(n))/2` -/
def P12730251307951329049.Spec : Prop :=
  ∀ n, P12730251307951329049.a n = (A211068 (n + 1) : ℚ)

end A211068

/-! ## A211068.P15657182450725326703

`A110654(n+1)²*A032438(n+1)`
-/

namespace A211068.P15657182450725326703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (n + 1) ^ 2 * A032438 (n + 1)

end

end A211068.P15657182450725326703

namespace A211068

/-- `A110654(n+1)²*A032438(n+1)` -/
def P15657182450725326703.Spec : Prop :=
  ∀ n, P15657182450725326703.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P17764073968220362141

`((n+1)²-A367965(n))*A367965(n)`
-/

namespace A211068.P17764073968220362141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - A367965 n) * A367965 n

end

end A211068.P17764073968220362141

namespace A211068

/-- `((n+1)²-A367965(n))*A367965(n)` -/
def P17764073968220362141.Spec : Prop :=
  ∀ n, P17764073968220362141.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P10133281390498221448

`A093005(n+1)²-A008619(n)²²`
-/

namespace A211068.P10133281390498221448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1) ^ 2 - (A008619 n ^ 2) ^ 2

end

end A211068.P10133281390498221448

namespace A211068

/-- `A093005(n+1)²-A008619(n)²²` -/
def P10133281390498221448.Spec : Prop :=
  ∀ n, P10133281390498221448.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P3327797411425420559

`A212764(n)+sqrt(A212764(n)*A212766(n))`
-/

namespace A211068.P3327797411425420559
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A212764 n : ℝ) + Real.sqrt (A212764 n * A212766 n : ℝ)

end

end A211068.P3327797411425420559

namespace A211068

/-- `A212764(n)+sqrt(A212764(n)*A212766(n))` -/
def P3327797411425420559.Spec : Prop :=
  ∀ n, P3327797411425420559.a n = (A211068 (n + 1) : ℝ)

end A211068

/-! ## A211068.P17624574138119026519

`A008794(A109613(n)+1)*A032438(n+1)`
-/

namespace A211068.P17624574138119026519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (A109613 n + 1).toNat * A032438 (n + 1)

end

end A211068.P17624574138119026519

namespace A211068

/-- `A008794(A109613(n)+1)*A032438(n+1)` -/
def P17624574138119026519.Spec : Prop :=
  ∀ n, P17624574138119026519.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P970468252826190861

`(A213037(n+1)+A004652(n+1))*A002620(n+1)`
-/

namespace A211068.P970468252826190861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A213037 (n + 1) + A004652 (n + 1)) * A002620 (n + 1)

end

end A211068.P970468252826190861

namespace A211068

/-- `(A213037(n+1)+A004652(n+1))*A002620(n+1)` -/
def P970468252826190861.Spec : Prop :=
  ∀ n, P970468252826190861.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P5115371125979603463

`∑[A059029(n)]*A008794(n+2)`
-/

namespace A211068.P5115371125979603463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059029 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A008794 (n + 2)

end

end A211068.P5115371125979603463

namespace A211068

/-- `∑[A059029(n)]*A008794(n+2)` -/
def P5115371125979603463.Spec : Prop :=
  ∀ n, P5115371125979603463.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P11990365735468956977

`A008794(n+2)*A032438(n+1)`
-/

namespace A211068.P11990365735468956977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (n + 2) * A032438 (n + 1)

end

end A211068.P11990365735468956977

namespace A211068

/-- `A008794(n+2)*A032438(n+1)` -/
def P11990365735468956977.Spec : Prop :=
  ∀ n, P11990365735468956977.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P7630764710637515638

`A296159(2*(n+2))*A296160(2*n+3)`
-/

namespace A211068.P7630764710637515638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296159 (2 * (n + 2)) * A296160 (2 * n + 3)

end

end A211068.P7630764710637515638

namespace A211068

/-- `A296159(2*(n+2))*A296160(2*n+3)` -/
def P7630764710637515638.Spec : Prop :=
  ∀ n, P7630764710637515638.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P1241775382146677551

`A296141(2*n+3)*A296160(2*n+3)`
-/

namespace A211068.P1241775382146677551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296141 (2 * n + 3) * A296160 (2 * n + 3)

end

end A211068.P1241775382146677551

namespace A211068

/-- `A296141(2*n+3)*A296160(2*n+3)` -/
def P1241775382146677551.Spec : Prop :=
  ∀ n, P1241775382146677551.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P17176278419251568676

`A211058(n+1)-A211066(n+1)`
-/

namespace A211068.P17176278419251568676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211058 (n + 1) - A211066 (n + 1)

end

end A211068.P17176278419251568676

namespace A211068

/-- `A211058(n+1)-A211066(n+1)` -/
def P17176278419251568676.Spec : Prop :=
  ∀ n, P17176278419251568676.a n = A211068 (n + 1)

end A211068

/-! ## A211068.P15028615190153155458

`A211059(n+1)-A211067(n+1)`
-/

namespace A211068.P15028615190153155458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (n + 1) - A211067 (n + 1)

end

end A211068.P15028615190153155458

namespace A211068

/-- `A211059(n+1)-A211067(n+1)` -/
def P15028615190153155458.Spec : Prop :=
  ∀ n, P15028615190153155458.a n = A211068 (n + 1)

end A211068

/-!
# A211069: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant in [-n,n].

The programs for A211069, there is no canonical definition to state claims against.
-/

/-! ## A211069.P12033272704395634030

`(n+1)^4-2*A211060(n+1)`
-/

namespace A211069.P12033272704395634030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℤ) - 2 * A211060 (n + 1)

end

end A211069.P12033272704395634030

/-! ## A211069.P9488946242593432828

`A212109(n+1)-A211060(n+1)`
-/

namespace A211069.P9488946242593432828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212109 (n + 1) - A211060 (n + 1)

end

end A211069.P9488946242593432828

/-! ## A211069.P11794316935909535439

`A211070(n+1)+2*A211053(n+1)`
-/

namespace A211069.P11794316935909535439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211070 (n + 1) + 2 * A211053 (n + 1)

end

end A211069.P11794316935909535439

/-! ## A211069.P17276367870052840846

`A211057(n+1)+A211057(n+1)-A134506(n+1)`
-/

namespace A211069.P17276367870052840846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211057 (n + 1) + (A211057 (n + 1) - A134506 (n + 1))

end

end A211069.P17276367870052840846

/-! ## A211069.P5273945430430263652

`A211057(n+1)+A211059(n+1)-A211060(n+1)`
-/

namespace A211069.P5273945430430263652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211057 (n + 1) + (A211059 (n + 1) - A211060 (n + 1))

end

end A211069.P5273945430430263652

/-! ## A211069.P6800664323171214727

`A211070(n+1)+A005843(A211053(n+1))`
-/

namespace A211069.P6800664323171214727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211070 (n + 1) + A005843 (A211053 (n + 1)).toNat

end

end A211069.P6800664323171214727

/-!
# A211070: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant d satisfying -n < d < n.

The programs for A211070, there is no canonical definition to state claims against.
-/

/-! ## A211070.P1940131342444386051

`(n+1)²²-2*A211061(n+1)`
-/

namespace A211070.P1940131342444386051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - 2 * A211061 (n + 1)

end

end A211070.P1940131342444386051

/-! ## A211070.P4073211173405347039

`A212108(1+n)-A211061(n+1)`
-/

namespace A211070.P4073211173405347039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (1 + n) - A211061 (n + 1)

end

end A211070.P4073211173405347039

/-! ## A211070.P13855355938642468436

`A212108(n+1)-(A211060(n+1)+A211053(n+1))`
-/

namespace A211070.P13855355938642468436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (n + 1) - (A211060 (n + 1) + A211053 (n + 1))

end

end A211070.P13855355938642468436

/-! ## A211070.P17432353582466506724

`A212108(A123108(2*(n+1)))-((n+1)^4-A212108(n+1))`
-/

namespace A211070.P17432353582466506724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (A123108 (2 * (n + 1))).toNat - (((n + 1) ^ 4 : ℤ) - A212108 (n + 1))

end

end A211070.P17432353582466506724

/-! ## A211070.P6526627522221153193

`A212108(n+1)-(A212742(n)+A212743(n)-A212108(n+1))`
-/

namespace A211070.P6526627522221153193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (n + 1) - (A212742 n + (A212743 n - A212108 (n + 1)))

end

end A211070.P6526627522221153193

/-! ## A211070.P1644378422953991252

`A212108(A123108(2*n+2))-A000290(n+1)²%A212108(n+1)`
-/

namespace A211070.P1644378422953991252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (A123108 (2 * n + 2)).toNat - Int.tmod (A000290 (n + 1) ^ 2) (A212108 (n + 1))

end

end A211070.P1644378422953991252

/-! ## A211070.P17097343437266895932

`A212108(A123108(2*n+2))-A241496(2*n)²%A212108(n+1)`
-/

namespace A211070.P17097343437266895932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (A123108 (2 * n + 2)).toNat - Int.tmod (A241496 (2 * n) ^ 2) (A212108 (n + 1))

end

end A211070.P17097343437266895932

/-! ## A211070.P14457303369260008110

`A212108(n+1)-(A211053(n+1)+A211058(n+1)-A211057(n+1))`
-/

namespace A211070.P14457303369260008110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212108 (n + 1) - (A211053 (n + 1) + (A211058 (n + 1) - A211057 (n + 1)))

end

end A211070.P14457303369260008110

/-! ## A211070.P1588515754745024689

`A211069(n+1)-2*A211053(n+1)`
-/

namespace A211070.P1588515754745024689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211069 (n + 1) - 2 * A211053 (n + 1)

end

end A211070.P1588515754745024689

/-! ## A211070.P238695603271676300

`A211069(n+1)-A005843(A211053(n+1))`
-/

namespace A211070.P238695603271676300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211069 (n + 1) - A005843 (A211053 (n + 1)).toNat

end

end A211070.P238695603271676300

/-!
# A211071: Number of 2 X 2 matrices having all terms in {1,...,n} and determinant = 1 (mod 3).

The programs for A211071, the canonical program `A211071.P17301420649620377743` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211071 has offset 1).

The definition of A211071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211071.P17301420649620377743

`ogf((4x+20x^2+59x^3+109x^4+96x^5+136x^6+100x^7+28x^8+21x^9+3x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211071

/-- `ogf((4x+20x^2+59x^3+109x^4+96x^5+136x^6+100x^7+28x^8+21x^9+3x^10)/(1-x-4x^3+4x^4+6x^6-6x^7-4x^9+4x^10+x^12-x^13))` -/
def P17301420649620377743.Spec : Prop :=
  ∀ n, P17301420649620377743.a n = A211071 (n + 1)

theorem P17301420649620377743.correct : P17301420649620377743.Spec := by
  intro n
  simp only [A211071, Nat.add_sub_cancel]

end A211071

/-!
# A211072: Sum of numbers with no '0' decimal digits whose sum of digits equals n.

The programs for A211072, the canonical program `A211072.P7458119657873131252` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211072 has offset 0).

The definition of A211072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211072.P7458119657873131252

`ogf((x+2x^2+3x^3+4x^4+5x^5+6x^6+7x^7+8x^8+9x^9)/(1-11x-x^2+9x^3+19x^4+29x^5+39x^6+49x^7+59x^8+69x^9+90x^10+80x^11+70x^12+60x^13+50x^14+40x^15+30x^16+20x^17+10x^18))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211072

/-- `ogf((x+2x^2+3x^3+4x^4+5x^5+6x^6+7x^7+8x^8+9x^9)/(1-11x-x^2+9x^3+19x^4+29x^5+39x^6+49x^7+59x^8+69x^9+90x^10+80x^11+70x^12+60x^13+50x^14+40x^15+30x^16+20x^17+10x^18))` -/
def P7458119657873131252.Spec : Prop :=
  ∀ n, P7458119657873131252.a n = A211072 n

theorem P7458119657873131252.correct : P7458119657873131252.Spec := by
  intro n
  simp only [A211072]

end A211072

/-! ## A211072.P18184609248980996892

`A139740(A051022(n))/9`
-/

namespace A211072.P18184609248980996892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139740 (A051022 n).toNat : ℚ) / 9

end

end A211072.P18184609248980996892

namespace A211072

/-- `A139740(A051022(n))/9` -/
def P18184609248980996892.Spec : Prop :=
  ∀ n, P18184609248980996892.a n = (A211072 n : ℚ)

end A211072

/-! ## A211072.P9663454251122682525

`A139740(A056142(n))/9`
-/

namespace A211072.P9663454251122682525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139740 (A056142 n).toNat : ℚ) / 9

end

end A211072.P9663454251122682525

namespace A211072

/-- `A139740(A056142(n))/9` -/
def P9663454251122682525.Spec : Prop :=
  ∀ n, P9663454251122682525.a n = (A211072 n : ℚ)

end A211072

/-! ## A211072.P15019048859405941594

`A139740(A082216(n))/9`
-/

namespace A211072.P15019048859405941594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139740 (A082216 n).toNat : ℚ) / 9

end

end A211072.P15019048859405941594

namespace A211072

/-- `A139740(A082216(n))/9` -/
def P15019048859405941594.Spec : Prop :=
  ∀ n, P15019048859405941594.a n = (A211072 n : ℚ)

end A211072

/-! ## A211072.P10143552113996219810

`A139740(A004904(n+1))/9`
-/

namespace A211072.P10143552113996219810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139740 (A004904 (n + 1)).toNat : ℚ) / 9

end

end A211072.P10143552113996219810

namespace A211072

/-- `A139740(A004904(n+1))/9` -/
def P10143552113996219810.Spec : Prop :=
  ∀ n, P10143552113996219810.a n = (A211072 n : ℚ)

end A211072

/-!
# A211074: Decimal expansion of 4/Pi - 1/2.

The programs for A211074, there is no canonical definition to state claims against.
-/

/-! ## A211074.P655375082822940782

`A088538(floor(2/acot(n))+1-n)`
-/

namespace A211074.P655375082822940782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088538 ((⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ + (1 - (n : ℤ))).toNat + 1)

end

end A211074.P655375082822940782

/-!
# A211075: Primes p followed by prime gap of length log(p/log(p)^2)^2.

The programs for A211075, there is no canonical definition to state claims against.
-/

/-! ## A211075.P4924636492593842862

`A065091(lt[A308326(n), A000578(3*n)])`
-/

namespace A211075.P4924636492593842862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308326 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A211075.P4924636492593842862

/-! ## A211075.P16262503765469698329

`record[A060265(n+2)/A346182(n+1)]`
-/

namespace A211075.P16262503765469698329
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060265 (n + 2) : ℚ) / (A346182 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211075.P16262503765469698329

/-! ## A211075.P9243530781030926395

`record[A151799(2*(n+2))/A346182(n+1)]`
-/

namespace A211075.P9243530781030926395
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151799 (2 * (n + 2)) : ℚ) / (A346182 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A211075.P9243530781030926395

/-! ## A211075.P4929494561684982185

`A000040(lt[A002380(n), A202654(n+1)])`
-/

namespace A211075.P4929494561684982185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202654 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A211075.P4929494561684982185

/-!
# A211076: Least prime q such that k^p - p is not divisible by q for any positive integer k, where p is the n-th prime.

The programs for A211076, there is no canonical definition to state claims against.
-/

/-! ## A211076.P262286194245357645

`p?[A329978(A185974(n))-A107286(n)]`
-/

namespace A211076.P262286194245357645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329978 (A185974 n).toNat - A107286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A211076.P262286194245357645

/-!
# A211080: 1/4 the number of n X n 0..3 symmetric matrices with every element equal to one or two horizontal and vertical neighbors.

The programs for A211080, there is no canonical definition to state claims against.
-/

/-! ## A211080.P4379005456263015408

`A267124(3*a(n-1)+1)` with `a(0)=0, a(1)=1, a(2)=6`
-/

namespace A211080.P4379005456263015408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6] fun n a =>
  A267124 (3 * a (n - 1) + 1).toNat

end

end A211080.P4379005456263015408

/-!
# A211083: 1/4 the number of n X n 0..3 symmetric matrices with every element equal to two or three horizontal and vertical neighbors.

The programs for A211083, there is no canonical definition to state claims against.
-/

/-! ## A211083.P10919608763662190686

`A048720(∑[∑[A275549(n)]]+1)`
-/

namespace A211083.P10919608763662190686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275549 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048720 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A211083.P10919608763662190686

/-! ## A211083.P3787441326477798879

`A165033(∑[A242954(3*n+2)+1])`
-/

namespace A211083.P3787441326477798879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242954 (3 * n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165033 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A211083.P3787441326477798879

/-!
# A211085: 1/4 the number of n X n 0..3 symmetric matrices with every element equal to one, two or three horizontal and vertical neighbors.

The programs for A211085, there is no canonical definition to state claims against.
-/

/-! ## A211085.P7041770207483296431

`A000720(n+1)*A331075(A052714(n))`
-/

namespace A211085.P7041770207483296431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) * A331075 (A052714 n).toNat

end

end A211085.P7041770207483296431

/-!
# A211092: 1/4 the number of n X n 0..3 symmetric matrices with every element equal to two, three or four horizontal and vertical neighbors.

The programs for A211092, there is no canonical definition to state claims against.
-/

/-! ## A211092.P15124033614590761312

`A007788(n*a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A211092.P15124033614590761312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A007788 ((n : ℤ) * a (n - 2)).toNat

end

end A211092.P15124033614590761312

/-!
# A211095: Length of the smallest (i.e., rightmost) Lyndon word in the Lyndon factorization of the binary representation of n.

The programs for A211095, there is no canonical definition to state claims against.
-/

/-! ## A211095.P11346229780062165909

`∑{digits}[A211096(n), gcd(5, #)]`
-/

namespace A211095.P11346229780062165909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.gcd 5 x).sum

end

end A211095.P11346229780062165909

/-! ## A211095.P4815256318824105218

`A077430(floor(sqrt(A211096(n))))`
-/

namespace A211095.P4815256318824105218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077430 (Int.sqrt (A211096 n)).toNat

end

end A211095.P4815256318824105218

/-! ## A211095.P15146101905489844744

`A185679(ceil(sqrt(A211096(n))))`
-/

namespace A211095.P15146101905489844744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185679 ⌈Real.sqrt (A211096 n : ℝ)⌉.toNat

end

end A211095.P15146101905489844744

/-! ## A211095.P6082615199324158973

`A008619(floor(log(A211096(n))))`
-/

namespace A211095.P6082615199324158973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ⌊Real.log (A211096 n : ℝ)⌋.toNat

end

end A211095.P6082615199324158973

/-! ## A211095.P13025764326363549816

`∑{digits}[A211096(n), A000006(#)]`
-/

namespace A211095.P13025764326363549816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000006 x).sum

end

end A211095.P13025764326363549816

/-! ## A211095.P5126826877539020561

`∑{digits}[A211096(n), A000009(#)]`
-/

namespace A211095.P5126826877539020561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000009 x).sum

end

end A211095.P5126826877539020561

/-! ## A211095.P2450840730542856166

`∑{digits}[A211096(n), A000010(#)]`
-/

namespace A211095.P2450840730542856166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000010 x).sum

end

end A211095.P2450840730542856166

/-! ## A211095.P12470882290576507851

`∑{digits}[A211096(n), A000045(#)]`
-/

namespace A211095.P12470882290576507851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A211095.P12470882290576507851

/-!
# A211096: Smallest (i.e., rightmost) Lyndon word in the Lyndon factorization of the binary representation of n (written using 1's and 2's rather than 0's and 1's, since numbers > 0 in the OEIS cannot begin with 0).

The programs for A211096, there is no canonical definition to state claims against.
-/

/-! ## A211096.P17720633921771119672

`A065031(((n-1)^(n%2))^A336159(n+1))`
-/

namespace A211096.P17720633921771119672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065031 (SequenceMachineLib.roundAway ((((n : ℤ) - 1) ^ (n % 2) : ℚ) ^ (A336159 (n + 1) : ℤ))).toNat

end

end A211096.P17720633921771119672

/-! ## A211096.P18056906686165236739

`A176088(A113178(n+1))`
-/

namespace A211096.P18056906686165236739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176088 (A113178 (n + 1)).toNat

end

end A211096.P18056906686165236739

/-! ## A211096.P3427693191548309284

`A065031(A053646(n+1)^n)`
-/

namespace A211096.P3427693191548309284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065031 (A053646 (n + 1) ^ n).toNat

end

end A211096.P3427693191548309284

/-! ## A211096.P17588042180478824745

`A209344(A000032(∏{p}[n+1, #]))`
-/

namespace A211096.P17588042180478824745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209344 (A000032 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat

end

end A211096.P17588042180478824745

/-!
# A211097: Number of factors in Lyndon factorization of binary vectors of lengths 1, 2, 3, ...

The programs for A211097, there is no canonical definition to state claims against.
-/

/-! ## A211097.P11879485117056602119

`A211100(2+n)-1`
-/

namespace A211097.P11879485117056602119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (2 + n) - 1

end

end A211097.P11879485117056602119

/-! ## A211097.P12381364571036415940

`row(C(A211100(n+2), 2))`
-/

namespace A211097.P12381364571036415940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A211100 (n + 2)).toNat 2)

end

end A211097.P12381364571036415940

/-! ## A211097.P706201935811074024

`∑[Δ[A211100(1+n)]%31]`
-/

namespace A211097.P706201935811074024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 31

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211097.P706201935811074024

/-! ## A211097.P7512724778148245194

`A002837(A211100(n+2))`
-/

namespace A211097.P7512724778148245194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A211100 (n + 2)).toNat

end

end A211097.P7512724778148245194

/-! ## A211097.P2760608237932547157

`A002024(C(A211100(n+2), 2))`
-/

namespace A211097.P2760608237932547157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (Nat.choose (A211100 (n + 2)).toNat 2)

end

end A211097.P2760608237932547157

/-! ## A211097.P14835182165949529414

`A217029(C(A211100(n+2), 2))`
-/

namespace A211097.P14835182165949529414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217029 (Nat.choose (A211100 (n + 2)).toNat 2)

end

end A211097.P14835182165949529414

/-! ## A211097.P1314843377641271674

`A023782(A211100(1-xor(n, -1)))`
-/

namespace A211097.P1314843377641271674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023782 (A211100 (1 - Int.xor (n : ℤ) (-1)).toNat).toNat

end

end A211097.P1314843377641271674

/-! ## A211097.P9990719241539289924

`A023443(A211100(n+1)+Δ[A211100(n+1)])`
-/

namespace A211097.P9990719241539289924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A211100 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A211097.P9990719241539289924

/-! ## A211097.P2671780488264888835

`A329326(A090108(n+1)+1)-1`
-/

namespace A211097.P2671780488264888835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329326 (A090108 (n + 1) + 1).toNat - 1

end

end A211097.P2671780488264888835

/-!
# A211098: Length of largest (i.e., leftmost) Lyndon word in Lyndon factorization of binary vectors of lengths 1, 2, 3, ...

The programs for A211098, there is no canonical definition to state claims against.
-/

/-! ## A211098.P9646439645625204734

`A077430(floor(sqrt(A211099(n+1))))`
-/

namespace A211098.P9646439645625204734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077430 (Int.sqrt (A211099 (n + 1))).toNat

end

end A211098.P9646439645625204734

/-! ## A211098.P12153540524098623597

`A134021(floor(sqrt(A211099(1+n))))`
-/

namespace A211098.P12153540524098623597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (Int.sqrt (A211099 (1 + n))).toNat

end

end A211098.P12153540524098623597

/-! ## A211098.P648801016547890107

`A008619(floor(log(A211099(n+1))))`
-/

namespace A211098.P648801016547890107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ⌊Real.log (A211099 (n + 1) : ℝ)⌋.toNat

end

end A211098.P648801016547890107

/-! ## A211098.P17044065063330378484

`A065033(ceil(log(A211099(n+1))))`
-/

namespace A211098.P17044065063330378484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 ⌈Real.log (A211099 (n + 1) : ℝ)⌉.toNat

end

end A211098.P17044065063330378484

/-! ## A211098.P15277698107233871534

`∑{digits}[A211099(n+1), A000006(#)]`
-/

namespace A211098.P15277698107233871534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000006 x).sum

end

end A211098.P15277698107233871534

/-! ## A211098.P16818353215201586511

`∑{digits}[A211099(n+1), A000010(#)]`
-/

namespace A211098.P16818353215201586511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000010 x).sum

end

end A211098.P16818353215201586511

/-! ## A211098.P3081419928674632440

`∑{digits}[A211099(n+1), A000045(#)]`
-/

namespace A211098.P3081419928674632440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A211098.P3081419928674632440

/-! ## A211098.P18174574452506396614

`∑{digits}[A211099(n+1), A001222(#)!]`
-/

namespace A211098.P18174574452506396614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211099 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.factorial (A001222 x).toNat).sum

end

end A211098.P18174574452506396614

/-! ## A211098.P15059072738726686680

`∑{digits}[A211099(n+1), A001222(#+1)]`
-/

namespace A211098.P15059072738726686680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A001222 (x + 1)).sum

end

end A211098.P15059072738726686680

/-! ## A211098.P10150190914020819535

`A211095(A059894(n+2))`
-/

namespace A211098.P10150190914020819535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211095 (A059894 (n + 2)).toNat

end

end A211098.P10150190914020819535

/-!
# A211099: Largest (i.e., leftmost) Lyndon word in Lyndon factorization of binary vectors of lengths 1, 2, 3, ... (written using 1's and 2's rather than 0's and 1's, since numbers > 0 in the OEIS cannot begin with 0).

The programs for A211099, there is no canonical definition to state claims against.
-/

/-! ## A211099.P8743251054413480177

`A211096(C(n+2, A211110(n)))`
-/

namespace A211099.P8743251054413480177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211096 (Nat.choose (n + 2) (A211110 n).toNat)

end

end A211099.P8743251054413480177

/-! ## A211099.P14221754259769175635

`gcd(A132223(n+1)!, A352325(3*n+4))`
-/

namespace A211099.P14221754259769175635
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A132223 (n + 1)).toNat : ℤ) (A352325 (3 * n + 4))

end

end A211099.P14221754259769175635

/-! ## A211099.P7625716766621481104

`and(A089919(A007918(n)), A288762(n))`
-/

namespace A211099.P7625716766621481104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A089919 (A007918 n).toNat) (A288762 n)

end

end A211099.P7625716766621481104

