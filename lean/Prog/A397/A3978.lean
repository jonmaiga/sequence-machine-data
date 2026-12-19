import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C029
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C001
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
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A397801: 3-adic valuation of the quadruple factorial of n.

The programs for A397801, the canonical program `A397801.P10674669512506407556` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397801 has offset 0).

The definition of A397801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397801.P10674669512506407556

`a(n-4)+A007949(n)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397801

/-- `a(n-4)+A007949(n)` -/
def P10674669512506407556.Spec : Prop :=
  ∀ n, P10674669512506407556.a n = A397801 n

theorem P10674669512506407556.correct : P10674669512506407556.Spec := by
  intro n
  simp only [A397801]

end A397801

/-! ## A397801.P137674400376254089

`A007949(A007662(n))`
-/

namespace A397801.P137674400376254089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A007662 n).toNat

end

end A397801.P137674400376254089

namespace A397801

/-- `A007949(A007662(n))` -/
def P137674400376254089.Spec : Prop :=
  ∀ n, P137674400376254089.a n = A397801 n

end A397801

/-! ## A397801.P1625750942587812976

`val(n, 3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A397801.P1625750942587812976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n a =>
  SequenceMachineLib.valuation n 3 + a (n - 4)

end

end A397801.P1625750942587812976

namespace A397801

/-- `val(n, 3)+a(n-4)` -/
def P1625750942587812976.Spec : Prop :=
  ∀ n, (P1625750942587812976.a n : ℤ) = A397801 n

end A397801

/-! ## A397801.P7685033454148543379

`val(A007662(n), 3)`
-/

namespace A397801.P7685033454148543379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A007662 n).toNat 3

end

end A397801.P7685033454148543379

namespace A397801

/-- `val(A007662(n), 3)` -/
def P7685033454148543379.Spec : Prop :=
  ∀ n, (P7685033454148543379.a n : ℤ) = A397801 n

end A397801

/-! ## A397801.P17712585066050755042

`val(A372995(n), 3)`
-/

namespace A397801.P17712585066050755042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A372995 n).toNat 3

end

end A397801.P17712585066050755042

namespace A397801

/-- `val(A372995(n), 3)` -/
def P17712585066050755042.Spec : Prop :=
  ∀ n, (P17712585066050755042.a n : ℤ) = A397801 n

end A397801

/-! ## A397801.P1645663325825072623

`val(A114800(2*n), 3)`
-/

namespace A397801.P1645663325825072623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A114800 (2 * n)).toNat 3

end

end A397801.P1645663325825072623

namespace A397801

/-- `val(A114800(2*n), 3)` -/
def P1645663325825072623.Spec : Prop :=
  ∀ n, (P1645663325825072623.a n : ℤ) = A397801 n

end A397801

/-!
# A397802: Expansion of e.g.f. sinh( 1 / (2 - exp(x)) - 1 ).

The programs for A397802, there is no canonical definition to state claims against.
-/

/-! ## A397802.P18209623836552255310

`A075729(n)-A396914(n)`
-/

namespace A397802.P18209623836552255310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075729 n - A396914 n

end

end A397802.P18209623836552255310

/-! ## A397802.P9388379312433642532

`A326626(n)+A321000(A347553(n+3))-A396914(n)`
-/

namespace A397802.P9388379312433642532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326626 n + A321000 (A347553 (n + 3)).toNat - A396914 n

end

end A397802.P9388379312433642532

/-! ## A397802.P2957680862326416147

`A326688(n)+A321000(A347553(n+3))-A396914(n)`
-/

namespace A397802.P2957680862326416147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326688 n + A321000 (A347553 (n + 3)).toNat - A396914 n

end

end A397802.P2957680862326416147

/-!
# A397803: a(n) = 2^((3^n - 1)/2).

The programs for A397803, the canonical program `A397803.P13251402341683626943` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397803 has offset 0).

The definition of A397803 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397803.P13251402341683626943

`2^((3^n-1)/2)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397803

/-- `2^((3^n-1)/2)` -/
def P13251402341683626943.Spec : Prop :=
  ∀ n, P13251402341683626943.a n = (A397803 n : ℝ)

end A397803

/-!
# A397805: Composite numbers whose 3rd smallest divisor is less than the square of their least prime factor.

The programs for A397805, the canonical program `A397805.P13663769163111520641` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397805 has offset 1).

The definition of A397805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3324 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397805.P12116581863150439178

`comp[A397962(n+1)-1]+1`
-/

namespace A397805.P12116581863150439178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397962 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A397805.P12116581863150439178

namespace A397805

/-- `comp[A397962(n+1)-1]+1` -/
def P12116581863150439178.Spec : Prop :=
  ∀ n, (P12116581863150439178.a n : ℤ) = A397805 (n + 1)

end A397805

/-! ## A397805.P13663769163111520641

`lt[1, A284259(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A397805

/-- `lt[1, A284259(n+1)]+1` -/
def P13663769163111520641.Spec : Prop :=
  ∀ n, (P13663769163111520641.a n : ℤ) = A397805 (n + 1)

theorem P13663769163111520641.correct : P13663769163111520641.Spec := by
  intro n
  simp only [A397805, Nat.add_sub_cancel]

end A397805

/-! ## A397805.P1593008953682587311

`A061767(lt[1, A284259(n+1)])`
-/

namespace A397805.P1593008953682587311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A397805.P1593008953682587311

namespace A397805

/-- `A061767(lt[1, A284259(n+1)])` -/
def P1593008953682587311.Spec : Prop :=
  ∀ n, P1593008953682587311.a n = A397805 (n + 1)

end A397805

/-! ## A397805.P3884891093836536996

`lt[A020639(n+1), A284260(n+1)]+1`
-/

namespace A397805.P3884891093836536996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A397805.P3884891093836536996

namespace A397805

/-- `lt[A020639(n+1), A284260(n+1)]+1` -/
def P3884891093836536996.Spec : Prop :=
  ∀ n, (P3884891093836536996.a n : ℤ) = A397805 (n + 1)

end A397805

/-! ## A397805.P8426100792264572749

`lt[1, A284259(A028310(n))]`
-/

namespace A397805.P8426100792264572749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284259 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A397805.P8426100792264572749

namespace A397805

/-- `lt[1, A284259(A028310(n))]` -/
def P8426100792264572749.Spec : Prop :=
  ∀ n, (P8426100792264572749.a n : ℤ) = A397805 (n + 1)

end A397805

/-! ## A397805.P8491724892347140283

`lt[3, A083399(A284255(n+1))+1]+1`
-/

namespace A397805.P8491724892347140283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (A284255 (n + 1)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A397805.P8491724892347140283

namespace A397805

/-- `lt[3, A083399(A284255(n+1))+1]+1` -/
def P8491724892347140283.Spec : Prop :=
  ∀ n, (P8491724892347140283.a n : ℤ) = A397805 (n + 1)

end A397805

/-! ## A397805.P3093510214926341917

`filter[A290965(n+1), A093719(#)]`
-/

namespace A397805.P3093510214926341917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A397805.P3093510214926341917

namespace A397805

/-- `filter[A290965(n+1), A093719(#)]` -/
def P3093510214926341917.Spec : Prop :=
  ∀ n, P3093510214926341917.a n = A397805 (n + 1)

end A397805

/-! ## A397805.P14120452623228865386

`∩[A047273(n+1), A290965(n+1)]`
-/

namespace A397805.P14120452623228865386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397805.P14120452623228865386

namespace A397805

/-- `∩[A047273(n+1), A290965(n+1)]` -/
def P14120452623228865386.Spec : Prop :=
  ∀ n, (P14120452623228865386.a n : ℤ) = A397805 (n + 1)

end A397805

/-!
# A397806: Maximum number of lists of n distinct real numbers in [0, 1) that produce the same list when Gaston's algorithm is applied to them.

The programs for A397806, there is no canonical definition to state claims against.
-/

/-! ## A397806.P13819242865778101771

`A136250(A319557(n))`
-/

namespace A397806.P13819242865778101771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136250 (A319557 n).toNat

end

end A397806.P13819242865778101771

/-! ## A397806.P1413169274446806687

`A213093(n)+A135549(A124536(n))`
-/

namespace A397806.P1413169274446806687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213093 n + A135549 (A124536 n).toNat

end

end A397806.P1413169274446806687

/-! ## A397806.P16778527357872570649

`A257684(A000240(n+1))+A000108(n)`
-/

namespace A397806.P16778527357872570649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257684 (A000240 (n + 1)).toNat + A000108 n

end

end A397806.P16778527357872570649

/-!
# A397807: Number of iterations of Gaston's algorithm required for every list of n distinct real numbers in [0, 1) to be either sorted or to never become sorted.

The programs for A397807, there is no canonical definition to state claims against.
-/

/-! ## A397807.P5178678901044539205

`A131808(A348012(n))`
-/

namespace A397807.P5178678901044539205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131808 (A348012 n).toNat

end

end A397807.P5178678901044539205

/-! ## A397807.P5984309955607853351

`A198304(n)-A203092(n)`
-/

namespace A397807.P5984309955607853351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198304 n - A203092 n

end

end A397807.P5984309955607853351

/-! ## A397807.P6963002048180774564

`A005217(n)-A265178(n+1)`
-/

namespace A397807.P6963002048180774564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005217 n - A265178 (n + 1)

end

end A397807.P6963002048180774564

/-! ## A397807.P11491339275286980865

`A238436(n)-A111142(n+1)`
-/

namespace A397807.P11491339275286980865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238436 n - A111142 (n + 1)

end

end A397807.P11491339275286980865

/-!
# A397808: Decimal representation of the Collatz iteration encoding of n.

The programs for A397808, there is no canonical definition to state claims against.
-/

/-! ## A397808.P431505080205025986

`A088697(A304715(n+1))`
-/

namespace A397808.P431505080205025986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088697 (A304715 (n + 1)).toNat

end

end A397808.P431505080205025986

/-! ## A397808.P10681055300725088124

`A030109(A125711(n+1))`
-/

namespace A397808.P10681055300725088124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030109 (A125711 (n + 1)).toNat

end

end A397808.P10681055300725088124

/-!
# A397809: a(n) is the least building visible from A400000(n) with a(1) = 0.

The programs for A397809, there is no canonical definition to state claims against.
-/

/-! ## A397809.P8092424630854020404

`A400228(A058331(n))%A001692(n)`
-/

namespace A397809.P8092424630854020404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A400228 (A058331 n).toNat) (A001692 n)

end

end A397809.P8092424630854020404

/-! ## A397809.P10083022556310124825

`A153063(A009195(n+1))+n`
-/

namespace A397809.P10083022556310124825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153063 (A009195 (n + 1)).toNat + (n : ℤ)

end

end A397809.P10083022556310124825

/-! ## A397809.P17444864970462075284

`A153063(A052126(n+1))+n`
-/

namespace A397809.P17444864970462075284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153063 (A052126 (n + 1)).toNat + (n : ℤ)

end

end A397809.P17444864970462075284

/-! ## A397809.P15682275006697639733

`n-A014081(A285539(n+1))`
-/

namespace A397809.P15682275006697639733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A014081 (A285539 (n + 1)).toNat

end

end A397809.P15682275006697639733

/-! ## A397809.P13702538114914002799

`n+1-A198069(A350015(n))`
-/

namespace A397809.P13702538114914002799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A198069 (A350015 n).toNat

end

end A397809.P13702538114914002799

/-!
# A397810: Numbers that are both the sum of two positive cubes and the difference of two nonzero fourth powers.

The programs for A397810, there is no canonical definition to state claims against.
-/

/-! ## A397810.P1910153764300617276

`filter[A147857(n+1), A373971(#)]`
-/

namespace A397810.P1910153764300617276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373971 (f1 j).toNat = 1) n)

end

end A397810.P1910153764300617276

/-!
# A397811: Number of 4-dimensional vector partitions of (n, n, n, n) into parts with nonnegative components (not all zero).

The programs for A397811, there is no canonical definition to state claims against.
-/

/-! ## A397811.P12755896592251928459

`A219727(C(n+5, 2)+n)`
-/

namespace A397811.P12755896592251928459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219727 (Nat.choose (n + 5) 2 + n)

end

end A397811.P12755896592251928459

/-!
# A397812: Number of tilings of a 3 X n rectangle, with all four corners removed, using dominoes and right trominoes.

The programs for A397812, the canonical program `A397812.P16094429491674660988` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397812 has offset 1).

The definition of A397812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397812.P16094429491674660988

`ogf((x-2x^2-3x^3+2x^4-10x^5)/(1-2x-6x^2+4x^3-11x^4-2x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397812

/-- `ogf((x-2x^2-3x^3+2x^4-10x^5)/(1-2x-6x^2+4x^3-11x^4-2x^5))` -/
def P16094429491674660988.Spec : Prop :=
  ∀ n, P16094429491674660988.a n = A397812 (n + 1)

theorem P16094429491674660988.correct : P16094429491674660988.Spec := by
  intro n
  simp only [A397812, Nat.add_sub_cancel]

end A397812

/-!
# A397814: Number of nonisomorphic directed acyclic graphs (DAGs) on n vertices with trivial automorphism group.

The programs for A397814, there is no canonical definition to state claims against.
-/

/-! ## A397814.P5964412934126126930

`A171895(2^∑[n])`
-/

namespace A397814.P5964412934126126930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171895 (2 ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A397814.P5964412934126126930

/-!
# A397820: The positive integers ordered by decreasing values of n -> prime(n+1)/prime(n).

The programs for A397820, there is no canonical definition to state claims against.
-/

/-! ## A397820.P10125714770657839990

`A000720(A130789(n+1))`
-/

namespace A397820.P10125714770657839990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A130789 (n + 1)).toNat

end

end A397820.P10125714770657839990

/-! ## A397820.P18430416815231415652

`∑{d}[A130789(n+1), A061395(#)]`
-/

namespace A397820.P18430416815231415652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A397820.P18430416815231415652

/-! ## A397820.P15560219294976379079

`A066328(or(A053866(n+1), A130789(n+1)))`
-/

namespace A397820.P15560219294976379079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (Int.lor (A053866 (n + 1)) (A130789 (n + 1))).toNat

end

end A397820.P15560219294976379079

/-! ## A397820.P8200688924943620942

`A061395(2*A130789(n+1))`
-/

namespace A397820.P8200688924943620942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A130789 (n + 1)).toNat

end

end A397820.P8200688924943620942

/-! ## A397820.P6712384657421385346

`fo[A389083(n+1)-1]+1`
-/

namespace A397820.P6712384657421385346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389083 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A397820.P6712384657421385346

/-! ## A397820.P1445883404628253537

`A036234(A130789(n+1)-1)`
-/

namespace A397820.P1445883404628253537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A130789 (n + 1) - 1).toNat

end

end A397820.P1445883404628253537

/-! ## A397820.P4333346884840836199

`∑{p}[A130789(n+1), A062778(#)]`
-/

namespace A397820.P4333346884840836199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A062778 p

end

end A397820.P4333346884840836199

/-! ## A397820.P3901085547194690225

`A383259(A130789(n+1)+1)+1`
-/

namespace A397820.P3901085547194690225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383259 (A130789 (n + 1) + 1).toNat + 1

end

end A397820.P3901085547194690225

/-! ## A397820.P2438884892494153328

`A321648(2*A130789(n+1))`
-/

namespace A397820.P2438884892494153328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321648 (2 * A130789 (n + 1)).toNat

end

end A397820.P2438884892494153328

/-!
# A397821: Squarefree k whose third smallest distinct prime factor is smaller than the square of the least prime factor.

The programs for A397821, there is no canonical definition to state claims against.
-/

/-! ## A397821.P14242080876906011963

`A007947(A321146(n+2))/2`
-/

namespace A397821.P14242080876906011963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (A321146 (n + 2)).toNat : ℚ) / 2

end

end A397821.P14242080876906011963

/-!
# A397828: Reduced Dedekind psi function: a(p1^e1*...*pN^eN) = lcm((p1+1)*p1^(e1-1), ..., (pN+1)*pN^(eN-1)).

The programs for A397828, there is no canonical definition to state claims against.
-/

/-! ## A397828.P8369864617411446481

`A001615(n+1)/A090106(2*n+1)%A000005(2*n+3)`
-/

namespace A397828.P8369864617411446481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 1) : ℚ) / (Int.tmod (A090106 (2 * n + 1)) (A000005 (2 * n + 3)) : ℚ)

end

end A397828.P8369864617411446481

/-! ## A397828.P14551379013751165094

`gcd(A001615(n+1), A001615(A341659(n+1)))`
-/

namespace A397828.P14551379013751165094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001615 (n + 1)) (A001615 (A341659 (n + 1)).toNat)

end

end A397828.P14551379013751165094

/-!
# A397829: Number of permutations of [n] such that the lengths of increasing and of decreasing runs are bounded by 3.

The programs for A397829, there is no canonical definition to state claims against.
-/

/-! ## A397829.P10381104084202161773

`A345194(n)-A101941(A000079(n))`
-/

namespace A397829.P10381104084202161773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345194 n - A101941 (A000079 n).toNat

end

end A397829.P10381104084202161773

/-! ## A397829.P10482334113187736402

`A345194(n)+A112315(A084955(n+1))`
-/

namespace A397829.P10482334113187736402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345194 n + A112315 (A084955 (n + 1)).toNat

end

end A397829.P10482334113187736402

/-! ## A397829.P2860479961916386453

`A345194(n)+A332671(A202086(n+1))`
-/

namespace A397829.P2860479961916386453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345194 n + A332671 (A202086 (n + 1)).toNat

end

end A397829.P2860479961916386453

/-!
# A397831: Indices of ones in A400000.

The programs for A397831, there is no canonical definition to state claims against.
-/

/-! ## A397831.P172140871147850870

`record[1+A397809(n+2)]`
-/

namespace A397831.P172140871147850870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A397809 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A397831.P172140871147850870

/-! ## A397831.P13541477488491645659

`1+eq[1, A400000(n+1)]`
-/

namespace A397831.P13541477488491645659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397831.P13541477488491645659

/-! ## A397831.P4292238044415689051

`lt[A400000(2+n), 2]+2`
-/

namespace A397831.P4292238044415689051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (2 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A397831.P4292238044415689051

/-! ## A397831.P9731047632941204009

`eq[A400110(n+2), n]+2`
-/

namespace A397831.P9731047632941204009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400110 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n + 2

end

end A397831.P9731047632941204009

/-! ## A397831.P9198671172584171562

`filter[xor(1, n)+1, A400000(#)]`
-/

namespace A397831.P9198671172584171562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A400000 (f1 j) = 1) n)

end

end A397831.P9198671172584171562

/-! ## A397831.P16674826642005605080

`eq[1, A400000(A028310(n))]`
-/

namespace A397831.P16674826642005605080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397831.P16674826642005605080

/-! ## A397831.P12210829023351398370

`A020725(eq[1, A400000(n+1)])`
-/

namespace A397831.P12210829023351398370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A397831.P12210829023351398370

/-!
# A397833: Number of binary words of length n containing the consecutive word abab.

The programs for A397833, the canonical program `A397833.P6945550512634513775` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397833 has offset 0).

The definition of A397833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397833.P1711191524026194222

`ogf(x^4/(1-4x+5x^2-4x^3+5x^4-2x^5))`
-/

namespace A397833.P1711191524026194222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -4, 5, -4, 5, -2] n

end

end A397833.P1711191524026194222

namespace A397833

/-- `ogf(x^4/(1-4x+5x^2-4x^3+5x^4-2x^5))` -/
def P1711191524026194222.Spec : Prop :=
  ∀ n, P1711191524026194222.a n = A397833 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1711191524026194222.correct : P1711191524026194222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397833, Nat.add_sub_cancel, A397833.P1711191524026194222.a, A397833.P6945550512634513775.a, A118870, A118870.P5488737142856365502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 0, 0, 1] [1, -4, 5, -4, 5, -2] [1] [1, -4, 5, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397833

/-! ## A397833.P6945550512634513775

`2^n-A118870(n)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397833

/-- `2^n-A118870(n)` -/
def P6945550512634513775.Spec : Prop :=
  ∀ n, P6945550512634513775.a n = A397833 n

theorem P6945550512634513775.correct : P6945550512634513775.Spec := by
  intro n
  simp only [A397833]

end A397833

/-! ## A397833.P12949939026209764770

`∑[A367396(abs(1-n))]`
-/

namespace A397833.P12949939026209764770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367396 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397833.P12949939026209764770

namespace A397833

/-- `∑[A367396(abs(1-n))]` -/
def P12949939026209764770.Spec : Prop :=
  ∀ n, P12949939026209764770.a n = A397833 n

end A397833

/-! ## A397833.P12806157993410794615

`A000225(n)-A118870(n)+1`
-/

namespace A397833.P12806157993410794615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - A118870 n + 1

end

end A397833.P12806157993410794615

namespace A397833

/-- `A000225(n)-A118870(n)+1` -/
def P12806157993410794615.Spec : Prop :=
  ∀ n, P12806157993410794615.a n = A397833 n

/-- Found by the tactic `unfold_references`. -/
theorem P12806157993410794615.correct : P12806157993410794615.Spec := by
  intro n
  simp only [A397833, Nat.add_sub_cancel, A397833.P12806157993410794615.a, A397833.P6945550512634513775.a, A000225, A000225.P6535533121115206393.a, A118870, A118870.P5488737142856365502.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A397833

/-! ## A397833.P5757967903288360084

`∑[A367396(n)]-A367396(n)`
-/

namespace A397833.P5757967903288360084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A367396 n

end

end A397833.P5757967903288360084

namespace A397833

/-- `∑[A367396(n)]-A367396(n)` -/
def P5757967903288360084.Spec : Prop :=
  ∀ n, P5757967903288360084.a n = A397833 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5757967903288360084.correct : P5757967903288360084.Spec := by
  sequence_tactic Tactics.window7_closers_references [A397833] [A397833.P5757967903288360084.f1, A397833.P5757967903288360084.a, A397833.P6945550512634513775.a] [A118870, A118870.P5488737142856365502.a, A367396, A367396.P3258263714388146902.a, A367400, A367400.P12110256212531602540.a, A112575, A112575.P15248625132262373415.a]

end A397833

/-!
# A397834: Number of binary words of length n containing the consecutive word ababab.

The programs for A397834, the canonical program `A397834.P2328111263137310151` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397834 has offset 0).

The definition of A397834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397834.P2328111263137310151

`ogf(x^6/(1-4x+5x^2-4x^3+5x^4-4x^5+5x^6-2x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397834

/-- `ogf(x^6/(1-4x+5x^2-4x^3+5x^4-4x^5+5x^6-2x^7))` -/
def P2328111263137310151.Spec : Prop :=
  ∀ n, P2328111263137310151.a n = A397834 n

theorem P2328111263137310151.correct : P2328111263137310151.Spec := by
  intro n
  simp only [A397834]

end A397834

/-! ## A397834.P90142280050487867

`A348960(A001631(n))`
-/

namespace A397834.P90142280050487867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348960 (A001631 n).toNat

end

end A397834.P90142280050487867

namespace A397834

/-- `A348960(A001631(n))` -/
def P90142280050487867.Spec : Prop :=
  ∀ n, P90142280050487867.a n = A397834 n

end A397834

/-! ## A397834.P14463571435489561331

`A071626(A396155(n)+1)`
-/

namespace A397834.P14463571435489561331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071626 (A396155 n + 1).toNat

end

end A397834.P14463571435489561331

namespace A397834

/-- `A071626(A396155(n)+1)` -/
def P14463571435489561331.Spec : Prop :=
  ∀ n, P14463571435489561331.a n = A397834 n

end A397834

/-! ## A397834.P9992183090453517953

`A135661(A338747(n)+1)`
-/

namespace A397834.P9992183090453517953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (A338747 n + 1).toNat

end

end A397834.P9992183090453517953

namespace A397834

/-- `A135661(A338747(n)+1)` -/
def P9992183090453517953.Spec : Prop :=
  ∀ n, P9992183090453517953.a n = A397834 n

end A397834

/-!
# A397835: Number of ternary words of length n over {a,b,c} containing the consecutive word abcabc.

The programs for A397835, the canonical program `A397835.P15543943406779029277` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397835 has offset 0).

The definition of A397835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397835.P1408893045046268844

`ogf(x^6/(1-6x+9x^2+x^3-6x^4+9x^5+x^6-3x^7))`
-/

namespace A397835.P1408893045046268844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -6, 9, 1, -6, 9, 1, -3] n

end

end A397835.P1408893045046268844

namespace A397835

/-- `ogf(x^6/(1-6x+9x^2+x^3-6x^4+9x^5+x^6-3x^7))` -/
def P1408893045046268844.Spec : Prop :=
  ∀ n, P1408893045046268844.a n = A397835 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1408893045046268844.correct : P1408893045046268844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397835, Nat.add_sub_cancel, A397835.P1408893045046268844.a, A397835.P15543943406779029277.a, A397837, A397837.P11095280767987462011.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 0, 0, 0, 0, 1] [1, -6, 9, 1, -6, 9, 1, -3] [1] [1, -6, 9, 1, -6, 9, 1, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397835

/-! ## A397835.P15543943406779029277

`3^n-A397837(n)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397835

/-- `3^n-A397837(n)` -/
def P15543943406779029277.Spec : Prop :=
  ∀ n, P15543943406779029277.a n = A397835 n

theorem P15543943406779029277.correct : P15543943406779029277.Spec := by
  intro n
  simp only [A397835]

end A397835

/-! ## A397835.P14283606344057971917

`A000244(n)%A397837(n)`
-/

namespace A397835.P14283606344057971917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000244 n) (A397837 n)

end

end A397835.P14283606344057971917

namespace A397835

/-- `A000244(n)%A397837(n)` -/
def P14283606344057971917.Spec : Prop :=
  ∀ n, P14283606344057971917.a n = A397835 n

end A397835

/-! ## A397835.P2969344638556275582

`A210716(A046938(n))`
-/

namespace A397835.P2969344638556275582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210716 (A046938 n).toNat

end

end A397835.P2969344638556275582

namespace A397835

/-- `A210716(A046938(n))` -/
def P2969344638556275582.Spec : Prop :=
  ∀ n, P2969344638556275582.a n = A397835 n

end A397835

/-! ## A397835.P12142801697360599082

`A374633(A325918(n))`
-/

namespace A397835.P12142801697360599082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374633 (A325918 n).toNat

end

end A397835.P12142801697360599082

namespace A397835

/-- `A374633(A325918(n))` -/
def P12142801697360599082.Spec : Prop :=
  ∀ n, P12142801697360599082.a n = A397835 n

end A397835

/-!
# A397837: Number of ternary words of length n over {a,b,c} avoiding the consecutive word abcabc.

The programs for A397837, the canonical program `A397837.P11095280767987462011` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397837 has offset 0).

The definition of A397837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397837.P9180682826090919445

`ogf((1+x^3)/(1-3x+x^3-3x^4+x^6))`
-/

namespace A397837.P9180682826090919445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 1] [1, -3, 0, 1, -3, 0, 1] n

end

end A397837.P9180682826090919445

namespace A397837

/-- `ogf((1+x^3)/(1-3x+x^3-3x^4+x^6))` -/
def P9180682826090919445.Spec : Prop :=
  ∀ n, P9180682826090919445.a n = A397837 n

/-- Found by the tactic `generating_function`. -/
theorem P9180682826090919445.correct : P9180682826090919445.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397837, Nat.add_sub_cancel, A397837.P9180682826090919445.a, A397837.P11095280767987462011.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397837

/-! ## A397837.P11095280767987462011

`3*a(n-1)-a(n-3)+3*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=81, a(5)=243`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397837

/-- `3*a(n-1)-a(n-3)+3*a(n-4)-a(n-6)` -/
def P11095280767987462011.Spec : Prop :=
  ∀ n, P11095280767987462011.a n = A397837 n

theorem P11095280767987462011.correct : P11095280767987462011.Spec := by
  intro n
  simp only [A397837]

end A397837

/-! ## A397837.P1477913368152880354

`3^n-A397835(n)`
-/

namespace A397837.P1477913368152880354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A397835 n

end

end A397837.P1477913368152880354

namespace A397837

/-- `3^n-A397835(n)` -/
def P1477913368152880354.Spec : Prop :=
  ∀ n, P1477913368152880354.a n = A397837 n

/-- Found by the tactic `unfold_references`. -/
theorem P1477913368152880354.correct : P1477913368152880354.Spec := by
  intro n
  simp only [A397837, Nat.add_sub_cancel, A397837.P1477913368152880354.a, A397837.P11095280767987462011.a, A397835, A397835.P15543943406779029277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A397837

/-! ## A397837.P14375459920916395939

`3^n-A210716(A046938(n))`
-/

namespace A397837.P14375459920916395939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A210716 (A046938 n).toNat

end

end A397837.P14375459920916395939

namespace A397837

/-- `3^n-A210716(A046938(n))` -/
def P14375459920916395939.Spec : Prop :=
  ∀ n, P14375459920916395939.a n = A397837 n

end A397837

/-! ## A397837.P12929046144639674718

`3^n-A374633(A325918(n))`
-/

namespace A397837.P12929046144639674718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A374633 (A325918 n).toNat

end

end A397837.P12929046144639674718

namespace A397837

/-- `3^n-A374633(A325918(n))` -/
def P12929046144639674718.Spec : Prop :=
  ∀ n, P12929046144639674718.a n = A397837 n

end A397837

/-!
# A397838: Antidiagonal products of the multifactorial array.

The programs for A397838, there is no canonical definition to state claims against.
-/

/-! ## A397838.P4726593797130575373

`∏{p}[∏[n!], (n+2-#)!]`
-/

namespace A397838.P4726593797130575373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial ((n + 2 : ℤ) - (p : ℤ)).toNat

end

end A397838.P4726593797130575373

/-! ## A397838.P5539732955381051151

`∏[∏{e}[A132911(n), #]]`
-/

namespace A397838.P5539732955381051151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132911 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A397838.P5539732955381051151

/-!
# A397839: a(n) = numerator of the average number of comparisons for sorting n elements by binary insertion.

The programs for A397839, there is no canonical definition to state claims against.
-/

/-! ## A397839.P2365623317527020474

`A359982(A088144(n+1))`
-/

namespace A397839.P2365623317527020474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359982 (A088144 (n + 1)).toNat

end

end A397839.P2365623317527020474

/-! ## A397839.P11513007366075964321

`A342001(A002866(n)*A007947(n+1))`
-/

namespace A397839.P11513007366075964321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (A002866 n * A007947 (n + 1)).toNat

end

end A397839.P11513007366075964321

/-!
# A397840: Number of simple connected double-toroidal graphs on n nodes.

The programs for A397840, there is no canonical definition to state claims against.
-/

/-! ## A397840.P1162102944937575383

`Δ[A395155(Δ[A265059(n)])]`
-/

namespace A397840.P1162102944937575383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265059 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395155 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A397840.P1162102944937575383

/-!
# A397842: Numbers k such that sigma(k) = psi(k) + omega(k)^7.

The programs for A397842, there is no canonical definition to state claims against.
-/

/-! ## A397842.P11669680002721538568

`∪[A001248(n+1), A392054(A371660(n))]`
-/

namespace A397842.P11669680002721538568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392054 (A371660 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397842.P11669680002721538568

/-! ## A397842.P7729643643922813077

`∪[A001248(n+1), A205783(A355494(2*n))]`
-/

namespace A397842.P7729643643922813077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205783 (A355494 (2 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397842.P7729643643922813077

/-! ## A397842.P16288000851641236737

`∪[A001248(n+1), A006093(A024430(3*n))]`
-/

namespace A397842.P16288000851641236737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A024430 (3 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397842.P16288000851641236737

/-! ## A397842.P16281240195184634604

`∪[A001248(n+1), A090847(A000225(3*n+1))]`
-/

namespace A397842.P16281240195184634604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090847 (A000225 (3 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397842.P16281240195184634604

/-!
# A397848: Near-repdigit primes such that no rearrangement of their digits (without leading zeros) results in any other prime number.

The programs for A397848, there is no canonical definition to state claims against.
-/

/-! ## A397848.P8833466143572990642

`∩[A164937(n+1), A246044(n+1)]`
-/

namespace A397848.P8833466143572990642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397848.P8833466143572990642

/-! ## A397848.P3104343827642052756

`∩[A210666(n+1), A246044(n+1)]`
-/

namespace A397848.P3104343827642052756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210666 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246044 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397848.P3104343827642052756

/-! ## A397848.P8252030483241124366

`∩[A164937(n+1), A245808(n+1)]`
-/

namespace A397848.P8252030483241124366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397848.P8252030483241124366

/-!
# A397850: Number of tilings of a 4 X n rectangle using straight trominoes and Z-tetrominoes.

The programs for A397850, there is no canonical definition to state claims against.
-/

/-! ## A397850.P9408235347310716166

`A145105(A079284(n))`
-/

namespace A397850.P9408235347310716166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145105 (A079284 n).toNat

end

end A397850.P9408235347310716166

/-! ## A397850.P12908337262346928005

`A289035(n+1)*A338094(A000085(n+2))`
-/

namespace A397850.P12908337262346928005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289035 (n + 1) * A338094 (A000085 (n + 2)).toNat

end

end A397850.P12908337262346928005

/-! ## A397850.P3145951052365003373

`A079978(2*(n+1))*A108372(A003242(n))`
-/

namespace A397850.P3145951052365003373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (2 * (n + 1)) * A108372 (A003242 n).toNat

end

end A397850.P3145951052365003373

/-! ## A397850.P12785721226673518638

`A259361(A090649(2*n+3)*A378985(n+1))`
-/

namespace A397850.P12785721226673518638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A090649 (2 * n + 3) * A378985 (n + 1)).toNat

end

end A397850.P12785721226673518638

/-! ## A397850.P1716992495830758483

`A059876(A018190(n+1))*A133080(2*n+5)`
-/

namespace A397850.P1716992495830758483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059876 (A018190 (n + 1)).toNat * A133080 (2 * n + 5)

end

end A397850.P1716992495830758483

/-!
# A397851: The factorial base expansion of a(n) equals the canonical snowball representation of n.

The programs for A397851, there is no canonical definition to state claims against.
-/

/-! ## A397851.P741335289670511010

`A322001(A397794(n))`
-/

namespace A397851.P741335289670511010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322001 (A397794 n).toNat

end

end A397851.P741335289670511010

/-!
# A397857: G.f. A(x) satisfies A(x) = 1 + x * (1+x)^3 * A(x * (1+x)).

The programs for A397857, there is no canonical definition to state claims against.
-/

/-! ## A397857.P3005794338739824973

`A127782(n+3)-A360887(n+1)`
-/

namespace A397857.P3005794338739824973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127782 (n + 3) - A360887 (n + 1)

end

end A397857.P3005794338739824973

/-! ## A397857.P2388814905254741389

`A111854(A329693(3*n+4)-A001221(n+1))`
-/

namespace A397857.P2388814905254741389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111854 (A329693 (3 * n + 4) - A001221 (n + 1)).toNat

end

end A397857.P2388814905254741389

/-!
# A397858: G.f. A(x) satisfies A(x) = 1 + x * A(x * (1+x)^2).

The programs for A397858, there is no canonical definition to state claims against.
-/

/-! ## A397858.P15561340746713459166

`A088937(A089407(n))`
-/

namespace A397858.P15561340746713459166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088937 (A089407 n).toNat

end

end A397858.P15561340746713459166

/-! ## A397858.P9612839406254070031

`A106432(A082149(n))`
-/

namespace A397858.P9612839406254070031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A082149 n).toNat

end

end A397858.P9612839406254070031

/-! ## A397858.P10375672969112313687

`A319837(A201951(n))`
-/

namespace A397858.P10375672969112313687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319837 (A201951 n).toNat

end

end A397858.P10375672969112313687

/-!
# A397859: G.f. A(x) satisfies A(x) = 1 + x * (1+x) * A(x * (1+x)^2).

The programs for A397859, there is no canonical definition to state claims against.
-/

/-! ## A397859.P1272531879787366192

`A261585(A336417(n+2)-A336461(n+1))`
-/

namespace A397859.P1272531879787366192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A336417 (n + 2) - A336461 (n + 1)).toNat

end

end A397859.P1272531879787366192

/-!
# A397860: G.f. A(x) satisfies A(x) = 1 + x * (1+x)^3 * A(x * (1+x)^2).

The programs for A397860, there is no canonical definition to state claims against.
-/

/-! ## A397860.P8242390064285100042

`A058360(∑[A029507(n+1)])`
-/

namespace A397860.P8242390064285100042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029507 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058360 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A397860.P8242390064285100042

/-! ## A397860.P13315789012501220683

`A230980(A345464(n+2)+1)`
-/

namespace A397860.P13315789012501220683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A345464 (n + 2) + 1).toNat

end

end A397860.P13315789012501220683

/-!
# A397861: G.f. A(x) satisfies A(x) = 1 + x * A(x * (1+x)^3).

The programs for A397861, there is no canonical definition to state claims against.
-/

/-! ## A397861.P7937918129181778780

`A257807(A394484(n+1)+A381021(n))`
-/

namespace A397861.P7937918129181778780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257807 (A394484 (n + 1) + A381021 n).toNat

end

end A397861.P7937918129181778780

/-! ## A397861.P7816211836663780152

`A194640(A385949(n))`
-/

namespace A397861.P7816211836663780152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194640 (A385949 n).toNat

end

end A397861.P7816211836663780152

/-! ## A397861.P14693061910154691553

`A087866(2*A000142(n))`
-/

namespace A397861.P14693061910154691553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087866 (2 * A000142 n).toNat

end

end A397861.P14693061910154691553

/-!
# A397862: G.f. A(x) satisfies A(x) = 1 + x * (1+x) * A(x * (1+x)^3).

The programs for A397862, there is no canonical definition to state claims against.
-/

/-! ## A397862.P379464398276084888

`A259201(n)+A172474(A274804(n))`
-/

namespace A397862.P379464398276084888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259201 (n + 20) + A172474 (A274804 n).toNat

end

end A397862.P379464398276084888

/-! ## A397862.P13007861690897866152

`A172474(A369571(n+2)+A274804(n))`
-/

namespace A397862.P13007861690897866152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172474 (A369571 (n + 2) + A274804 n).toNat

end

end A397862.P13007861690897866152

/-!
# A397863: G.f. A(x) satisfies A(x) = 1 + x * (1+x)^2 * A(x * (1+x)^3).

The programs for A397863, there is no canonical definition to state claims against.
-/

/-! ## A397863.P9413253071626349980

`A124753(n)+A004526(A394961(n))`
-/

namespace A397863.P9413253071626349980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124753 n + A004526 (A394961 n).toNat

end

end A397863.P9413253071626349980

/-! ## A397863.P12107214956931660473

`A116928(A057524(n))`
-/

namespace A397863.P12107214956931660473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116928 (A057524 n).toNat

end

end A397863.P12107214956931660473

/-!
# A397877: Length of the repeating part of row n of A281001.

The programs for A397877, there is no canonical definition to state claims against.
-/

/-! ## A397877.P9341042979244259844

`A383748(A383747(A005117(A005117(n+1))))`
-/

namespace A397877.P9341042979244259844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383748 (A383747 (A005117 (A005117 (n + 1)).toNat).toNat).toNat

end

end A397877.P9341042979244259844

/-! ## A397877.P727000106289363368

`A003589(A234388(n+1))`
-/

namespace A397877.P727000106289363368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003589 (A234388 (n + 1)).toNat

end

end A397877.P727000106289363368

/-! ## A397877.P2254908820609468002

`A299229(A273364(n+1)-1)`
-/

namespace A397877.P2254908820609468002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299229 (A273364 (n + 1) - 1).toNat

end

end A397877.P2254908820609468002

/-! ## A397877.P13503773481557836405

`A077199(A376017(n+1))`
-/

namespace A397877.P13503773481557836405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077199 (A376017 (n + 1)).toNat

end

end A397877.P13503773481557836405

/-! ## A397877.P18037885605584369138

`A217586(A007147(n+4))+2`
-/

namespace A397877.P18037885605584369138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217586 (A007147 (n + 4)).toNat + 2

end

end A397877.P18037885605584369138

/-!
# A397879: Largest integer of the form r^k whose base-n alternating digital root is r and whose number of base-n digits is k.

The programs for A397879, there is no canonical definition to state claims against.
-/

/-! ## A397879.P2969916789529429326

`A031218(n+1)^A005117(A385355(n))`
-/

namespace A397879.P2969916789529429326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031218 (n + 1) : ℚ) ^ (A005117 (A385355 n).toNat : ℤ)

end

end A397879.P2969916789529429326

/-!
# A397881: E.g.f. A(x) satisfies A(x) = 1 + x * exp(x) * A(x * exp(2*x)).

The programs for A397881, there is no canonical definition to state claims against.
-/

/-! ## A397881.P17743036061975882595

`A396825(floor(exp(4/11)*n!))`
-/

namespace A397881.P17743036061975882595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396825 ⌊Real.exp ((4 : ℚ) / 11 : ℝ) * (Nat.factorial n : ℝ)⌋.toNat

end

end A397881.P17743036061975882595

/-!
# A397882: E.g.f. A(x) satisfies A(x) = 1 + x * exp(2*x) * A(x * exp(2*x)).

The programs for A397882, there is no canonical definition to state claims against.
-/

/-! ## A397882.P16629004722849036529

`A396965(n+1)/(n+1)`
-/

namespace A397882.P16629004722849036529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A396965 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A397882.P16629004722849036529

/-!
# A397883: a(n) = r(2,n,2) where r(m,n,k) is the number of possible outcomes in a race with n participants that contains exactly k ties of size at least m.

The programs for A397883, there is no canonical definition to state claims against.
-/

/-! ## A397883.P14902277193009290047

`A257302(4+a(n-1)*A043309(n+1))+4` with `a(0)=0, a(1)=0, a(2)=0, a(3)=6`
-/

namespace A397883.P14902277193009290047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 6] fun n a =>
  A257302 (4 + a (n - 1) * A043309 (n + 1)).toNat + 4

end

end A397883.P14902277193009290047

/-! ## A397883.P14867434419172951218

`A003736(n+2)%A216345(A168268(2*n))`
-/

namespace A397883.P14867434419172951218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003736 (n + 2)) (A216345 (A168268 (2 * n)).toNat)

end

end A397883.P14867434419172951218

/-!
# A397885: a(n) is the number of tilings of a 7 X 5n rectangle into I-pentominoes.

The programs for A397885, the canonical program `A397885.P5247711163925932801` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397885 has offset 0).

The definition of A397885 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397885.P5247711163925932801

`ogf((1-4x+6x^2-4x^3+x^4)/(1-8x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397885

/-- `ogf((1-4x+6x^2-4x^3+x^4)/(1-8x+10x^2-10x^3+5x^4-x^5))` -/
def P5247711163925932801.Spec : Prop :=
  ∀ n, P5247711163925932801.a n = A397885 n

theorem P5247711163925932801.correct : P5247711163925932801.Spec := by
  intro n
  simp only [A397885]

end A397885

/-!
# A397887: a(1) = 1; a(n) = n + a(A026238(n)) for n > 1.

The programs for A397887, the canonical program `A397887.P4753864704729239179` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397887 has offset 1).

The definition of A397887 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397887.P4753864704729239179

`n+1+a(A026238(n+1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A397887

/-- `n+1+a(A026238(n+1)-1)` -/
def P4753864704729239179.Spec : Prop :=
  ∀ n, (P4753864704729239179.a n : ℤ) = A397887 (n + 1)

theorem P4753864704729239179.correct : P4753864704729239179.Spec := by
  intro n
  simp only [A397887, Nat.add_sub_cancel]

end A397887

/-! ## A397887.P401871648336510042

`n+1+a(floor(A073897(n+1)/2)-1)` with `a(0)=1`
-/

namespace A397887.P401871648336510042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n + 1 + a (⌊(A073897 (n + 1) : ℚ) / 2⌋ - 1).toNat

end

end A397887.P401871648336510042

namespace A397887

/-- `n+1+a(floor(A073897(n+1)/2)-1)` -/
def P401871648336510042.Spec : Prop :=
  ∀ n, (P401871648336510042.a n : ℤ) = A397887 (n + 1)

end A397887

/-!
# A397889: Maximum size of a 3-symmetric tripod packing of order n.

The programs for A397889, there is no canonical definition to state claims against.
-/

/-! ## A397889.P251186056739619130

`ceil(xor(n², A007318(n))/6)+2*n`
-/

namespace A397889.P251186056739619130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n ^ 2 : ℤ) (A007318 n) : ℚ) / 6⌉ + (2 * n : ℤ)

end

end A397889.P251186056739619130

/-! ## A397889.P14588431338993410179

`A001651(A282168(n+1))`
-/

namespace A397889.P14588431338993410179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A282168 (n + 1)).toNat

end

end A397889.P14588431338993410179

/-! ## A397889.P6428114220101430141

`A390737(n)+A024193(n+1)`
-/

namespace A397889.P6428114220101430141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390737 n + A024193 (n + 1)

end

end A397889.P6428114220101430141

/-! ## A397889.P15581741190940087519

`A087823(n+1)+A046992(n+1)`
-/

namespace A397889.P15581741190940087519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087823 (n + 1) + A046992 (n + 1)

end

end A397889.P15581741190940087519

/-!
# A397890: Minimum binary length of a standard-order composition with n distinct runs; bit length of A351015(n).

The programs for A397890, the canonical program `A397890.P17401045601756210256` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397890 has offset 0).

The definition of A397890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397890.P8733341169319978684

`∑[fp[∑[∏{e}[n, #+1]]]]`
-/

namespace A397890.P8733341169319978684
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), (Nat.factorization (f4 n) p + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P8733341169319978684

namespace A397890

/-- `∑[fp[∑[∏{e}[n, #+1]]]]` -/
def P8733341169319978684.Spec : Prop :=
  ∀ n, (P8733341169319978684.a n : ℤ) = A397890 n

end A397890

/-! ## A397890.P7685009507468998897

`∑[comp[∑[∏{e}[n, #+1]]+n]-n]`
-/

namespace A397890.P7685009507468998897
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), (Nat.factorization (f4 n) p + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P7685009507468998897

namespace A397890

/-- `∑[comp[∑[∏{e}[n, #+1]]+n]-n]` -/
def P7685009507468998897.Spec : Prop :=
  ∀ n, P7685009507468998897.a n = A397890 n

end A397890

/-! ## A397890.P16135888425009026627

`∑[fp[A054519(n)]]`
-/

namespace A397890.P16135888425009026627
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P16135888425009026627

namespace A397890

/-- `∑[fp[A054519(n)]]` -/
def P16135888425009026627.Spec : Prop :=
  ∀ n, (P16135888425009026627.a n : ℤ) = A397890 n

end A397890

/-! ## A397890.P14696350921834906918

`∑[∑[char[A006218(n)+1]]]`
-/

namespace A397890.P14696350921834906918
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P14696350921834906918

namespace A397890

/-- `∑[∑[char[A006218(n)+1]]]` -/
def P14696350921834906918.Spec : Prop :=
  ∀ n, (P14696350921834906918.a n : ℤ) = A397890 n

end A397890

/-! ## A397890.P7147407928526433563

`∑[∑[char[A362059(n+1)+1]]]`
-/

namespace A397890.P7147407928526433563
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362059 (n + 1) + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P7147407928526433563

namespace A397890

/-- `∑[∑[char[A362059(n+1)+1]]]` -/
def P7147407928526433563.Spec : Prop :=
  ∀ n, (P7147407928526433563.a n : ℤ) = A397890 n

end A397890

/-! ## A397890.P12818594974480040570

`∑[comp[∑[A000005(n+1)+1]]-n]+n`
-/

namespace A397890.P12818594974480040570
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A397890.P12818594974480040570

namespace A397890

/-- `∑[comp[∑[A000005(n+1)+1]]-n]+n` -/
def P12818594974480040570.Spec : Prop :=
  ∀ n, P12818594974480040570.a n = A397890 n

end A397890

/-! ## A397890.P5587809186261576052

`A061017(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A397890.P5587809186261576052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A061017 n + a (A023443 n).toNat

end

end A397890.P5587809186261576052

namespace A397890

/-- `A061017(n)+a(A023443(n))` -/
def P5587809186261576052.Spec : Prop :=
  ∀ n, P5587809186261576052.a n = A397890 n

end A397890

/-! ## A397890.P17401045601756210256

`∑[A061017(n+1)]-A061017(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A397890

/-- `∑[A061017(n+1)]-A061017(n+1)` -/
def P17401045601756210256.Spec : Prop :=
  ∀ n, P17401045601756210256.a n = A397890 n

theorem P17401045601756210256.correct : P17401045601756210256.Spec := by
  intro n
  simp only [A397890]

end A397890

/-! ## A397890.P387298801101818633

`∑[ceil(log2(A272919(n+1)))]`
-/

namespace A397890.P387298801101818633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A272919 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397890.P387298801101818633

namespace A397890

/-- `∑[ceil(log2(A272919(n+1)))]` -/
def P387298801101818633.Spec : Prop :=
  ∀ n, P387298801101818633.a n = A397890 n

end A397890

/-!
# A397891: Number of free polysticks (polyedges) with n edges in which no vertex has degree 2.

The programs for A397891, there is no canonical definition to state claims against.
-/

/-! ## A397891.P8123190524733603963

`A124762(A113205(n+6))+A113205(n+6)`
-/

namespace A397891.P8123190524733603963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124762 (A113205 (n + 6)).toNat + A113205 (n + 6)

end

end A397891.P8123190524733603963

/-!
# A397894: E.g.f. A(x) satisfies A(x) = 1 + x * exp(-x) * A(x * exp(x)).

The programs for A397894, there is no canonical definition to state claims against.
-/

/-! ## A397894.P16337701710991747367

`A369287(n!+2)`
-/

namespace A397894.P16337701710991747367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369287 (Nat.factorial n + 2)

end

end A397894.P16337701710991747367

/-! ## A397894.P9818022877442810193

`A222944(a(n-1))*n` with `a(0)=1, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A397894.P9818022877442810193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 3] fun n a =>
  A222944 (a (n - 1)).toNat * (n : ℤ)

end

end A397894.P9818022877442810193

/-!
# A397895: a(n) is the least prime q such that gcd(q+1, A400109(n)+1) = 2*n.

The programs for A397895, there is no canonical definition to state claims against.
-/

/-! ## A397895.P210265279735309270

`A393607((n+1)*(2*n+3))`
-/

namespace A397895.P210265279735309270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393607 ((n + 1) * (2 * n + 3))

end

end A397895.P210265279735309270

/-! ## A397895.P12701602775467136545

`A052333(A250266(n+1))`
-/

namespace A397895.P12701602775467136545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052333 (A250266 (n + 1)).toNat

end

end A397895.P12701602775467136545

/-!
# A397897: a(n) = Sum_{j=1..n} (-1)^(j+1) * j * prime(n-j+1).

The programs for A397897, the canonical program `A397897.P10416135777402412473` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397897 has offset 0).

The definition of A397897 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (-1)^(#+1+1)*(#+1)*A000040(n-#)]` (program `A397897.P10416135777402412473`, by `A397897.P10416135777402412473.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397897.P2133859419162163201

`A000040(n)-2*a(n-1)-a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A397897.P2133859419162163201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  A000040 n - 2 * a (n - 1) - a (n - 2)

end

end A397897.P2133859419162163201

namespace A397897

/-- `A000040(n)-2*a(n-1)-a(n-2)` -/
def P2133859419162163201.Spec : Prop :=
  ∀ n, P2133859419162163201.a n = A397897 n

end A397897

/-! ## A397897.P10416135777402412473

`∑{#}[n-1, (-1)^(#+1+1)*(#+1)*A000040(n-#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397897

/-- `∑{#}[n-1, (-1)^(#+1+1)*(#+1)*A000040(n-#)]` -/
def P10416135777402412473.Spec : Prop :=
  ∀ n, P10416135777402412473.a n = A397897 n

theorem P10416135777402412473.correct : P10416135777402412473.Spec := by
  intro n
  simp only [A397897]

end A397897

/-! ## A397897.P15100727041711541340

`∑{#}[n-1, (-1)^(#+1+1)*(#+1)*A000040(n-(#+1)+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397897.P15100727041711541340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ (k + 1 + 1) * (k + 1 : ℤ) * A000040 ((n : ℤ) - (k + 1 : ℤ) + 1).toNat

end

end A397897.P15100727041711541340

namespace A397897

/-- `∑{#}[n-1, (-1)^(#+1+1)*(#+1)*A000040(n-(#+1)+1)]` -/
def P15100727041711541340.Spec : Prop :=
  ∀ n, P15100727041711541340.a n = A397897 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15100727041711541340.correct : P15100727041711541340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397897] [A397897.P15100727041711541340.f1, A397897.P15100727041711541340.a, A397897.P10416135777402412473.f1, A397897.P10416135777402412473.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A397897

/-! ## A397897.P63849065271477274

`A008347(n)-a(n-1)` with `a(0)=0`
-/

namespace A397897.P63849065271477274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A008347 n - a (n - 1)

end

end A397897.P63849065271477274

namespace A397897

/-- `A008347(n)-a(n-1)` -/
def P63849065271477274.Spec : Prop :=
  ∀ n, P63849065271477274.a n = A397897 n

end A397897

/-! ## A397897.P1748376561413775553

`Δ[A355726(n)]-a(n-1)` with `a(0)=0`
-/

namespace A397897.P1748376561413775553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355726 n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A397897.P1748376561413775553

namespace A397897

/-- `Δ[A355726(n)]-a(n-1)` -/
def P1748376561413775553.Spec : Prop :=
  ∀ n, P1748376561413775553.a n = A397897 n

end A397897

/-! ## A397897.P4717330218131506028

`∑[A008347(n)*A033999(n)]*A033999(n)`
-/

namespace A397897.P4717330218131506028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A397897.P4717330218131506028

namespace A397897

/-- `∑[A008347(n)*A033999(n)]*A033999(n)` -/
def P4717330218131506028.Spec : Prop :=
  ∀ n, P4717330218131506028.a n = A397897 n

end A397897

/-!
# A397898: Values of the discriminant b^2 - 4*a*c of the quadratic equation a*x^2 + b*x + c = 0 for triples (a, b, c) of positive numbers, ordered first by their sum and then component-wise.

The programs for A397898, there is no canonical definition to state claims against.
-/

/-! ## A397898.P1252972812067718098

`A057557(3*(n+1)-1)²-4*A057557(3*(n+1)-2)*A057557(3*(n+1))`
-/

namespace A397898.P1252972812067718098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057557 (3 * (n + 1) - 1) ^ 2 - 4 * A057557 (3 * (n + 1) - 2) * A057557 (3 * (n + 1))

end

end A397898.P1252972812067718098

