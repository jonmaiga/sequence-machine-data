import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C050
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A348901: G.f. A(x) satisfies: A(x) = 1 / (1 + x - 2 * x * A(2*x)).

The programs for A348901, there is no canonical definition to state claims against.
-/

/-! ## A348901.P13301178748865696905

`A186219(A248828(n))`
-/

namespace A348901.P13301178748865696905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186219 (A248828 n).toNat

end

end A348901.P13301178748865696905

/-!
# A348903: G.f. A(x) satisfies: A(x) = 1 / (1 - 2*x - x * A(2*x)).

The programs for A348903, there is no canonical definition to state claims against.
-/

/-! ## A348903.P2909826308983346208

`A056911(A385835(n))`
-/

namespace A348903.P2909826308983346208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056911 (A385835 n).toNat

end

end A348903.P2909826308983346208

/-!
# A348904: G.f. A(x) satisfies: A(x) = 1 / (1 - 3*x - x * A(2*x)).

The programs for A348904, there is no canonical definition to state claims against.
-/

/-! ## A348904.P2644586026282480368

`5*A170882(a(n-1))-1` with `a(0)=1`
-/

namespace A348904.P2644586026282480368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * A170882 (a (n - 1)).toNat - 1

end

end A348904.P2644586026282480368

/-!
# A348905: Number of permutations of size n that require exactly n-1 iterations of the pop-stack sorting map to reach the identity.

The programs for A348905, there is no canonical definition to state claims against.
-/

/-! ## A348905.P13342968770362703300

`A359413(∑[1+n])`
-/

namespace A348905.P13342968770362703300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359413 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A348905.P13342968770362703300

/-! ## A348905.P15853217186796060617

`A008621(A162664(n!))`
-/

namespace A348905.P15853217186796060617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A162664 (Nat.factorial n)).toNat

end

end A348905.P15853217186796060617

/-! ## A348905.P6607225619839982533

`A008611(A125657(n)+A000138(n))`
-/

namespace A348905.P6607225619839982533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A125657 n + A000138 n).toNat

end

end A348905.P6607225619839982533

/-!
# A348906: Squares with a square number of 1's in their binary expansion.

The programs for A348906, the canonical program `A348906.P13398329411411546203` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348906 has offset 1).

The definition of A348906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1563 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348906.P13398329411411546203

`eq[1, A010052(A159918(n))]²`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348906

/-- `eq[1, A010052(A159918(n))]²` -/
def P13398329411411546203.Spec : Prop :=
  ∀ n, (P13398329411411546203.a n : ℤ) = A348906 (n + 1)

theorem P13398329411411546203.correct : P13398329411411546203.Spec := by
  intro n
  simp only [A348906, Nat.add_sub_cancel]

end A348906

/-! ## A348906.P17993606630281176998

`eq[A000122(A159918(n)), A040000(n)]²`
-/

namespace A348906.P17993606630281176998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A159918 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A348906.P17993606630281176998

namespace A348906

/-- `eq[A000122(A159918(n)), A040000(n)]²` -/
def P17993606630281176998.Spec : Prop :=
  ∀ n, (P17993606630281176998.a n : ℤ) = A348906 (n + 1)

end A348906

/-! ## A348906.P3631681434539224316

`eq[A002828(A159918(n)), A057427(n)]²`
-/

namespace A348906.P3631681434539224316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A159918 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A348906.P3631681434539224316

namespace A348906

/-- `eq[A002828(A159918(n)), A057427(n)]²` -/
def P3631681434539224316.Spec : Prop :=
  ∀ n, (P3631681434539224316.a n : ℤ) = A348906 (n + 1)

end A348906

/-! ## A348906.P17787326654096239249

`∩[A084561(n+1), n²]`
-/

namespace A348906.P17787326654096239249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084561 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A348906.P17787326654096239249

namespace A348906

/-- `∩[A084561(n+1), n²]` -/
def P17787326654096239249.Spec : Prop :=
  ∀ n, (P17787326654096239249.a n : ℤ) = A348906 (n + 1)

end A348906

/-! ## A348906.P3529989835193625933

`∩[A000290(n), A084561(n+1)]`
-/

namespace A348906.P3529989835193625933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348906.P3529989835193625933

namespace A348906

/-- `∩[A000290(n), A084561(n+1)]` -/
def P3529989835193625933.Spec : Prop :=
  ∀ n, (P3529989835193625933.a n : ℤ) = A348906 (n + 1)

end A348906

/-!
# A348907: If n is prime, a(n) = n, else a(n) = a(n-pi(n)), n >= 2; where pi is the prime counting function A000720.

The programs for A348907, the canonical program `A348907.P8875665345231982490` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348907 has offset 2).

The definition of A348907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348907.P16000489830385453091

`A000040(A349191(1+n))`
-/

namespace A348907.P16000489830385453091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A349191 (1 + n)).toNat

end

end A348907.P16000489830385453091

namespace A348907

/-- `A000040(A349191(1+n))` -/
def P16000489830385453091.Spec : Prop :=
  ∀ n, P16000489830385453091.a n = A348907 (n + 2)

end A348907

/-! ## A348907.P17754971838332015635

`A008578(1+A349191(n+1))`
-/

namespace A348907.P17754971838332015635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A349191 (n + 1)).toNat

end

end A348907.P17754971838332015635

namespace A348907

/-- `A008578(1+A349191(n+1))` -/
def P17754971838332015635.Spec : Prop :=
  ∀ n, P17754971838332015635.a n = A348907 (n + 2)

end A348907

/-! ## A348907.P10706907229739446528

`A158611(A349191(n+1)+2)`
-/

namespace A348907.P10706907229739446528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A349191 (n + 1) + 2).toNat

end

end A348907.P10706907229739446528

namespace A348907

/-- `A158611(A349191(n+1)+2)` -/
def P10706907229739446528.Spec : Prop :=
  ∀ n, P10706907229739446528.a n = A348907 (n + 2)

end A348907

/-! ## A348907.P11246726081462137911

`A207790(2*A349191(n+1))`
-/

namespace A348907.P11246726081462137911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207790 (2 * A349191 (n + 1)).toNat

end

end A348907.P11246726081462137911

namespace A348907

/-- `A207790(2*A349191(n+1))` -/
def P11246726081462137911.Spec : Prop :=
  ∀ n, P11246726081462137911.a n = A348907 (n + 2)

end A348907

/-! ## A348907.P8875665345231982490

`A008578(A342165(n+2))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348907

/-- `A008578(A342165(n+2))` -/
def P8875665345231982490.Spec : Prop :=
  ∀ n, P8875665345231982490.a n = A348907 (n + 2)

theorem P8875665345231982490.correct : P8875665345231982490.Spec := by
  intro n
  simp only [A348907, Nat.add_sub_cancel]

end A348907

/-! ## A348907.P5834852350327083789

`A237739(A000265(A071574(n+2)))`
-/

namespace A348907.P5834852350327083789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237739 (A000265 (A071574 (n + 2)).toNat).toNat

end

end A348907.P5834852350327083789

namespace A348907

/-- `A237739(A000265(A071574(n+2)))` -/
def P5834852350327083789.Spec : Prop :=
  ∀ n, P5834852350327083789.a n = A348907 (n + 2)

end A348907

/-!
# A348910: a(n) is the "real" part of f(n) = Sum_{k>=0, d_k>0} w^(d_k-1) * (-2)^k where Sum_{k>=0} d_k * 4^k is the base-4 representation of n and w = -1/2 + sqrt(-3)/2 is a primitive cube root of unity; sequence A348911 gives "w" parts.

The programs for A348910, the canonical program `A348910.P3751625340515346443` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348910 has offset 0).

The definition of A348910 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348910.P17970593725130292645

`A348911(A057300(n))`
-/

namespace A348910.P17970593725130292645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348911 (A057300 n).toNat

end

end A348910.P17970593725130292645

namespace A348910

/-- `A348911(A057300(n))` -/
def P17970593725130292645.Spec : Prop :=
  ∀ n, P17970593725130292645.a n = A348910 n

end A348910

/-! ## A348910.P4665178888632138857

`-A348911(A004468(n))`
-/

namespace A348910.P4665178888632138857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A348911 (A004468 n).toNat

end

end A348910.P4665178888632138857

namespace A348910

/-- `-A348911(A004468(n))` -/
def P4665178888632138857.Spec : Prop :=
  ∀ n, P4665178888632138857.a n = A348910 n

end A348910

/-! ## A348910.P4372682863729646584

`-A348911(xor(n, A006015(n)))`
-/

namespace A348910.P4372682863729646584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A348911 (Int.xor (n : ℤ) (A006015 n)).toNat

end

end A348910.P4372682863729646584

namespace A348910

/-- `-A348911(xor(n, A006015(n)))` -/
def P4372682863729646584.Spec : Prop :=
  ∀ n, P4372682863729646584.a n = A348910 n

end A348910

/-! ## A348910.P5579940429199495115

`-A348911(A006015(A006015(n)))`
-/

namespace A348910.P5579940429199495115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A348911 (A006015 (A006015 n).toNat).toNat

end

end A348910.P5579940429199495115

namespace A348910

/-- `-A348911(A006015(A006015(n)))` -/
def P5579940429199495115.Spec : Prop :=
  ∀ n, P5579940429199495115.a n = A348910 n

end A348910

/-! ## A348910.P3751625340515346443

`A318702(A048728(n))+A318702(n)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A348910

/-- `A318702(A048728(n))+A318702(n)` -/
def P3751625340515346443.Spec : Prop :=
  ∀ n, P3751625340515346443.a n = A348910 n

theorem P3751625340515346443.correct : P3751625340515346443.Spec := by
  intro n
  simp only [A348910]

end A348910

/-! ## A348910.P1362299916187630612

`A348911(A006015(n))+A348911(n)`
-/

namespace A348910.P1362299916187630612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348911 (A006015 n).toNat + A348911 n

end

end A348910.P1362299916187630612

namespace A348910

/-- `A348911(A006015(n))+A348911(n)` -/
def P1362299916187630612.Spec : Prop :=
  ∀ n, P1362299916187630612.a n = A348910 n

end A348910

/-! ## A348910.P12353318788851984923

`A318702(A003188(n))-A318703(n)`
-/

namespace A348910.P12353318788851984923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A003188 n).toNat - A318703 n

end

end A348910.P12353318788851984923

namespace A348910

/-- `A318702(A003188(n))-A318703(n)` -/
def P12353318788851984923.Spec : Prop :=
  ∀ n, P12353318788851984923.a n = A348910 n

end A348910

/-! ## A348910.P7101990237593188367

`A318702(A004468(n))-A318703(n)`
-/

namespace A348910.P7101990237593188367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A004468 n).toNat - A318703 n

end

end A348910.P7101990237593188367

namespace A348910

/-- `A318702(A004468(n))-A318703(n)` -/
def P7101990237593188367.Spec : Prop :=
  ∀ n, P7101990237593188367.a n = A348910 n

end A348910

/-! ## A348910.P10198245175284441132

`A318703(A006015(n))-A318703(n)`
-/

namespace A348910.P10198245175284441132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A006015 n).toNat - A318703 n

end

end A348910.P10198245175284441132

namespace A348910

/-- `A318703(A006015(n))-A318703(n)` -/
def P10198245175284441132.Spec : Prop :=
  ∀ n, P10198245175284441132.a n = A348910 n

end A348910

/-! ## A348910.P16789402805858417733

`A318703(A048647(n))-A318703(n)`
-/

namespace A348910.P16789402805858417733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A048647 n).toNat - A318703 n

end

end A348910.P16789402805858417733

namespace A348910

/-- `A318703(A048647(n))-A318703(n)` -/
def P16789402805858417733.Spec : Prop :=
  ∀ n, P16789402805858417733.a n = A348910 n

end A348910

/-! ## A348910.P2072409938418169504

`A348911(n)-A348911(A048647(n))`
-/

namespace A348910.P2072409938418169504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348911 n - A348911 (A048647 n).toNat

end

end A348910.P2072409938418169504

namespace A348910

/-- `A348911(n)-A348911(A048647(n))` -/
def P2072409938418169504.Spec : Prop :=
  ∀ n, P2072409938418169504.a n = A348910 n

end A348910

/-! ## A348910.P9061206253664768063

`A318702(A163241(n))-A318703(n)`
-/

namespace A348910.P9061206253664768063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A163241 n).toNat - A318703 n

end

end A348910.P9061206253664768063

namespace A348910

/-- `A318702(A163241(n))-A318703(n)` -/
def P9061206253664768063.Spec : Prop :=
  ∀ n, P9061206253664768063.a n = A348910 n

end A348910

/-! ## A348910.P2907082098712182698

`A318703(A003188(2*n))-A318703(n)`
-/

namespace A348910.P2907082098712182698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A003188 (2 * n)).toNat - A318703 n

end

end A348910.P2907082098712182698

namespace A348910

/-- `A318703(A003188(2*n))-A318703(n)` -/
def P2907082098712182698.Spec : Prop :=
  ∀ n, P2907082098712182698.a n = A348910 n

end A348910

/-! ## A348910.P8519627003645576023

`A318703(2*A163241(n))-A318703(n)`
-/

namespace A348910.P8519627003645576023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (2 * A163241 n).toNat - A318703 n

end

end A348910.P8519627003645576023

namespace A348910

/-- `A318703(2*A163241(n))-A318703(n)` -/
def P8519627003645576023.Spec : Prop :=
  ∀ n, P8519627003645576023.a n = A348910 n

end A348910

/-! ## A348910.P15620888633163397078

`A318703(2*A004468(n))-A318703(n)`
-/

namespace A348910.P15620888633163397078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (2 * A004468 n).toNat - A318703 n

end

end A348910.P15620888633163397078

namespace A348910

/-- `A318703(2*A004468(n))-A318703(n)` -/
def P15620888633163397078.Spec : Prop :=
  ∀ n, P15620888633163397078.a n = A348910 n

end A348910

/-!
# A348911: a(n) is the "w" part of f(n) = Sum_{k>=0, d_k>0} w^(d_k-1) * (-2)^k where Sum_{k>=0} d_k * 4^k is the base-4 representation of n and w = -1/2 + sqrt(-3)/2 is a primitive cube root of unity; sequence A348910 gives "real" parts.

The programs for A348911, the canonical program `A348911.P18375967865132133378` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348911 has offset 0).

The definition of A348911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348911.P18375967865132133378

`A348910(A057300(n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348911

/-- `A348910(A057300(n))` -/
def P18375967865132133378.Spec : Prop :=
  ∀ n, P18375967865132133378.a n = A348911 n

theorem P18375967865132133378.correct : P18375967865132133378.Spec := by
  intro n
  simp only [A348911]

end A348911

/-! ## A348911.P2460438212136558032

`-A348910(A006015(n))`
-/

namespace A348911.P2460438212136558032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A348910 (A006015 n).toNat

end

end A348911.P2460438212136558032

namespace A348911

/-- `-A348910(A006015(n))` -/
def P2460438212136558032.Spec : Prop :=
  ∀ n, P2460438212136558032.a n = A348911 n

end A348911

/-! ## A348911.P5234566540626781046

`A318702(A003188(n))-A318702(n)`
-/

namespace A348911.P5234566540626781046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A003188 n).toNat - A318702 n

end

end A348911.P5234566540626781046

namespace A348911

/-- `A318702(A003188(n))-A318702(n)` -/
def P5234566540626781046.Spec : Prop :=
  ∀ n, P5234566540626781046.a n = A348911 n

end A348911

/-! ## A348911.P1765023996595041211

`A318702(A004468(n))-A318702(n)`
-/

namespace A348911.P1765023996595041211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A004468 n).toNat - A318702 n

end

end A348911.P1765023996595041211

namespace A348911

/-- `A318702(A004468(n))-A318702(n)` -/
def P1765023996595041211.Spec : Prop :=
  ∀ n, P1765023996595041211.a n = A348911 n

end A348911

/-! ## A348911.P2762437790558286868

`A318702(A163241(n))-A318702(n)`
-/

namespace A348911.P2762437790558286868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A163241 n).toNat - A318702 n

end

end A348911.P2762437790558286868

namespace A348911

/-- `A318702(A163241(n))-A318702(n)` -/
def P2762437790558286868.Spec : Prop :=
  ∀ n, P2762437790558286868.a n = A348911 n

end A348911

/-! ## A348911.P6517714254032024275

`A318702(A163355(n))-A318702(n)`
-/

namespace A348911.P6517714254032024275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318702 (A163355 n).toNat - A318702 n

end

end A348911.P6517714254032024275

namespace A348911

/-- `A318702(A163355(n))-A318702(n)` -/
def P6517714254032024275.Spec : Prop :=
  ∀ n, P6517714254032024275.a n = A348911 n

end A348911

/-! ## A348911.P1716171458321940869

`A053985(A292372(n))-A053985(A292373(n))`
-/

namespace A348911.P1716171458321940869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053985 (A292372 n).toNat - A053985 (A292373 n).toNat

end

end A348911.P1716171458321940869

namespace A348911

/-- `A053985(A292372(n))-A053985(A292373(n))` -/
def P1716171458321940869.Spec : Prop :=
  ∀ n, P1716171458321940869.a n = A348911 n

end A348911

/-! ## A348911.P16989711464876312469

`A318703(A006015(n))-A318703(2*n)`
-/

namespace A348911.P16989711464876312469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A006015 n).toNat - A318703 (2 * n)

end

end A348911.P16989711464876312469

namespace A348911

/-- `A318703(A006015(n))-A318703(2*n)` -/
def P16989711464876312469.Spec : Prop :=
  ∀ n, P16989711464876312469.a n = A348911 n

end A348911

/-! ## A348911.P7914133823823833317

`A318703(A048647(n))-A318703(2*n)`
-/

namespace A348911.P7914133823823833317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A048647 n).toNat - A318703 (2 * n)

end

end A348911.P7914133823823833317

namespace A348911

/-- `A318703(A048647(n))-A318703(2*n)` -/
def P7914133823823833317.Spec : Prop :=
  ∀ n, P7914133823823833317.a n = A348911 n

end A348911

/-! ## A348911.P6154135775515025634

`A318703(A003188(2*n))-A318703(2*n)`
-/

namespace A348911.P6154135775515025634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318703 (A003188 (2 * n)).toNat - A318703 (2 * n)

end

end A348911.P6154135775515025634

namespace A348911

/-- `A318703(A003188(2*n))-A318703(2*n)` -/
def P6154135775515025634.Spec : Prop :=
  ∀ n, P6154135775515025634.a n = A348911 n

end A348911

/-!
# A348912: G.f. A(x) satisfies A(x) = (1 + 2 * x * A(x)^3) / (1 - x).

The programs for A348912, the canonical program `A348912.P15209021672746296022` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348912 has offset 0).

The definition of A348912 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348912.P15209021672746296022

`∑{#}[n, 2^#*C(n, #)*C(n+2*#+1, n)/(n+2*#+1)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A348912

/-- `∑{#}[n, 2^#*C(n, #)*C(n+2*#+1, n)/(n+2*#+1)]` -/
def P15209021672746296022.Spec : Prop :=
  ∀ n, P15209021672746296022.a n = (A348912 n : ℚ)

end A348912

/-!
# A348913: Number of N(0,1) variables needed for a 1/2 chance that their maximum exceeds the maximum of n N(1,1) variables.

The programs for A348913, there is no canonical definition to state claims against.
-/

/-! ## A348913.P4206053520525511657

`A225852(A308699(3*n+2))-A307513(n+1)`
-/

namespace A348913.P4206053520525511657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225852 (A308699 (3 * n + 2)).toNat - A307513 (n + 1)

end

end A348913.P4206053520525511657

/-! ## A348913.P2450582679101931341

`∑[A085423(A085459(n+1)²)]`
-/

namespace A348913.P2450582679101931341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085423 (A085459 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348913.P2450582679101931341

/-! ## A348913.P9061025058668674453

`∑[A061775(A317705(n+1)*A317719(2*n+1))]`
-/

namespace A348913.P9061025058668674453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (A317705 (n + 1) * A317719 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348913.P9061025058668674453

/-! ## A348913.P7232025407895995378

`A000196(∑[A001106(3*(n+1))])`
-/

namespace A348913.P7232025407895995378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A348913.P7232025407895995378

/-!
# A348915: a(n) = Sum_{d|n} d^(d mod 2).

The programs for A348915, the canonical program `A348915.P13373623292540873174` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348915 has offset 1).

The definition of A348915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348915.P13471986623422295234

`∑{d}[n+1, #^(#%2)]`
-/

namespace A348915.P13471986623422295234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ (d % 2)

end

end A348915.P13471986623422295234

namespace A348915

/-- `∑{d}[n+1, #^(#%2)]` -/
def P13471986623422295234.Spec : Prop :=
  ∀ n, (P13471986623422295234.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P13373623292540873174

`A000593(n+1)+A183063(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348915

/-- `A000593(n+1)+A183063(n+1)` -/
def P13373623292540873174.Spec : Prop :=
  ∀ n, P13373623292540873174.a n = A348915 (n + 1)

theorem P13373623292540873174.correct : P13373623292540873174.Spec := by
  intro n
  simp only [A348915, Nat.add_sub_cancel]

end A348915

/-! ## A348915.P18073091690286102356

`A065608(2*(n+1))-2*A065608(n+1)`
-/

namespace A348915.P18073091690286102356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065608 (2 * (n + 1)) - 2 * A065608 (n + 1)

end

end A348915.P18073091690286102356

namespace A348915

/-- `A065608(2*(n+1))-2*A065608(n+1)` -/
def P18073091690286102356.Spec : Prop :=
  ∀ n, P18073091690286102356.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P868567467164854689

`A000203(A000265(n+1))+A000005(A000265(n+1))*A007814(n+1)`
-/

namespace A348915.P868567467164854689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000265 (n + 1)).toNat + A000005 (A000265 (n + 1)).toNat * A007814 (n + 1)

end

end A348915.P868567467164854689

namespace A348915

/-- `A000203(A000265(n+1))+A000005(A000265(n+1))*A007814(n+1)` -/
def P868567467164854689.Spec : Prop :=
  ∀ n, P868567467164854689.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P10026937206829633813

`∑{d}[n+1, #^and(1, #)]`
-/

namespace A348915.P10026937206829633813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ Nat.land 1 d

end

end A348915.P10026937206829633813

namespace A348915

/-- `∑{d}[n+1, #^and(1, #)]` -/
def P10026937206829633813.Spec : Prop :=
  ∀ n, (P10026937206829633813.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P1436271618941002533

`∑{d}[n+1, gcd(#, or(1, #))]`
-/

namespace A348915.P1436271618941002533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.gcd d (Nat.lor 1 d)

end

end A348915.P1436271618941002533

namespace A348915

/-- `∑{d}[n+1, gcd(#, or(1, #))]` -/
def P1436271618941002533.Spec : Prop :=
  ∀ n, (P1436271618941002533.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P503739851849034920

`∑{d}[n+1, C(#, and(1, #))]`
-/

namespace A348915.P503739851849034920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose d (Nat.land 1 d)

end

end A348915.P503739851849034920

namespace A348915

/-- `∑{d}[n+1, C(#, and(1, #))]` -/
def P503739851849034920.Spec : Prop :=
  ∀ n, (P503739851849034920.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P4161674712519212095

`∑{d}[2*(n+1), xor(1, #)%#]`
-/

namespace A348915.P4161674712519212095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.xor 1 d % d

end

end A348915.P4161674712519212095

namespace A348915

/-- `∑{d}[2*(n+1), xor(1, #)%#]` -/
def P4161674712519212095.Spec : Prop :=
  ∀ n, (P4161674712519212095.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P11094666228460204961

`∑{d}[n+1, #^val(#²+1, 2)]`
-/

namespace A348915.P11094666228460204961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d ^ SequenceMachineLib.valuation (d ^ 2 + 1) 2

end

end A348915.P11094666228460204961

namespace A348915

/-- `∑{d}[n+1, #^val(#²+1, 2)]` -/
def P11094666228460204961.Spec : Prop :=
  ∀ n, (P11094666228460204961.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P2635018213273992818

`∑{d}[(n+1)/2^val(n+1, 2), val(n+1, 2)+#]`
-/

namespace A348915.P2635018213273992818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, (SequenceMachineLib.valuation (n + 1) 2 + d)

end

end A348915.P2635018213273992818

namespace A348915

/-- `∑{d}[(n+1)/2^val(n+1, 2), val(n+1, 2)+#]` -/
def P2635018213273992818.Spec : Prop :=
  ∀ n, (P2635018213273992818.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P6770891877168695774

`∑{d}[n+1, A093178(#)]`
-/

namespace A348915.P6770891877168695774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A093178 d

end

end A348915.P6770891877168695774

namespace A348915

/-- `∑{d}[n+1, A093178(#)]` -/
def P6770891877168695774.Spec : Prop :=
  ∀ n, P6770891877168695774.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P17473778153198036603

`∑{d}[n+1, abs(A009001(#))]`
-/

namespace A348915.P17473778153198036603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), |A009001 d|

end

end A348915.P17473778153198036603

namespace A348915

/-- `∑{d}[n+1, abs(A009001(#))]` -/
def P17473778153198036603.Spec : Prop :=
  ∀ n, P17473778153198036603.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P14513302909121461615

`A007503(n+1)-A349211(n+1)`
-/

namespace A348915.P14513302909121461615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - A349211 (n + 1)

end

end A348915.P14513302909121461615

namespace A348915

/-- `A007503(n+1)-A349211(n+1)` -/
def P14513302909121461615.Spec : Prop :=
  ∀ n, P14513302909121461615.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P2920608136928774460

`A349211(n+1)-A325940(n+1)`
-/

namespace A348915.P2920608136928774460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349211 (n + 1) - A325940 (n + 1)

end

end A348915.P2920608136928774460

namespace A348915

/-- `A349211(n+1)-A325940(n+1)` -/
def P2920608136928774460.Spec : Prop :=
  ∀ n, P2920608136928774460.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P13383987938485935049

`A349212(n+1)-A367870(n+1)`
-/

namespace A348915.P13383987938485935049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349212 (n + 1) - A367870 (n + 1)

end

end A348915.P13383987938485935049

namespace A348915

/-- `A349212(n+1)-A367870(n+1)` -/
def P13383987938485935049.Spec : Prop :=
  ∀ n, P13383987938485935049.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P15020017933725580304

`A355750(n+1)-2*A065608(n+1)`
-/

namespace A348915.P15020017933725580304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355750 (n + 1) - 2 * A065608 (n + 1)

end

end A348915.P15020017933725580304

namespace A348915

/-- `A355750(n+1)-2*A065608(n+1)` -/
def P15020017933725580304.Spec : Prop :=
  ∀ n, P15020017933725580304.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P17167373593940991236

`∑{d}[n+1, A033999(#-1)*A086799((n+1)/#)]`
-/

namespace A348915.P17167373593940991236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A033999 (d - 1) * A086799 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348915.P17167373593940991236

namespace A348915

/-- `∑{d}[n+1, A033999(#-1)*A086799((n+1)/#)]` -/
def P17167373593940991236.Spec : Prop :=
  ∀ n, P17167373593940991236.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P6624211161276923235

`∑{d}[n+1, A059841(#-1)*A119674((n+1)/#)]`
-/

namespace A348915.P6624211161276923235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059841 (d - 1) * A119674 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348915.P6624211161276923235

namespace A348915

/-- `∑{d}[n+1, A059841(#-1)*A119674((n+1)/#)]` -/
def P6624211161276923235.Spec : Prop :=
  ∀ n, P6624211161276923235.a n = A348915 (n + 1)

end A348915

/-! ## A348915.P6227125012828356549

`∑{d}[n+1, (#+1)%2]+gcd(A000203(2*(n+1)), A000203(n+1))`
-/

namespace A348915.P6227125012828356549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d + 1) % 2 + Int.gcd (A000203 (2 * (n + 1))) (A000203 (n + 1))

end

end A348915.P6227125012828356549

namespace A348915

/-- `∑{d}[n+1, (#+1)%2]+gcd(A000203(2*(n+1)), A000203(n+1))` -/
def P6227125012828356549.Spec : Prop :=
  ∀ n, (P6227125012828356549.a n : ℤ) = A348915 (n + 1)

end A348915

/-! ## A348915.P8351817137796907064

`A000005(n+1)+A000593(n+1)-A001227(n+1)`
-/

namespace A348915.P8351817137796907064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A000593 (n + 1) - A001227 (n + 1))

end

end A348915.P8351817137796907064

namespace A348915

/-- `A000005(n+1)+A000593(n+1)-A001227(n+1)` -/
def P8351817137796907064.Spec : Prop :=
  ∀ n, P8351817137796907064.a n = A348915 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8351817137796907064.correct : P8351817137796907064.Spec := by
  intro n
  simp only [A348915, Nat.add_sub_cancel, A348915.P8351817137796907064.a, A348915.P13373623292540873174.a, A000005, A000005.P16091521709108585461.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A183063, A183063.P14549643650991336837.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A062011, A062011.P17525320077853469406.a, A099777, A099777.P11792433152824821401.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348915

/-!
# A348919: Sum of the middle parts of the partitions of k into 3 parts for all 0 <= k <= n.

The programs for A348919, the canonical program `A348919.P15748435081907843832` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348919 has offset 0).

The definition of A348919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348919.P15748435081907843832

`ogf((x^3+x^4+x^5+x^6+x^7)/(1-x-2x^2+3x^4+3x^5-3x^6-3x^7+2x^9+x^10-x^11))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A348919

/-- `ogf((x^3+x^4+x^5+x^6+x^7)/(1-x-2x^2+3x^4+3x^5-3x^6-3x^7+2x^9+x^10-x^11))` -/
def P15748435081907843832.Spec : Prop :=
  ∀ n, P15748435081907843832.a n = A348919 n

theorem P15748435081907843832.correct : P15748435081907843832.Spec := by
  intro n
  simp only [A348919]

end A348919

/-! ## A348919.P10211732213500185262

`A308266(n)+a(n-1)` with `a(0)=0`
-/

namespace A348919.P10211732213500185262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A308266 n + a (n - 1)

end

end A348919.P10211732213500185262

namespace A348919

/-- `A308266(n)+a(n-1)` -/
def P10211732213500185262.Spec : Prop :=
  ∀ n, P10211732213500185262.a n = A348919 n

end A348919

/-! ## A348919.P7617738303445365086

`∑[A308266(abs(1-n)+1)]`
-/

namespace A348919.P7617738303445365086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308266 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348919.P7617738303445365086

namespace A348919

/-- `∑[A308266(abs(1-n)+1)]` -/
def P7617738303445365086.Spec : Prop :=
  ∀ n, P7617738303445365086.a n = A348919 n

end A348919

/-! ## A348919.P5239880573672769336

`∑[A309688(n)+A309690(n)]`
-/

namespace A348919.P5239880573672769336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309688 n + A309690 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348919.P5239880573672769336

namespace A348919

/-- `∑[A309688(n)+A309690(n)]` -/
def P5239880573672769336.Spec : Prop :=
  ∀ n, P5239880573672769336.a n = A348919 n

end A348919

/-! ## A348919.P2140257921322119879

`∑[A308266(n+1)]-A308266(n+1)`
-/

namespace A348919.P2140257921322119879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A308266 (n + 1)

end

end A348919.P2140257921322119879

namespace A348919

/-- `∑[A308266(n+1)]-A308266(n+1)` -/
def P2140257921322119879.Spec : Prop :=
  ∀ n, P2140257921322119879.a n = A348919 n

end A348919

/-! ## A348919.P6972471451399268287

`∑[A309690(2*n)/4]`
-/

namespace A348919.P6972471451399268287
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A309690 (2 * n) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348919.P6972471451399268287

namespace A348919

/-- `∑[A309690(2*n)/4]` -/
def P6972471451399268287.Spec : Prop :=
  ∀ n, P6972471451399268287.a n = (A348919 n : ℚ)

end A348919

/-!
# A348922: Numbers that are both infinitary and noninfinitary harmonic numbers.

The programs for A348922, there is no canonical definition to state claims against.
-/

/-! ## A348922.P13097893369876160822

`∩[A348918(2*(n+2)), A063947(n+1)]`
-/

namespace A348922.P13097893369876160822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348918 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063947 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348922.P13097893369876160822

/-!
# A348924: Paschal full moon dates expressed as days after March 21 (Gregorian calendar).

The programs for A348924, the canonical program `A348924.P13337164331824819485` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348924 has offset 0).

The definition of A348924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348924.P13337164331824819485

`A267537(n²)*A349710(n)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A348924

/-- `A267537(n²)*A349710(n)` -/
def P13337164331824819485.Spec : Prop :=
  ∀ n, P13337164331824819485.a n = A348924 n

theorem P13337164331824819485.correct : P13337164331824819485.Spec := by
  intro n
  simp only [A348924]

end A348924

/-! ## A348924.P718207864084926880

`A349710(n)+A000122(A006450(2*(n+1)))`
-/

namespace A348924.P718207864084926880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A000122 (A006450 (2 * (n + 1))).toNat

end

end A348924.P718207864084926880

namespace A348924

/-- `A349710(n)+A000122(A006450(2*(n+1)))` -/
def P718207864084926880.Spec : Prop :=
  ∀ n, P718207864084926880.a n = A348924 n

end A348924

/-! ## A348924.P7308797915365286123

`A349710(n)+A000122(A142717(n+1))`
-/

namespace A348924.P7308797915365286123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A000122 (A142717 (n + 1)).toNat

end

end A348924.P7308797915365286123

namespace A348924

/-- `A349710(n)+A000122(A142717(n+1))` -/
def P7308797915365286123.Spec : Prop :=
  ∀ n, P7308797915365286123.a n = A348924 n

end A348924

/-! ## A348924.P5827471310806947310

`A349710(n)+A323365(A112796(n+1))`
-/

namespace A348924.P5827471310806947310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A323365 (A112796 (n + 1)).toNat

end

end A348924.P5827471310806947310

namespace A348924

/-- `A349710(n)+A323365(A112796(n+1))` -/
def P5827471310806947310.Spec : Prop :=
  ∀ n, P5827471310806947310.a n = A348924 n

end A348924

/-! ## A348924.P5783615831685024829

`A349710(n)+A000122(A239416(3*n+4))`
-/

namespace A348924.P5783615831685024829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A000122 (A239416 (3 * n + 4)).toNat

end

end A348924.P5783615831685024829

namespace A348924

/-- `A349710(n)+A000122(A239416(3*n+4))` -/
def P5783615831685024829.Spec : Prop :=
  ∀ n, P5783615831685024829.a n = A348924 n

end A348924

/-! ## A348924.P8043964380415748155

`A347463(A006512(3*n+1))*A349710(n)`
-/

namespace A348924.P8043964380415748155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347463 (A006512 (3 * n + 1)).toNat * A349710 n

end

end A348924.P8043964380415748155

namespace A348924

/-- `A347463(A006512(3*n+1))*A349710(n)` -/
def P8043964380415748155.Spec : Prop :=
  ∀ n, P8043964380415748155.a n = A348924 n

end A348924

/-! ## A348924.P14037787158899082645

`A091602(A112352(n+1))*A349710(n)`
-/

namespace A348924.P14037787158899082645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091602 (A112352 (n + 1)).toNat * A349710 n

end

end A348924.P14037787158899082645

namespace A348924

/-- `A091602(A112352(n+1))*A349710(n)` -/
def P14037787158899082645.Spec : Prop :=
  ∀ n, P14037787158899082645.a n = A348924 n

end A348924

/-! ## A348924.P5201203238937627630

`A369869(A054807(3*n+5))+A349710(n)`
-/

namespace A348924.P5201203238937627630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369869 (A054807 (3 * n + 5)).toNat + A349710 n

end

end A348924.P5201203238937627630

namespace A348924

/-- `A369869(A054807(3*n+5))+A349710(n)` -/
def P5201203238937627630.Spec : Prop :=
  ∀ n, P5201203238937627630.a n = A348924 n

end A348924

/-! ## A348924.P15750004697682198175

`A349710(n)+A335453(A129761(n))`
-/

namespace A348924.P15750004697682198175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A335453 (A129761 n).toNat

end

end A348924.P15750004697682198175

namespace A348924

/-- `A349710(n)+A335453(A129761(n))` -/
def P15750004697682198175.Spec : Prop :=
  ∀ n, P15750004697682198175.a n = A348924 n

end A348924

/-! ## A348924.P9813380363180489312

`A349710(n)+A335453(A335450(n+1))`
-/

namespace A348924.P9813380363180489312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349710 n + A335453 (A335450 (n + 1)).toNat

end

end A348924.P9813380363180489312

namespace A348924

/-- `A349710(n)+A335453(A335450(n+1))` -/
def P9813380363180489312.Spec : Prop :=
  ∀ n, P9813380363180489312.a n = A348924 n

end A348924

/-!
# A348925: Number of 4-sided prudent polygons of area n.

The programs for A348925, there is no canonical definition to state claims against.
-/

/-! ## A348925.P17999790103888492606

`∑[8*A326536(A066982(n+1))]`
-/

namespace A348925.P17999790103888492606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A326536 (A066982 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348925.P17999790103888492606

/-! ## A348925.P5231843731905088410

`8*(A232481(3*n+1)+A005117(n+1))`
-/

namespace A348925.P5231843731905088410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A232481 (3 * n + 1) + A005117 (n + 1))

end

end A348925.P5231843731905088410

/-!
# A348927: a(n) is the smallest prime followed by n prime gaps in arithmetic progression with a common difference of 2.

The programs for A348927, there is no canonical definition to state claims against.
-/

/-! ## A348927.P10395757940958413704

`A094749(∑[char[1]+n]+1+n)`
-/

namespace A348927.P10395757940958413704
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094749 (∑ j ∈ Finset.range (n + 1), f1 j + 1 + n)

end

end A348927.P10395757940958413704

/-! ## A348927.P12789466844718981225

`A349642(n+1)+A164597(A029494(n+1))`
-/

namespace A348927.P12789466844718981225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349642 (n + 1) + A164597 (A029494 (n + 1)).toNat

end

end A348927.P12789466844718981225

/-!
# A348928: a(n) = gcd(n, A003958(n)), where A003958 is multiplicative with a(p^e) = (p-1)^e.

The programs for A348928, the canonical program `A348928.P1977074338902689538` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348928 has offset 1).

The definition of A348928 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348928.P1977074338902689538

`gcd(n+1, A003958(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348928

/-- `gcd(n+1, A003958(n+1))` -/
def P1977074338902689538.Spec : Prop :=
  ∀ n, (P1977074338902689538.a n : ℤ) = A348928 (n + 1)

theorem P1977074338902689538.correct : P1977074338902689538.Spec := by
  intro n
  simp only [A348928, Nat.add_sub_cancel]

end A348928

/-! ## A348928.P7426261875183929629

`gcd(n+1, A322582(n+1))`
-/

namespace A348928.P7426261875183929629
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A322582 (n + 1))

end

end A348928.P7426261875183929629

namespace A348928

/-- `gcd(n+1, A322582(n+1))` -/
def P7426261875183929629.Spec : Prop :=
  ∀ n, (P7426261875183929629.a n : ℤ) = A348928 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7426261875183929629.correct : P7426261875183929629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348928] [A348928.P7426261875183929629.a, A348928.P1977074338902689538.a] [A003958, A003958.P196685604458257440.a, A322582, A322582.P8560399753878851377.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a]

end A348928

/-! ## A348928.P14801212477185723252

`gcd(1+n, A125131(n+1))`
-/

namespace A348928.P14801212477185723252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A125131 (n + 1))

end

end A348928.P14801212477185723252

namespace A348928

/-- `gcd(1+n, A125131(n+1))` -/
def P14801212477185723252.Spec : Prop :=
  ∀ n, (P14801212477185723252.a n : ℤ) = A348928 (n + 1)

end A348928

/-! ## A348928.P3344416212075315876

`sqrt(gcd((n+1)², A167343(n+1)))`
-/

namespace A348928.P3344416212075315876
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.gcd ((n + 1) ^ 2 : ℤ) (A167343 (n + 1)) : ℝ)

end

end A348928.P3344416212075315876

namespace A348928

/-- `sqrt(gcd((n+1)², A167343(n+1)))` -/
def P3344416212075315876.Spec : Prop :=
  ∀ n, P3344416212075315876.a n = (A348928 (n + 1) : ℝ)

end A348928

/-! ## A348928.P8723044636876282171

`gcd(A003958(n+1), A131738(n))`
-/

namespace A348928.P8723044636876282171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003958 (n + 1)) (A131738 n)

end

end A348928.P8723044636876282171

namespace A348928

/-- `gcd(A003958(n+1), A131738(n))` -/
def P8723044636876282171.Spec : Prop :=
  ∀ n, (P8723044636876282171.a n : ℤ) = A348928 (n + 1)

end A348928

/-! ## A348928.P605849613382781288

`gcd(A125131(n+1), A153152(n))`
-/

namespace A348928.P605849613382781288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A125131 (n + 1)) (A153152 n)

end

end A348928.P605849613382781288

namespace A348928

/-- `gcd(A125131(n+1), A153152(n))` -/
def P605849613382781288.Spec : Prop :=
  ∀ n, (P605849613382781288.a n : ℤ) = A348928 (n + 1)

end A348928

/-! ## A348928.P2733653085016009388

`gcd(A075828(n+1), A340082(n+1))`
-/

namespace A348928.P2733653085016009388
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A075828 (n + 1)) (A340082 (n + 1))

end

end A348928.P2733653085016009388

namespace A348928

/-- `gcd(A075828(n+1), A340082(n+1))` -/
def P2733653085016009388.Spec : Prop :=
  ∀ n, (P2733653085016009388.a n : ℤ) = A348928 (n + 1)

end A348928

/-! ## A348928.P15251698345709644173

`A109004(A003958(n+1)+∑[n+1])`
-/

namespace A348928.P15251698345709644173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109004 (A003958 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A348928.P15251698345709644173

namespace A348928

/-- `A109004(A003958(n+1)+∑[n+1])` -/
def P15251698345709644173.Spec : Prop :=
  ∀ n, P15251698345709644173.a n = A348928 (n + 1)

end A348928

/-! ## A348928.P15377695970044831453

`gcd(A131209(n), A345046(n+1))`
-/

namespace A348928.P15377695970044831453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131209 n) (A345046 (n + 1))

end

end A348928.P15377695970044831453

namespace A348928

/-- `gcd(A131209(n), A345046(n+1))` -/
def P15377695970044831453.Spec : Prop :=
  ∀ n, (P15377695970044831453.a n : ℤ) = A348928 (n + 1)

end A348928

/-!
# A348929: a(n) = gcd(n, A003959(n)), where A003959 is multiplicative with a(p^e) = (p+1)^e.

The programs for A348929, the canonical program `A348929.P10911149095243660924` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348929 has offset 1).

The definition of A348929 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348929.P10911149095243660924

`gcd(n+1, A003959(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348929

/-- `gcd(n+1, A003959(n+1))` -/
def P10911149095243660924.Spec : Prop :=
  ∀ n, (P10911149095243660924.a n : ℤ) = A348929 (n + 1)

theorem P10911149095243660924.correct : P10911149095243660924.Spec := by
  intro n
  simp only [A348929, Nat.add_sub_cancel]

end A348929

/-! ## A348929.P10459997814117154775

`gcd(n+1, A348507(n+1))`
-/

namespace A348929.P10459997814117154775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A348507 (n + 1))

end

end A348929.P10459997814117154775

namespace A348929

/-- `gcd(n+1, A348507(n+1))` -/
def P10459997814117154775.Spec : Prop :=
  ∀ n, (P10459997814117154775.a n : ℤ) = A348929 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10459997814117154775.correct : P10459997814117154775.Spec := by
  sequence_tactic Tactics.window7_closers_references [A348929] [A348929.P10459997814117154775.a, A348929.P10911149095243660924.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A348929

/-! ## A348929.P2305848467656408047

`sqrt(gcd((n+1)², A167349(n+1)))`
-/

namespace A348929.P2305848467656408047
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.gcd ((n + 1) ^ 2 : ℤ) (A167349 (n + 1)) : ℝ)

end

end A348929.P2305848467656408047

namespace A348929

/-- `sqrt(gcd((n+1)², A167349(n+1)))` -/
def P2305848467656408047.Spec : Prop :=
  ∀ n, P2305848467656408047.a n = (A348929 (n + 1) : ℝ)

end A348929

/-! ## A348929.P14630265293983605113

`gcd(A087156(n+1), A348508(n+1))`
-/

namespace A348929.P14630265293983605113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A087156 (n + 1)) (A348508 (n + 1))

end

end A348929.P14630265293983605113

namespace A348929

/-- `gcd(A087156(n+1), A348508(n+1))` -/
def P14630265293983605113.Spec : Prop :=
  ∀ n, (P14630265293983605113.a n : ℤ) = A348929 (n + 1)

end A348929

/-! ## A348929.P6537379639693632382

`gcd(xor(n, -1), A064478(n+1))`
-/

namespace A348929.P6537379639693632382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.xor (n : ℤ) (-1)) (A064478 (n + 1))

end

end A348929.P6537379639693632382

namespace A348929

/-- `gcd(xor(n, -1), A064478(n+1))` -/
def P6537379639693632382.Spec : Prop :=
  ∀ n, (P6537379639693632382.a n : ℤ) = A348929 (n + 1)

end A348929

/-! ## A348929.P451360193898932717

`gcd(ϕ²-(ϕ-n), A064478(ϕ²-(ϕ-n)))`
-/

namespace A348929.P451360193898932717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))) (A064478 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat)

end

end A348929.P451360193898932717

namespace A348929

/-- `gcd(ϕ²-(ϕ-n), A064478(ϕ²-(ϕ-n)))` -/
def P451360193898932717.Spec : Prop :=
  ∀ n, (P451360193898932717.a n : ℤ) = A348929 (n + 1)

end A348929

/-! ## A348929.P13900634026432418440

`A348039((n+1)*∏{p}[n+1, #])`
-/

namespace A348929.P13900634026432418440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348039 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p))

end

end A348929.P13900634026432418440

namespace A348929

/-- `A348039((n+1)*∏{p}[n+1, #])` -/
def P13900634026432418440.Spec : Prop :=
  ∀ n, P13900634026432418440.a n = A348929 (n + 1)

end A348929

/-! ## A348929.P1979593640201668630

`A003557(A348036((n+1)*A007947(n+1)))`
-/

namespace A348929.P1979593640201668630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A348036 ((n + 1 : ℤ) * A007947 (n + 1)).toNat).toNat

end

end A348929.P1979593640201668630

namespace A348929

/-- `A003557(A348036((n+1)*A007947(n+1)))` -/
def P1979593640201668630.Spec : Prop :=
  ∀ n, P1979593640201668630.a n = A348929 (n + 1)

end A348929

/-! ## A348929.P7447943057961835846

`gcd(A131209(n), A348508(n+1))`
-/

namespace A348929.P7447943057961835846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131209 n) (A348508 (n + 1))

end

end A348929.P7447943057961835846

namespace A348929

/-- `gcd(A131209(n), A348508(n+1))` -/
def P7447943057961835846.Spec : Prop :=
  ∀ n, (P7447943057961835846.a n : ℤ) = A348929 (n + 1)

end A348929

/-!
# A348930: a(n) = A038502(sigma(n)), where A038502 is fully multiplicative with a(3) = 1, and a(p) = p for any other prime p.

The programs for A348930, the canonical program `A348930.P8572798974817480864` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348930 has offset 1).

The definition of A348930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348930.P8572798974817480864

`A038502(A000203(n+1))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A348930

/-- `A038502(A000203(n+1))` -/
def P8572798974817480864.Spec : Prop :=
  ∀ n, P8572798974817480864.a n = A348930 (n + 1)

theorem P8572798974817480864.correct : P8572798974817480864.Spec := by
  intro n
  simp only [A348930, Nat.add_sub_cancel]

end A348930

/-! ## A348930.P7767834011832428355

`∑{d}[n+1, #]/3^val(∑{d}[n+1, #], 3)`
-/

namespace A348930.P7767834011832428355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (3 ^ SequenceMachineLib.valuation (∑ d ∈ Nat.divisors (f2 n), d) 3 : ℚ)

end

end A348930.P7767834011832428355

namespace A348930

/-- `∑{d}[n+1, #]/3^val(∑{d}[n+1, #], 3)` -/
def P7767834011832428355.Spec : Prop :=
  ∀ n, P7767834011832428355.a n = (A348930 (n + 1) : ℚ)

end A348930

/-! ## A348930.P2291585273995710469

`∑{d}[n+1, #/A379473(n+1)]`
-/

namespace A348930.P2291585273995710469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / (A379473 (n + 1) : ℚ)

end

end A348930.P2291585273995710469

namespace A348930

/-- `∑{d}[n+1, #/A379473(n+1)]` -/
def P2291585273995710469.Spec : Prop :=
  ∀ n, P2291585273995710469.a n = (A348930 (n + 1) : ℚ)

end A348930

/-! ## A348930.P13744510776749015673

`A082903(n+1)*A336457(n+1)`
-/

namespace A348930.P13744510776749015673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082903 (n + 1) * A336457 (n + 1)

end

end A348930.P13744510776749015673

namespace A348930

/-- `A082903(n+1)*A336457(n+1)` -/
def P13744510776749015673.Spec : Prop :=
  ∀ n, P13744510776749015673.a n = A348930 (n + 1)

end A348930

/-! ## A348930.P14380428359632889404

`A000203(n+1)/A379473(n+1)`
-/

namespace A348930.P14380428359632889404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A379473 (n + 1) : ℚ)

end

end A348930.P14380428359632889404

namespace A348930

/-- `A000203(n+1)/A379473(n+1)` -/
def P14380428359632889404.Spec : Prop :=
  ∀ n, P14380428359632889404.a n = (A348930 (n + 1) : ℚ)

end A348930

/-! ## A348930.P12968909070883107495

`A038502(∑{d}[n+1, #])`
-/

namespace A348930.P12968909070883107495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A348930.P12968909070883107495

namespace A348930

/-- `A038502(∑{d}[n+1, #])` -/
def P12968909070883107495.Spec : Prop :=
  ∀ n, P12968909070883107495.a n = A348930 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12968909070883107495.correct : P12968909070883107495.Spec := by
  sequence_tactic Tactics.offset_window_closers [A348930] [A348930.P12968909070883107495.f1, A348930.P12968909070883107495.a, A348930.P8572798974817480864.a] []

end A348930

/-! ## A348930.P11427810106053820785

`∑{d}[n+1, #]/A038500(∑{d}[n+1, #])`
-/

namespace A348930.P11427810106053820785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A038500 (∑ d ∈ Nat.divisors (f2 n), d) : ℚ)

end

end A348930.P11427810106053820785

namespace A348930

/-- `∑{d}[n+1, #]/A038500(∑{d}[n+1, #])` -/
def P11427810106053820785.Spec : Prop :=
  ∀ n, P11427810106053820785.a n = (A348930 (n + 1) : ℚ)

end A348930

/-!
# A348931: Numbers k congruent to 1 or 5 mod 6, for which A348930(k) < k.

The programs for A348931, the canonical program `A348931.P4884177580303367857` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348931 has offset 1).

The definition of A348931 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2969 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348931.P4884177580303367857

`∩[or(1, 3*n+1), A087943(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348931

/-- `∩[or(1, 3*n+1), A087943(n+1)]` -/
def P4884177580303367857.Spec : Prop :=
  ∀ n, (P4884177580303367857.a n : ℤ) = A348931 (n + 1)

theorem P4884177580303367857.correct : P4884177580303367857.Spec := by
  intro n
  simp only [A348931, Nat.add_sub_cancel]

end A348931

/-! ## A348931.P11837123866998025620

`filter[A087943(n+1), A354354(#)]`
-/

namespace A348931.P11837123866998025620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087943 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A348931.P11837123866998025620

namespace A348931

/-- `filter[A087943(n+1), A354354(#)]` -/
def P11837123866998025620.Spec : Prop :=
  ∀ n, P11837123866998025620.a n = A348931 (n + 1)

end A348931

/-! ## A348931.P16983162428881943159

`∩[A007310(n+1), A087943(n+1)]`
-/

namespace A348931.P16983162428881943159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348931.P16983162428881943159

namespace A348931

/-- `∩[A007310(n+1), A087943(n+1)]` -/
def P16983162428881943159.Spec : Prop :=
  ∀ n, (P16983162428881943159.a n : ℤ) = A348931 (n + 1)

end A348931

/-! ## A348931.P5144477384471859955

`∩[A087349(3*n+2), A087943(n+1)]`
-/

namespace A348931.P5144477384471859955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087349 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348931.P5144477384471859955

namespace A348931

/-- `∩[A087349(3*n+2), A087943(n+1)]` -/
def P5144477384471859955.Spec : Prop :=
  ∀ n, (P5144477384471859955.a n : ℤ) = A348931 (n + 1)

end A348931

/-! ## A348931.P4710928055086352836

`eq[lcm(9, A229616(n)), A008653(n)]`
-/

namespace A348931.P4710928055086352836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 9 (A229616 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A348931.P4710928055086352836

namespace A348931

/-- `eq[lcm(9, A229616(n)), A008653(n)]` -/
def P4710928055086352836.Spec : Prop :=
  ∀ n, (P4710928055086352836.a n : ℤ) = A348931 (n + 1)

end A348931

/-! ## A348931.P2371706209045587097

`lt[A220129(n)+A236924(n)%3, 2]`
-/

namespace A348931.P2371706209045587097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220129 n + Int.tmod (A236924 n) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A348931.P2371706209045587097

namespace A348931

/-- `lt[A220129(n)+A236924(n)%3, 2]` -/
def P2371706209045587097.Spec : Prop :=
  ∀ n, (P2371706209045587097.a n : ℤ) = A348931 (n + 1)

end A348931

/-!
# A348932: Numbers k congruent to 1 or 5 mod 6, for which A348930(k) > k.

The programs for A348932, the canonical program `A348932.P13456134595112295803` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348932 has offset 1).

The definition of A348932 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348932.P13456134595112295803

`filter[2*n+3, A070563(#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348932

/-- `filter[2*n+3, A070563(#)]` -/
def P13456134595112295803.Spec : Prop :=
  ∀ n, (P13456134595112295803.a n : ℤ) = A348932 (n + 1)

theorem P13456134595112295803.correct : P13456134595112295803.Spec := by
  intro n
  simp only [A348932, Nat.add_sub_cancel]

end A348932

/-! ## A348932.P4698845813921523052

`∩[1+2*n, A374135(n+2)]`
-/

namespace A348932.P4698845813921523052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348932.P4698845813921523052

namespace A348932

/-- `∩[1+2*n, A374135(n+2)]` -/
def P4698845813921523052.Spec : Prop :=
  ∀ n, (P4698845813921523052.a n : ℤ) = A348932 (n + 1)

end A348932

/-! ## A348932.P9936769641223711181

`filter[A260682(n+2), A353815(#)]`
-/

namespace A348932.P9936769641223711181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260682 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353815 (f1 j).toNat = 1) n)

end

end A348932.P9936769641223711181

namespace A348932

/-- `filter[A260682(n+2), A353815(#)]` -/
def P9936769641223711181.Spec : Prop :=
  ∀ n, P9936769641223711181.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P447195696545437954

`filter[A374135(n+2), A355450(#)]`
-/

namespace A348932.P447195696545437954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355450 (f1 j).toNat = 1) n)

end

end A348932.P447195696545437954

namespace A348932

/-- `filter[A374135(n+2), A355450(#)]` -/
def P447195696545437954.Spec : Prop :=
  ∀ n, P447195696545437954.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P12694992087566426394

`filter[A374135(n+2), A359374(#)]`
-/

namespace A348932.P12694992087566426394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359374 (f1 j).toNat = 1) n)

end

end A348932.P12694992087566426394

namespace A348932

/-- `filter[A374135(n+2), A359374(#)]` -/
def P12694992087566426394.Spec : Prop :=
  ∀ n, P12694992087566426394.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P4474808477544232252

`filter[A374135(n+2), A359832(#)]`
-/

namespace A348932.P4474808477544232252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359832 (f1 j).toNat = 1) n)

end

end A348932.P4474808477544232252

namespace A348932

/-- `filter[A374135(n+2), A359832(#)]` -/
def P4474808477544232252.Spec : Prop :=
  ∀ n, P4474808477544232252.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P8719841643270345304

`filter[A374135(n+2), A373156(#)]`
-/

namespace A348932.P8719841643270345304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373156 (f1 j).toNat = 1) n)

end

end A348932.P8719841643270345304

namespace A348932

/-- `filter[A374135(n+2), A373156(#)]` -/
def P8719841643270345304.Spec : Prop :=
  ∀ n, P8719841643270345304.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P2224668569643590923

`filter[A374135(n+2), A039982(#)]`
-/

namespace A348932.P2224668569643590923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A348932.P2224668569643590923

namespace A348932

/-- `filter[A374135(n+2), A039982(#)]` -/
def P2224668569643590923.Spec : Prop :=
  ∀ n, P2224668569643590923.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P5419090618687940199

`filter[A374135(n+2), A093719(#)]`
-/

namespace A348932.P5419090618687940199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A348932.P5419090618687940199

namespace A348932

/-- `filter[A374135(n+2), A093719(#)]` -/
def P5419090618687940199.Spec : Prop :=
  ∀ n, P5419090618687940199.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P11733850673277760089

`filter[A374135(n+2), A098725(#)]`
-/

namespace A348932.P11733850673277760089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A348932.P11733850673277760089

namespace A348932

/-- `filter[A374135(n+2), A098725(#)]` -/
def P11733850673277760089.Spec : Prop :=
  ∀ n, P11733850673277760089.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P13049785799062515309

`filter[A374135(n+2), A166486(#)]`
-/

namespace A348932.P13049785799062515309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A166486 (f1 j).toNat = 1) n)

end

end A348932.P13049785799062515309

namespace A348932

/-- `filter[A374135(n+2), A166486(#)]` -/
def P13049785799062515309.Spec : Prop :=
  ∀ n, P13049785799062515309.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P3067046519500861581

`filter[A374135(n+2), A320106(#)]`
-/

namespace A348932.P3067046519500861581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320106 (f1 j).toNat = 1) n)

end

end A348932.P3067046519500861581

namespace A348932

/-- `filter[A374135(n+2), A320106(#)]` -/
def P3067046519500861581.Spec : Prop :=
  ∀ n, P3067046519500861581.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P6178985512195899511

`filter[A374135(n+2), A354354(#)]`
-/

namespace A348932.P6178985512195899511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A348932.P6178985512195899511

namespace A348932

/-- `filter[A374135(n+2), A354354(#)]` -/
def P6178985512195899511.Spec : Prop :=
  ∀ n, P6178985512195899511.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P12260321923833776684

`filter[A271114(n), A353815(#)]`
-/

namespace A348932.P12260321923833776684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271114 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353815 (f1 j).toNat = 1) n)

end

end A348932.P12260321923833776684

namespace A348932

/-- `filter[A271114(n), A353815(#)]` -/
def P12260321923833776684.Spec : Prop :=
  ∀ n, P12260321923833776684.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P13765456284873756444

`filter[A016921(n+1), A353815(#)]`
-/

namespace A348932.P13765456284873756444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353815 (f1 j).toNat = 1) n)

end

end A348932.P13765456284873756444

namespace A348932

/-- `filter[A016921(n+1), A353815(#)]` -/
def P13765456284873756444.Spec : Prop :=
  ∀ n, P13765456284873756444.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P18137229267646003647

`∩[A374135(n+1), A271114(n)]`
-/

namespace A348932.P18137229267646003647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374135 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271114 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348932.P18137229267646003647

namespace A348932

/-- `∩[A374135(n+1), A271114(n)]` -/
def P18137229267646003647.Spec : Prop :=
  ∀ n, (P18137229267646003647.a n : ℤ) = A348932 (n + 1)

end A348932

/-! ## A348932.P1113092792981444158

`∩[A271114(n), A329963(n+1)]`
-/

namespace A348932.P1113092792981444158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271114 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348932.P1113092792981444158

namespace A348932

/-- `∩[A271114(n), A329963(n+1)]` -/
def P1113092792981444158.Spec : Prop :=
  ∀ n, (P1113092792981444158.a n : ℤ) = A348932 (n + 1)

end A348932

/-! ## A348932.P9132182860536296132

`filter[A146308(n), A353815(#)]`
-/

namespace A348932.P9132182860536296132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353815 (f1 j).toNat = 1) n)

end

end A348932.P9132182860536296132

namespace A348932

/-- `filter[A146308(n), A353815(#)]` -/
def P9132182860536296132.Spec : Prop :=
  ∀ n, P9132182860536296132.a n = A348932 (n + 1)

end A348932

/-! ## A348932.P18199114812103266907

`filter[A164869(2*n+1), A374053(#)]`
-/

namespace A348932.P18199114812103266907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164869 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374053 (f1 j).toNat = 1) n)

end

end A348932.P18199114812103266907

namespace A348932

/-- `filter[A164869(2*n+1), A374053(#)]` -/
def P18199114812103266907.Spec : Prop :=
  ∀ n, P18199114812103266907.a n = A348932 (n + 1)

end A348932

/-!
# A348933: Numbers k congruent to 1 or 5 mod 6, for which A348930(k^2) < k^2.

The programs for A348933, the canonical program `A348933.P13259023024269002684` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348933 has offset 1).

The definition of A348933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3517 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348933.P5541876275296306173

`filter[A072864(1+n), A354354(#)]`
-/

namespace A348933.P5541876275296306173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072864 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354354 (f1 j).toNat = 1) n)

end

end A348933.P5541876275296306173

namespace A348933

/-- `filter[A072864(1+n), A354354(#)]` -/
def P5541876275296306173.Spec : Prop :=
  ∀ n, P5541876275296306173.a n = A348933 (n + 1)

end A348933

/-! ## A348933.P13259023024269002684

`∩[A007310(n+1), A072864(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348933

/-- `∩[A007310(n+1), A072864(n+1)]` -/
def P13259023024269002684.Spec : Prop :=
  ∀ n, (P13259023024269002684.a n : ℤ) = A348933 (n + 1)

theorem P13259023024269002684.correct : P13259023024269002684.Spec := by
  intro n
  simp only [A348933, Nat.add_sub_cancel]

end A348933

/-! ## A348933.P594233266880062230

`∩[A038179(n+1), A072864(n+1)]`
-/

namespace A348933.P594233266880062230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348933.P594233266880062230

namespace A348933

/-- `∩[A038179(n+1), A072864(n+1)]` -/
def P594233266880062230.Spec : Prop :=
  ∀ n, (P594233266880062230.a n : ℤ) = A348933 (n + 1)

end A348933

/-! ## A348933.P4255491789500676410

`record[A051724(sqrt(A074216(n+1)))]`
-/

namespace A348933.P4255491789500676410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (SequenceMachineLib.roundAway (Real.sqrt (A074216 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348933.P4255491789500676410

namespace A348933

/-- `record[A051724(sqrt(A074216(n+1)))]` -/
def P4255491789500676410.Spec : Prop :=
  ∀ n, P4255491789500676410.a n = A348933 (n + 1)

end A348933

/-! ## A348933.P4301767352504073959

`record[A060789(sqrt(A074216(n+1)))]`
-/

namespace A348933.P4301767352504073959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060789 (SequenceMachineLib.roundAway (Real.sqrt (A074216 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348933.P4301767352504073959

namespace A348933

/-- `record[A060789(sqrt(A074216(n+1)))]` -/
def P4301767352504073959.Spec : Prop :=
  ∀ n, P4301767352504073959.a n = A348933 (n + 1)

end A348933

/-! ## A348933.P12154581907077627087

`record[A065330(sqrt(A074216(n+1)))]`
-/

namespace A348933.P12154581907077627087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065330 (SequenceMachineLib.roundAway (Real.sqrt (A074216 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348933.P12154581907077627087

namespace A348933

/-- `record[A065330(sqrt(A074216(n+1)))]` -/
def P12154581907077627087.Spec : Prop :=
  ∀ n, P12154581907077627087.a n = A348933 (n + 1)

end A348933

/-! ## A348933.P15399555665777529441

`record[A106619(sqrt(A074216(n+1)))]`
-/

namespace A348933.P15399555665777529441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106619 (SequenceMachineLib.roundAway (Real.sqrt (A074216 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348933.P15399555665777529441

namespace A348933

/-- `record[A106619(sqrt(A074216(n+1)))]` -/
def P15399555665777529441.Spec : Prop :=
  ∀ n, P15399555665777529441.a n = A348933 (n + 1)

end A348933

/-!
# A348934: Numbers k congruent to 1 or 5 mod 6, for which A348930(k^2) > k^2.

The programs for A348934, there is no canonical definition to state claims against.
-/

/-! ## A348934.P5066256906930318900

`eq[A033721(a(n-2)), A323436(n)]` with `a(0)=2, a(1)=2, a(2)=9`
-/

namespace A348934.P5066256906930318900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 9] fun n f1 =>
  A033721 (f1 (n - 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323436 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A348934.P5066256906930318900

/-! ## A348934.P4132093962702773030

`eq[A033739(a(n-2)), A323436(n)]` with `a(0)=0, a(1)=8, a(2)=9`
-/

namespace A348934.P4132093962702773030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 8, 9] fun n f1 =>
  A033739 (f1 (n - 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323436 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A348934.P4132093962702773030

/-! ## A348934.P1036250504825484994

`eq[A033999(A323436(n)), A134667(n)]`
-/

namespace A348934.P1036250504825484994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A323436 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134667 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A348934.P1036250504825484994

/-! ## A348934.P15722607535256168235

`eq[A163804(A057979(n)), A332029(n+1)]`
-/

namespace A348934.P15722607535256168235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163804 (A057979 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332029 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A348934.P15722607535256168235

/-! ## A348934.P11229473852782249331

`eq[A263834(n), A341982(n+2)]`
-/

namespace A348934.P11229473852782249331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263834 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A348934.P11229473852782249331

/-!
# A348935: Numbers k congruent to 1 or 5 mod 6, for which A064989(A064989(sigma(k^2))) < A064989(A064989(k^2)), where A064989 shifts the prime factorization one step towards lower primes, and sigma is the sum of divisors function.

The programs for A348935, there is no canonical definition to state claims against.
-/

/-! ## A348935.P11851001322492588521

`∩[A049591(n+1), A140507(n+1)]`
-/

namespace A348935.P11851001322492588521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140507 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348935.P11851001322492588521

/-! ## A348935.P2456859914138698846

`∩[A058620(n+1), A140507(n+1)]`
-/

namespace A348935.P2456859914138698846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140507 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348935.P2456859914138698846

/-! ## A348935.P7151586047787540971

`∩[A067774(n+1), A140507(n+1)]`
-/

namespace A348935.P7151586047787540971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140507 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348935.P7151586047787540971

/-! ## A348935.P16523159960261165458

`∩[A105399(n+1), A140507(n+1)]`
-/

namespace A348935.P16523159960261165458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140507 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348935.P16523159960261165458

/-!
# A348936: Numbers k congruent to 1 or 5 mod 6, for which A064989(A064989(sigma(k^2))) > A064989(A064989(k^2)), where A064989 shifts the prime factorization one step towards lower primes, and sigma is the sum of divisors function.

The programs for A348936, there is no canonical definition to state claims against.
-/

/-! ## A348936.P1777727156508752197

`sqrt(∩[n², A348754(n+1)])`
-/

namespace A348936.P1777727156508752197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348754 (n + 1)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A348936.P1777727156508752197

/-! ## A348936.P10815174346796242725

`sqrt(∩[A348754(n+1), A016754(n)])`
-/

namespace A348936.P10815174346796242725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A348936.P10815174346796242725

/-! ## A348936.P1697019367992930229

`record[A056926(A348754(n+1))]`
-/

namespace A348936.P1697019367992930229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A348754 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348936.P1697019367992930229

/-!
# A348937: a(n) = A003961(n) - A003415(n), where A003961 shifts the prime factorization of n one step towards larger primes, and A003415 gives the arithmetic derivative of n.

The programs for A348937, the canonical program `A348937.P9014571055681436291` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348937 has offset 1).

The definition of A348937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A003961(n+1)-A003415(n+1)` (program `A348937.P9014571055681436291`, by `A348937.P9014571055681436291.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A348937.P17771658624631470803

`A286385(n+1)+A343224(n+1)`
-/

namespace A348937.P17771658624631470803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286385 (n + 1) + A343224 (n + 1)

end

end A348937.P17771658624631470803

namespace A348937

/-- `A286385(n+1)+A343224(n+1)` -/
def P17771658624631470803.Spec : Prop :=
  ∀ n, P17771658624631470803.a n = A348937 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17771658624631470803.correct : P17771658624631470803.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel, A348937.P17771658624631470803.a, A348937.P9014571055681436291.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A343224, A343224.P18101851413978261599.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348937

/-! ## A348937.P9014571055681436291

`A003961(n+1)-A003415(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348937

/-- `A003961(n+1)-A003415(n+1)` -/
def P9014571055681436291.Spec : Prop :=
  ∀ n, P9014571055681436291.a n = A348937 (n + 1)

theorem P9014571055681436291.correct : P9014571055681436291.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel]

end A348937

/-! ## A348937.P15036615018694200102

`A336853(n+1)-A168036(n+1)`
-/

namespace A348937.P15036615018694200102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336853 (n + 1) - A168036 (n + 1)

end

end A348937.P15036615018694200102

namespace A348937

/-- `A336853(n+1)-A168036(n+1)` -/
def P15036615018694200102.Spec : Prop :=
  ∀ n, P15036615018694200102.a n = A348937 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15036615018694200102.correct : P15036615018694200102.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel, A348937.P15036615018694200102.a, A348937.P9014571055681436291.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A168036, A168036.P2098310487666722677.a, A336853, A336853.P17153510744129978778.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348937

/-! ## A348937.P3346761888018218055

`A003961(n+1)-∑[A258057(n)]`
-/

namespace A348937.P3346761888018218055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A348937.P3346761888018218055

namespace A348937

/-- `A003961(n+1)-∑[A258057(n)]` -/
def P3346761888018218055.Spec : Prop :=
  ∀ n, P3346761888018218055.a n = A348937 (n + 1)

end A348937

/-! ## A348937.P11441341581318616462

`A253885(n)+1-A003415(n+1)`
-/

namespace A348937.P11441341581318616462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253885 n + 1 - A003415 (n + 1)

end

end A348937.P11441341581318616462

namespace A348937

/-- `A253885(n)+1-A003415(n+1)` -/
def P11441341581318616462.Spec : Prop :=
  ∀ n, P11441341581318616462.a n = A348937 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11441341581318616462.correct : P11441341581318616462.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel, A348937.P11441341581318616462.a, A348937.P9014571055681436291.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A253885, A253885.P1125485714523403060.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348937

/-! ## A348937.P6798758030607933155

`A003961(n+1)+n+1-A129283(n+1)`
-/

namespace A348937.P6798758030607933155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) + ((n + 1 : ℤ) - A129283 (n + 1))

end

end A348937.P6798758030607933155

namespace A348937

/-- `A003961(n+1)+n+1-A129283(n+1)` -/
def P6798758030607933155.Spec : Prop :=
  ∀ n, P6798758030607933155.a n = A348937 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6798758030607933155.correct : P6798758030607933155.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel, A348937.P6798758030607933155.a, A348937.P9014571055681436291.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A129283, A129283.P3962818557550655141.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348937

/-! ## A348937.P15067036077223637590

`A000203(n+1)+A286385(n+1)-A003415(n+1)`
-/

namespace A348937.P15067036077223637590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A286385 (n + 1) - A003415 (n + 1))

end

end A348937.P15067036077223637590

namespace A348937

/-- `A000203(n+1)+A286385(n+1)-A003415(n+1)` -/
def P15067036077223637590.Spec : Prop :=
  ∀ n, P15067036077223637590.a n = A348937 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15067036077223637590.correct : P15067036077223637590.Spec := by
  intro n
  simp only [A348937, Nat.add_sub_cancel, A348937.P15067036077223637590.a, A348937.P9014571055681436291.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348937

/-! ## A348937.P18057274363602289871

`A003961(n+1)-A003557(n+1)*A342001(n+1)`
-/

namespace A348937.P18057274363602289871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) - A003557 (n + 1) * A342001 (n + 1)

end

end A348937.P18057274363602289871

namespace A348937

/-- `A003961(n+1)-A003557(n+1)*A342001(n+1)` -/
def P18057274363602289871.Spec : Prop :=
  ∀ n, P18057274363602289871.a n = A348937 (n + 1)

end A348937

/-! ## A348937.P1732479902849768853

`A093178(A045965(n+1))-A003415(n+1)`
-/

namespace A348937.P1732479902849768853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (A045965 (n + 1)).toNat - A003415 (n + 1)

end

end A348937.P1732479902849768853

namespace A348937

/-- `A093178(A045965(n+1))-A003415(n+1)` -/
def P1732479902849768853.Spec : Prop :=
  ∀ n, P1732479902849768853.a n = A348937 (n + 1)

end A348937

/-! ## A348937.P4058866275865390670

`A266646(2*(n+1))-(A003415(n+1)+1)`
-/

namespace A348937.P4058866275865390670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266646 (2 * (n + 1)) - (A003415 (n + 1) + 1)

end

end A348937.P4058866275865390670

namespace A348937

/-- `A266646(2*(n+1))-(A003415(n+1)+1)` -/
def P4058866275865390670.Spec : Prop :=
  ∀ n, P4058866275865390670.a n = A348937 (n + 1)

end A348937

/-!
# A348938: Odd numbers k for which A064989(sigma(k)) < A064989(k), and which are of the form p^(1+4k) * r^2, where p is prime of the form 1+4m, r > 1, and gcd(p,r) = 1.

The programs for A348938, there is no canonical definition to state claims against.
-/

/-! ## A348938.P11823785522378492332

`filter[A228058(n+1), A353638(#)]`
-/

namespace A348938.P11823785522378492332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat = 1) n)

end

end A348938.P11823785522378492332

/-! ## A348938.P13828300887268739133

`filter[A228058(n+1), A353639(#)+1]`
-/

namespace A348938.P13828300887268739133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353639 (f1 j).toNat + 1 = 1) n)

end

end A348938.P13828300887268739133

/-!
# A348939: Odd numbers k for which A064989(sigma(k)) > A064989(k), and which are of the form p^(1+4k) * r^2, where p is prime of the form 1+4m, r > 1, and gcd(p,r) = 1.

The programs for A348939, there is no canonical definition to state claims against.
-/

/-! ## A348939.P16508775770114170681

`filter[A228058(n+1), A353639(#)]`
-/

namespace A348939.P16508775770114170681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353639 (f1 j).toNat = 1) n)

end

end A348939.P16508775770114170681

/-! ## A348939.P17032148101751883589

`filter[A389458(1+n), A353639(#)]`
-/

namespace A348939.P17032148101751883589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389458 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353639 (f1 j).toNat = 1) n)

end

end A348939.P17032148101751883589

/-! ## A348939.P18357331077160482780

`filter[A389459(1+n), A353639(#)]`
-/

namespace A348939.P18357331077160482780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389459 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353639 (f1 j).toNat = 1) n)

end

end A348939.P18357331077160482780

/-! ## A348939.P2843981346253907216

`filter[A228058(n+1), A353638(#)+1]`
-/

namespace A348939.P2843981346253907216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat + 1 = 1) n)

end

end A348939.P2843981346253907216

/-! ## A348939.P10601294905210442686

`∩[A228058(n+1), A348749(n+1)]`
-/

namespace A348939.P10601294905210442686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348939.P10601294905210442686

/-! ## A348939.P12853578857618990321

`∩[A348749(n+1), A389458(n+1)]`
-/

namespace A348939.P12853578857618990321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389458 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348939.P12853578857618990321

/-! ## A348939.P10983606708343961659

`∩[A348749(n+1), A389459(n+1)]`
-/

namespace A348939.P10983606708343961659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389459 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348939.P10983606708343961659

/-!
# A348940: a(n) = gcd(n, A326042(n)), where A326042 is multiplicative function A064989(sigma(A003961(n))).

The programs for A348940, the canonical program `A348940.P7101903597430363459` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348940 has offset 1).

The definition of A348940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A326042(n+1))` (program `A348940.P7101903597430363459`, by `A348940.P7101903597430363459.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A348940.P9028803597796532867

`(n+1)/A348941(n+1)`
-/

namespace A348940.P9028803597796532867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A348941 (n + 1) : ℚ)

end

end A348940.P9028803597796532867

namespace A348940

/-- `(n+1)/A348941(n+1)` -/
def P9028803597796532867.Spec : Prop :=
  ∀ n, P9028803597796532867.a n = (A348940 (n + 1) : ℚ)

end A348940

/-! ## A348940.P7101903597430363459

`gcd(n+1, A326042(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348940

/-- `gcd(n+1, A326042(n+1))` -/
def P7101903597430363459.Spec : Prop :=
  ∀ n, (P7101903597430363459.a n : ℤ) = A348940 (n + 1)

theorem P7101903597430363459.correct : P7101903597430363459.Spec := by
  intro n
  simp only [A348940, Nat.add_sub_cancel]

end A348940

/-! ## A348940.P18299970543122051852

`gcd(n+1, A348736(n+1))`
-/

namespace A348940.P18299970543122051852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A348736 (n + 1))

end

end A348940.P18299970543122051852

namespace A348940

/-- `gcd(n+1, A348736(n+1))` -/
def P18299970543122051852.Spec : Prop :=
  ∀ n, (P18299970543122051852.a n : ℤ) = A348940 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18299970543122051852.correct : P18299970543122051852.Spec := by
  sequence_tactic Tactics.window7_closers_references [A348940] [A348940.P18299970543122051852.a, A348940.P7101903597430363459.a] [A326042, A326042.P2058556130283876528.a, A348736, A348736.P14809155913306220837.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a]

end A348940

/-! ## A348940.P2989781797626853823

`A326042(n+1)/A348942(n+1)`
-/

namespace A348940.P2989781797626853823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326042 (n + 1) : ℚ) / (A348942 (n + 1) : ℚ)

end

end A348940.P2989781797626853823

namespace A348940

/-- `A326042(n+1)/A348942(n+1)` -/
def P2989781797626853823.Spec : Prop :=
  ∀ n, P2989781797626853823.a n = (A348940 (n + 1) : ℚ)

end A348940

/-! ## A348940.P12084812163107148250

`A064989(A336850(1+n))`
-/

namespace A348940.P12084812163107148250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A336850 (1 + n)).toNat

end

end A348940.P12084812163107148250

namespace A348940

/-- `A064989(A336850(1+n))` -/
def P12084812163107148250.Spec : Prop :=
  ∀ n, P12084812163107148250.a n = A348940 (n + 1)

end A348940

/-! ## A348940.P2910681377698443877

`A252463(A336850(n+1))`
-/

namespace A348940.P2910681377698443877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (A336850 (n + 1)).toNat

end

end A348940.P2910681377698443877

namespace A348940

/-- `A252463(A336850(n+1))` -/
def P2910681377698443877.Spec : Prop :=
  ∀ n, P2910681377698443877.a n = A348940 (n + 1)

end A348940

/-! ## A348940.P2472403908175836431

`A064216((A336850(n+1)+1)/2)`
-/

namespace A348940.P2472403908175836431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (SequenceMachineLib.roundAway ((A336850 (n + 1) + 1 : ℚ) / 2)).toNat

end

end A348940.P2472403908175836431

namespace A348940

/-- `A064216((A336850(n+1)+1)/2)` -/
def P2472403908175836431.Spec : Prop :=
  ∀ n, P2472403908175836431.a n = A348940 (n + 1)

end A348940

/-! ## A348940.P7180238077917299234

`A350073(A003961(n+1))/A348942(n+1)`
-/

namespace A348940.P7180238077917299234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350073 (A003961 (n + 1)).toNat : ℚ) / (A348942 (n + 1) : ℚ)

end

end A348940.P7180238077917299234

namespace A348940

/-- `A350073(A003961(n+1))/A348942(n+1)` -/
def P7180238077917299234.Spec : Prop :=
  ∀ n, P7180238077917299234.a n = (A348940 (n + 1) : ℚ)

end A348940

/-! ## A348940.P10487790098089007814

`(n+1)/A064989(A336849(n+1))`
-/

namespace A348940.P10487790098089007814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A064989 (A336849 (n + 1)).toNat : ℚ)

end

end A348940.P10487790098089007814

namespace A348940

/-- `(n+1)/A064989(A336849(n+1))` -/
def P10487790098089007814.Spec : Prop :=
  ∀ n, P10487790098089007814.a n = (A348940 (n + 1) : ℚ)

end A348940

/-! ## A348940.P7918555292532084469

`A064989(A003973(n+1))/A348942(n+1)`
-/

namespace A348940.P7918555292532084469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (A003973 (n + 1)).toNat : ℚ) / (A348942 (n + 1) : ℚ)

end

end A348940.P7918555292532084469

namespace A348940

/-- `A064989(A003973(n+1))/A348942(n+1)` -/
def P7918555292532084469.Spec : Prop :=
  ∀ n, P7918555292532084469.a n = (A348940 (n + 1) : ℚ)

end A348940

/-!
# A348941: a(n) = n / gcd(n, A326042(n)).

The programs for A348941, the canonical program `A348941.P16476962796183016569` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348941 has offset 1).

The definition of A348941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348941.P16476962796183016569

`(n+1)/A348940(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348941

/-- `(n+1)/A348940(n+1)` -/
def P16476962796183016569.Spec : Prop :=
  ∀ n, P16476962796183016569.a n = (A348941 (n + 1) : ℚ)

end A348941

/-! ## A348941.P9306297522847446484

`(n+1)/gcd(n+1, A326042(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348941.P9306297522847446484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A326042 (n + 1)) : ℚ)

end

end A348941.P9306297522847446484

namespace A348941

/-- `(n+1)/gcd(n+1, A326042(n+1))` -/
def P9306297522847446484.Spec : Prop :=
  ∀ n, P9306297522847446484.a n = (A348941 (n + 1) : ℚ)

end A348941

/-! ## A348941.P6292534349985726504

`(n+1)/A064989(A336850(n+1))`
-/

namespace A348941.P6292534349985726504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A064989 (A336850 (n + 1)).toNat : ℚ)

end

end A348941.P6292534349985726504

namespace A348941

/-- `(n+1)/A064989(A336850(n+1))` -/
def P6292534349985726504.Spec : Prop :=
  ∀ n, P6292534349985726504.a n = (A348941 (n + 1) : ℚ)

end A348941

/-! ## A348941.P9650063322301228716

`(n+1)/A064989(A325636(A003961(n+1)))`
-/

namespace A348941.P9650063322301228716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A064989 (A325636 (A003961 (n + 1)).toNat).toNat : ℚ)

end

end A348941.P9650063322301228716

namespace A348941

/-- `(n+1)/A064989(A325636(A003961(n+1)))` -/
def P9650063322301228716.Spec : Prop :=
  ∀ n, P9650063322301228716.a n = (A348941 (n + 1) : ℚ)

end A348941

/-! ## A348941.P14772967647774238105

`A064989(A336849(n+1))`
-/

namespace A348941.P14772967647774238105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A336849 (n + 1)).toNat

end

end A348941.P14772967647774238105

namespace A348941

/-- `A064989(A336849(n+1))` -/
def P14772967647774238105.Spec : Prop :=
  ∀ n, P14772967647774238105.a n = A348941 (n + 1)

end A348941

/-!
# A348942: a(n) = A326042(n) / gcd(n, A326042(n)).

The programs for A348942, the canonical program `A348942.P4298548663594448972` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348942 has offset 1).

The definition of A348942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348942.P4298548663594448972

`A326042(n+1)/A348940(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348942

/-- `A326042(n+1)/A348940(n+1)` -/
def P4298548663594448972.Spec : Prop :=
  ∀ n, P4298548663594448972.a n = (A348942 (n + 1) : ℚ)

end A348942

/-! ## A348942.P13974362590072216735

`A326042(n+1)/gcd(n+1, A326042(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348942.P13974362590072216735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326042 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A326042 (n + 1)) : ℚ)

end

end A348942.P13974362590072216735

namespace A348942

/-- `A326042(n+1)/gcd(n+1, A326042(n+1))` -/
def P13974362590072216735.Spec : Prop :=
  ∀ n, P13974362590072216735.a n = (A348942 (n + 1) : ℚ)

end A348942

/-! ## A348942.P3022351500570261742

`(n+1-A348736(n+1))/A348940(n+1)`
-/

namespace A348942.P3022351500570261742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A348736 (n + 1) : ℚ) / (A348940 (n + 1) : ℚ)

end

end A348942.P3022351500570261742

namespace A348942

/-- `(n+1-A348736(n+1))/A348940(n+1)` -/
def P3022351500570261742.Spec : Prop :=
  ∀ n, P3022351500570261742.a n = (A348942 (n + 1) : ℚ)

end A348942

/-! ## A348942.P11206224074237373951

`A326042(n+1)/A064989(A336850(n+1))`
-/

namespace A348942.P11206224074237373951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326042 (n + 1) : ℚ) / (A064989 (A336850 (n + 1)).toNat : ℚ)

end

end A348942.P11206224074237373951

namespace A348942

/-- `A326042(n+1)/A064989(A336850(n+1))` -/
def P11206224074237373951.Spec : Prop :=
  ∀ n, P11206224074237373951.a n = (A348942 (n + 1) : ℚ)

end A348942

/-! ## A348942.P2305379771771763637

`A064989(A341525(n+1))`
-/

namespace A348942.P2305379771771763637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A341525 (n + 1)).toNat

end

end A348942.P2305379771771763637

namespace A348942

/-- `A064989(A341525(n+1))` -/
def P2305379771771763637.Spec : Prop :=
  ∀ n, P2305379771771763637.a n = A348942 (n + 1)

end A348942

/-!
# A348943: Odd numbers k for which A348942(A064989(k)) = 1.

The programs for A348943, there is no canonical definition to state claims against.
-/

/-! ## A348943.P572052982637226526

`eq[1, A355943(n+1)]+1`
-/

namespace A348943.P572052982637226526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355943 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A348943.P572052982637226526

/-! ## A348943.P12457330906179785168

`filter[2*n+1, A355943(#)]`
-/

namespace A348943.P12457330906179785168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355943 (f1 j) = 1) n)

end

end A348943.P12457330906179785168

/-! ## A348943.P2549803784814417266

`filter[2*n+1, A361465(#)]`
-/

namespace A348943.P2549803784814417266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A361465 (f1 j) = 1) n)

end

end A348943.P2549803784814417266

/-! ## A348943.P17190075141584254934

`∩[2*n+1, A043305(n+1)]`
-/

namespace A348943.P17190075141584254934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348943.P17190075141584254934

/-! ## A348943.P7719175152527151489

`record[A000265(A043305(n+1))]`
-/

namespace A348943.P7719175152527151489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A043305 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348943.P7719175152527151489

/-! ## A348943.P2583205320644417821

`filter[A043305(n+1), A000035(#)]`
-/

namespace A348943.P2583205320644417821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A348943.P2583205320644417821

/-! ## A348943.P15446620502767725267

`filter[A043305(n+1), A118102(#)]`
-/

namespace A348943.P15446620502767725267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A118102 (f1 j).toNat = 1) n)

end

end A348943.P15446620502767725267

/-! ## A348943.P1967165259730298959

`filter[A043305(n+1), A347871(#)]`
-/

namespace A348943.P1967165259730298959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347871 (f1 j).toNat = 1) n)

end

end A348943.P1967165259730298959

/-! ## A348943.P1158766282880047210

`filter[A043305(n+1), A373157(#)]`
-/

namespace A348943.P1158766282880047210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373157 (f1 j).toNat = 1) n)

end

end A348943.P1158766282880047210

/-! ## A348943.P12267023225480693671

`filter[A043305(n+1), A379952(#)]`
-/

namespace A348943.P12267023225480693671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A348943.P12267023225480693671

/-!
# A348944: a(n) = (1/2) * (A003959(n)+A034448(n)), where A003959 is multiplicative with a(p^e) = (p+1)^e and A034448 (usigma) is multiplicative with a(p^e) = (p^e)+1.

The programs for A348944, the canonical program `A348944.P9603351630688322908` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348944 has offset 1).

The definition of A348944 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348944.P9603351630688322908

`1/2*(A003959(n+1)+A034448(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348944

/-- `1/2*(A003959(n+1)+A034448(n+1))` -/
def P9603351630688322908.Spec : Prop :=
  ∀ n, P9603351630688322908.a n = (A348944 (n + 1) : ℚ)

end A348944

/-! ## A348944.P14834585591695439134

`A348945(n+1)+∑{d}[n+1, #]`
-/

namespace A348944.P14834585591695439134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A348944.P14834585591695439134

namespace A348944

/-- `A348945(n+1)+∑{d}[n+1, #]` -/
def P14834585591695439134.Spec : Prop :=
  ∀ n, P14834585591695439134.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P829582456425474761

`A348945(1+n)+Δ[A160664(n)]`
-/

namespace A348944.P829582456425474761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (1 + n) + (f1 (n + 1) - f1 n)

end

end A348944.P829582456425474761

namespace A348944

/-- `A348945(1+n)+Δ[A160664(n)]` -/
def P829582456425474761.Spec : Prop :=
  ∀ n, P829582456425474761.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P12163670184772637611

`A348945(n+1)+A000203(n+1)`
-/

namespace A348944.P12163670184772637611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A000203 (n + 1)

end

end A348944.P12163670184772637611

namespace A348944

/-- `A348945(n+1)+A000203(n+1)` -/
def P12163670184772637611.Spec : Prop :=
  ∀ n, P12163670184772637611.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P11678154053290138734

`A348946(n+1)*A348947(n+1)`
-/

namespace A348944.P11678154053290138734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348946 (n + 1) * A348947 (n + 1)

end

end A348944.P11678154053290138734

namespace A348944

/-- `A348946(n+1)*A348947(n+1)` -/
def P11678154053290138734.Spec : Prop :=
  ∀ n, P11678154053290138734.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P9377176853506950118

`A348945(n+1)+abs(A143348(n+1))`
-/

namespace A348944.P9377176853506950118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + |A143348 (n + 1)|

end

end A348944.P9377176853506950118

namespace A348944

/-- `A348945(n+1)+abs(A143348(n+1))` -/
def P9377176853506950118.Spec : Prop :=
  ∀ n, P9377176853506950118.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P2011691265868991815

`A348945(n+1)+sqrt(A072861(n+1))`
-/

namespace A348944.P2011691265868991815
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A348945 (n + 1) : ℝ) + Real.sqrt (A072861 (n + 1) : ℝ)

end

end A348944.P2011691265868991815

namespace A348944

/-- `A348945(n+1)+sqrt(A072861(n+1))` -/
def P2011691265868991815.Spec : Prop :=
  ∀ n, P2011691265868991815.a n = (A348944 (n + 1) : ℝ)

end A348944

/-! ## A348944.P9790242354186564068

`(A003959(n+1)+A034448(n+1))/2`
-/

namespace A348944.P9790242354186564068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) + A034448 (n + 1) : ℚ) / 2

end

end A348944.P9790242354186564068

namespace A348944

/-- `(A003959(n+1)+A034448(n+1))/2` -/
def P9790242354186564068.Spec : Prop :=
  ∀ n, P9790242354186564068.a n = (A348944 (n + 1) : ℚ)

end A348944

/-! ## A348944.P10628008589748568470

`A034448(n+1)+A348732(n+1)/2`
-/

namespace A348944.P10628008589748568470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) : ℚ) + (A348732 (n + 1) : ℚ) / 2

end

end A348944.P10628008589748568470

namespace A348944

/-- `A034448(n+1)+A348732(n+1)/2` -/
def P10628008589748568470.Spec : Prop :=
  ∀ n, P10628008589748568470.a n = (A348944 (n + 1) : ℚ)

end A348944

/-! ## A348944.P3672560542492326380

`A003959(n+1)-A348732(n+1)/2`
-/

namespace A348944.P3672560542492326380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) - (A348732 (n + 1) : ℚ) / 2

end

end A348944.P3672560542492326380

namespace A348944

/-- `A003959(n+1)-A348732(n+1)/2` -/
def P3672560542492326380.Spec : Prop :=
  ∀ n, P3672560542492326380.a n = (A348944 (n + 1) : ℚ)

end A348944

/-! ## A348944.P12598589362194884501

`A348945(n+1)+A245092(A005408(n))`
-/

namespace A348944.P12598589362194884501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A245092 (A005408 n).toNat

end

end A348944.P12598589362194884501

namespace A348944

/-- `A348945(n+1)+A245092(A005408(n))` -/
def P12598589362194884501.Spec : Prop :=
  ∀ n, P12598589362194884501.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P10483802614906243451

`A034448(n+1)+A348945(n+1)+A048146(n+1)`
-/

namespace A348944.P10483802614906243451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A348945 (n + 1) + A048146 (n + 1))

end

end A348944.P10483802614906243451

namespace A348944

/-- `A034448(n+1)+A348945(n+1)+A048146(n+1)` -/
def P10483802614906243451.Spec : Prop :=
  ∀ n, P10483802614906243451.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P1499469571884164086

`A003959(n+1)-(A348945(n+1)+A048146(n+1))`
-/

namespace A348944.P1499469571884164086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) - (A348945 (n + 1) + A048146 (n + 1))

end

end A348944.P1499469571884164086

namespace A348944

/-- `A003959(n+1)-(A348945(n+1)+A048146(n+1))` -/
def P1499469571884164086.Spec : Prop :=
  ∀ n, P1499469571884164086.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P4094419299610220265

`A003959(n+1)+A348945(n+1)-A348029(n+1)`
-/

namespace A348944.P4094419299610220265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) + (A348945 (n + 1) - A348029 (n + 1))

end

end A348944.P4094419299610220265

namespace A348944

/-- `A003959(n+1)+A348945(n+1)-A348029(n+1)` -/
def P4094419299610220265.Spec : Prop :=
  ∀ n, P4094419299610220265.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P11369089146540312549

`A034448(n+1)+A348029(n+1)-A348945(n+1)`
-/

namespace A348944.P11369089146540312549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A348029 (n + 1) - A348945 (n + 1))

end

end A348944.P11369089146540312549

namespace A348944

/-- `A034448(n+1)+A348029(n+1)-A348945(n+1)` -/
def P11369089146540312549.Spec : Prop :=
  ∀ n, P11369089146540312549.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P3045258624476587091

`A348945(n+1)+A348946(n+1)*A348948(n+1)`
-/

namespace A348944.P3045258624476587091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A348946 (n + 1) * A348948 (n + 1)

end

end A348944.P3045258624476587091

namespace A348944

/-- `A348945(n+1)+A348946(n+1)*A348948(n+1)` -/
def P3045258624476587091.Spec : Prop :=
  ∀ n, P3045258624476587091.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P1844606172958759460

`A348945(n+1)+A348984(n+1)*A348985(n+1)`
-/

namespace A348944.P1844606172958759460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A348984 (n + 1) * A348985 (n + 1)

end

end A348944.P1844606172958759460

namespace A348944

/-- `A348945(n+1)+A348984(n+1)*A348985(n+1)` -/
def P1844606172958759460.Spec : Prop :=
  ∀ n, P1844606172958759460.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P14250842949455730320

`A000203(n+1)*A348947(n+1)/A348948(n+1)`
-/

namespace A348944.P14250842949455730320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) * A348947 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348944.P14250842949455730320

namespace A348944

/-- `A000203(n+1)*A348947(n+1)/A348948(n+1)` -/
def P14250842949455730320.Spec : Prop :=
  ∀ n, P14250842949455730320.a n = (A348944 (n + 1) : ℚ)

end A348944

/-! ## A348944.P2845785789934345978

`A348945(n+1)+A326065(A103517(n))`
-/

namespace A348944.P2845785789934345978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A326065 (A103517 n).toNat

end

end A348944.P2845785789934345978

namespace A348944

/-- `A348945(n+1)+A326065(A103517(n))` -/
def P2845785789934345978.Spec : Prop :=
  ∀ n, P2845785789934345978.a n = A348944 (n + 1)

end A348944

/-! ## A348944.P15908448411343752259

`A348945(n+1)+A216627(A000124(n))`
-/

namespace A348944.P15908448411343752259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348945 (n + 1) + A216627 (A000124 n).toNat

end

end A348944.P15908448411343752259

namespace A348944

/-- `A348945(n+1)+A216627(A000124(n))` -/
def P15908448411343752259.Spec : Prop :=
  ∀ n, P15908448411343752259.a n = A348944 (n + 1)

end A348944

/-!
# A348945: a(n) = A348944(n) - sigma(n), where A348944 is the arithmetic mean of A003959 and A034448, and sigma is the sum of divisors function.

The programs for A348945, the canonical program `A348945.P12569609886156020164` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348945 has offset 1).

The definition of A348945 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348944, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348945.P12569609886156020164

`A348944(n+1)-A000203(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348945

/-- `A348944(n+1)-A000203(n+1)` -/
def P12569609886156020164.Spec : Prop :=
  ∀ n, P12569609886156020164.a n = A348945 (n + 1)

theorem P12569609886156020164.correct : P12569609886156020164.Spec := by
  intro n
  simp only [A348945, Nat.add_sub_cancel]

end A348945

/-! ## A348945.P7738277460505583151

`1/2*(A348029(n+1)-A048146(n+1))`
-/

namespace A348945.P7738277460505583151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A348029 (n + 1) - A048146 (n + 1) : ℚ)

end

end A348945.P7738277460505583151

namespace A348945

/-- `1/2*(A348029(n+1)-A048146(n+1))` -/
def P7738277460505583151.Spec : Prop :=
  ∀ n, P7738277460505583151.a n = (A348945 (n + 1) : ℚ)

end A348945

/-! ## A348945.P3747429782963401465

`1/2*(A003959(n+1)+A034448(n+1))-A000203(n+1)`
-/

namespace A348945.P3747429782963401465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A003959 (n + 1) + A034448 (n + 1) : ℚ) - (A000203 (n + 1) : ℚ)

end

end A348945.P3747429782963401465

namespace A348945

/-- `1/2*(A003959(n+1)+A034448(n+1))-A000203(n+1)` -/
def P3747429782963401465.Spec : Prop :=
  ∀ n, P3747429782963401465.a n = (A348945 (n + 1) : ℚ)

end A348945

/-! ## A348945.P17390644491026764771

`A348944(n+1)-Δ[A160664(n)]`
-/

namespace A348945.P17390644491026764771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348944 (n + 1) - (f1 (n + 1) - f1 n)

end

end A348945.P17390644491026764771

namespace A348945

/-- `A348944(n+1)-Δ[A160664(n)]` -/
def P17390644491026764771.Spec : Prop :=
  ∀ n, P17390644491026764771.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P14889925840431536853

`A348944(n+1)+1-A088580(n+1)`
-/

namespace A348945.P14889925840431536853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348944 (n + 1) + (1 - A088580 (n + 1))

end

end A348945.P14889925840431536853

namespace A348945

/-- `A348944(n+1)+1-A088580(n+1)` -/
def P14889925840431536853.Spec : Prop :=
  ∀ n, P14889925840431536853.a n = A348945 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14889925840431536853.correct : P14889925840431536853.Spec := by
  intro n
  simp only [A348945, Nat.add_sub_cancel, A348945.P14889925840431536853.a, A348945.P12569609886156020164.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, A348944, A348944.P9603351630688322908.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348945

/-! ## A348945.P968515219870796532

`(A348029(n+1)-A048146(n+1))/2`
-/

namespace A348945.P968515219870796532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348029 (n + 1) - A048146 (n + 1) : ℚ) / 2

end

end A348945.P968515219870796532

namespace A348945

/-- `(A348029(n+1)-A048146(n+1))/2` -/
def P968515219870796532.Spec : Prop :=
  ∀ n, P968515219870796532.a n = (A348945 (n + 1) : ℚ)

end A348945

/-! ## A348945.P13477299063736285768

`A348732(n+1)/2-A048146(n+1)`
-/

namespace A348945.P13477299063736285768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348732 (n + 1) : ℚ) / 2 - (A048146 (n + 1) : ℚ)

end

end A348945.P13477299063736285768

namespace A348945

/-- `A348732(n+1)/2-A048146(n+1)` -/
def P13477299063736285768.Spec : Prop :=
  ∀ n, P13477299063736285768.a n = (A348945 (n + 1) : ℚ)

end A348945

/-! ## A348945.P16263281959584700199

`A348029(n+1)-A348732(n+1)/2`
-/

namespace A348945.P16263281959584700199
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348029 (n + 1) : ℚ) - (A348732 (n + 1) : ℚ) / 2

end

end A348945.P16263281959584700199

namespace A348945

/-- `A348029(n+1)-A348732(n+1)/2` -/
def P16263281959584700199.Spec : Prop :=
  ∀ n, P16263281959584700199.a n = (A348945 (n + 1) : ℚ)

end A348945

/-! ## A348945.P9019864388317138617

`A003959(n+1)-(A348944(n+1)+A048146(n+1))`
-/

namespace A348945.P9019864388317138617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) - (A348944 (n + 1) + A048146 (n + 1))

end

end A348945.P9019864388317138617

namespace A348945

/-- `A003959(n+1)-(A348944(n+1)+A048146(n+1))` -/
def P9019864388317138617.Spec : Prop :=
  ∀ n, P9019864388317138617.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P5033241174562303889

`A348944(n+1)-(A048146(n+1)+A034448(n+1))`
-/

namespace A348945.P5033241174562303889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348944 (n + 1) - (A048146 (n + 1) + A034448 (n + 1))

end

end A348945.P5033241174562303889

namespace A348945

/-- `A348944(n+1)-(A048146(n+1)+A034448(n+1))` -/
def P5033241174562303889.Spec : Prop :=
  ∀ n, P5033241174562303889.a n = A348945 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5033241174562303889.correct : P5033241174562303889.Spec := by
  intro n
  simp only [A348945, Nat.add_sub_cancel, A348945.P5033241174562303889.a, A348945.P12569609886156020164.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A348944, A348944.P9603351630688322908.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A014963, A014963.P5975177236000282614.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348945

/-! ## A348945.P11490098947339222519

`A348029(n+1)+A348944(n+1)-A003959(n+1)`
-/

namespace A348945.P11490098947339222519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348029 (n + 1) + (A348944 (n + 1) - A003959 (n + 1))

end

end A348945.P11490098947339222519

namespace A348945

/-- `A348029(n+1)+A348944(n+1)-A003959(n+1)` -/
def P11490098947339222519.Spec : Prop :=
  ∀ n, P11490098947339222519.a n = A348945 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11490098947339222519.correct : P11490098947339222519.Spec := by
  intro n
  simp only [A348945, Nat.add_sub_cancel, A348945.P11490098947339222519.a, A348945.P12569609886156020164.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348029, A348029.P15301953817482989203.a, A348944, A348944.P9603351630688322908.a, A014963, A014963.P5975177236000282614.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A080304, A080304.P9910366703239988167.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348945

/-! ## A348945.P13194863649097762857

`A034448(n+1)+A348029(n+1)-A348944(n+1)`
-/

namespace A348945.P13194863649097762857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) + (A348029 (n + 1) - A348944 (n + 1))

end

end A348945.P13194863649097762857

namespace A348945

/-- `A034448(n+1)+A348029(n+1)-A348944(n+1)` -/
def P13194863649097762857.Spec : Prop :=
  ∀ n, P13194863649097762857.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P2624574762827604736

`A348946(n+1)*A348947(n+1)-A000203(n+1)`
-/

namespace A348945.P2624574762827604736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348946 (n + 1) * A348947 (n + 1) - A000203 (n + 1)

end

end A348945.P2624574762827604736

namespace A348945

/-- `A348946(n+1)*A348947(n+1)-A000203(n+1)` -/
def P2624574762827604736.Spec : Prop :=
  ∀ n, P2624574762827604736.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P4031009977439200553

`A348944(n+1)-A348946(n+1)*A348948(n+1)`
-/

namespace A348945.P4031009977439200553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348944 (n + 1) - A348946 (n + 1) * A348948 (n + 1)

end

end A348945.P4031009977439200553

namespace A348945

/-- `A348944(n+1)-A348946(n+1)*A348948(n+1)` -/
def P4031009977439200553.Spec : Prop :=
  ∀ n, P4031009977439200553.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P16547177475266874488

`(A348947(n+1)-A348948(n+1))*A348946(n+1)`
-/

namespace A348945.P16547177475266874488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348947 (n + 1) - A348948 (n + 1)) * A348946 (n + 1)

end

end A348945.P16547177475266874488

namespace A348945

/-- `(A348947(n+1)-A348948(n+1))*A348946(n+1)` -/
def P16547177475266874488.Spec : Prop :=
  ∀ n, P16547177475266874488.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P10426965595026113969

`A004525(A348029(n+1)-A048146(n+1))`
-/

namespace A348945.P10426965595026113969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A348029 (n + 1) - A048146 (n + 1)).toNat

end

end A348945.P10426965595026113969

namespace A348945

/-- `A004525(A348029(n+1)-A048146(n+1))` -/
def P10426965595026113969.Spec : Prop :=
  ∀ n, P10426965595026113969.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P837019428739762384

`A004526(A348029(n+1)-A048146(n+1))`
-/

namespace A348945.P837019428739762384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A348029 (n + 1) - A048146 (n + 1)).toNat

end

end A348945.P837019428739762384

namespace A348945

/-- `A004526(A348029(n+1)-A048146(n+1))` -/
def P837019428739762384.Spec : Prop :=
  ∀ n, P837019428739762384.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P11556936369783669124

`A004525(A348732(n+1))-A048146(n+1)`
-/

namespace A348945.P11556936369783669124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A348732 (n + 1)).toNat - A048146 (n + 1)

end

end A348945.P11556936369783669124

namespace A348945

/-- `A004525(A348732(n+1))-A048146(n+1)` -/
def P11556936369783669124.Spec : Prop :=
  ∀ n, P11556936369783669124.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P147710463092471698

`A025480(A348029(n+1)-A048146(n+1))`
-/

namespace A348945.P147710463092471698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A348029 (n + 1) - A048146 (n + 1)).toNat

end

end A348945.P147710463092471698

namespace A348945

/-- `A025480(A348029(n+1)-A048146(n+1))` -/
def P147710463092471698.Spec : Prop :=
  ∀ n, P147710463092471698.a n = A348945 (n + 1)

end A348945

/-! ## A348945.P9787309779015410598

`A026741(A348029(n+1)-A048146(n+1))`
-/

namespace A348945.P9787309779015410598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A348029 (n + 1) - A048146 (n + 1)).toNat

end

end A348945.P9787309779015410598

namespace A348945

/-- `A026741(A348029(n+1)-A048146(n+1))` -/
def P9787309779015410598.Spec : Prop :=
  ∀ n, P9787309779015410598.a n = A348945 (n + 1)

end A348945

/-!
# A348946: a(n) = gcd(sigma(n), A348944(n)), where A348944 is the arithmetic mean of A003959 and A034448, and sigma is the sum of divisors function.

The programs for A348946, the canonical program `A348946.P4778457590290959046` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348946 has offset 1).

The definition of A348946 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348944, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348946.P10810927573799680286

`A000203(n+1)/A348948(n+1)`
-/

namespace A348946.P10810927573799680286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348946.P10810927573799680286

namespace A348946

/-- `A000203(n+1)/A348948(n+1)` -/
def P10810927573799680286.Spec : Prop :=
  ∀ n, P10810927573799680286.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P12125820414042109777

`A348944(n+1)/A348947(n+1)`
-/

namespace A348946.P12125820414042109777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) : ℚ) / (A348947 (n + 1) : ℚ)

end

end A348946.P12125820414042109777

namespace A348946

/-- `A348944(n+1)/A348947(n+1)` -/
def P12125820414042109777.Spec : Prop :=
  ∀ n, P12125820414042109777.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P4778457590290959046

`gcd(A000203(n+1), A348944(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348946

/-- `gcd(A000203(n+1), A348944(n+1))` -/
def P4778457590290959046.Spec : Prop :=
  ∀ n, (P4778457590290959046.a n : ℤ) = A348946 (n + 1)

theorem P4778457590290959046.correct : P4778457590290959046.Spec := by
  intro n
  simp only [A348946, Nat.add_sub_cancel]

end A348946

/-! ## A348946.P4466824918322577018

`gcd(A000203(n+1), A348945(n+1))`
-/

namespace A348946.P4466824918322577018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A348945 (n + 1))

end

end A348946.P4466824918322577018

namespace A348946

/-- `gcd(A000203(n+1), A348945(n+1))` -/
def P4466824918322577018.Spec : Prop :=
  ∀ n, (P4466824918322577018.a n : ℤ) = A348946 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4466824918322577018.correct : P4466824918322577018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348946] [A348946.P4466824918322577018.a, A348946.P4778457590290959046.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A348944, A348944.P9603351630688322908.a, A348945, A348945.P12569609886156020164.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a]

end A348946

/-! ## A348946.P16122252277593811659

`gcd(A348944(n+1), A348945(n+1))`
-/

namespace A348946.P16122252277593811659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A348944 (n + 1)) (A348945 (n + 1))

end

end A348946.P16122252277593811659

namespace A348946

/-- `gcd(A348944(n+1), A348945(n+1))` -/
def P16122252277593811659.Spec : Prop :=
  ∀ n, (P16122252277593811659.a n : ℤ) = A348946 (n + 1)

end A348946

/-! ## A348946.P10092577884919303908

`gcd(A000203(n+1), 1/2*(A003959(n+1)+A034448(n+1)))`
-/

namespace A348946.P10092577884919303908
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (SequenceMachineLib.roundAway ((1 : ℚ) / 2 * (A003959 (n + 1) + A034448 (n + 1) : ℚ)))

end

end A348946.P10092577884919303908

namespace A348946

/-- `gcd(A000203(n+1), 1/2*(A003959(n+1)+A034448(n+1)))` -/
def P10092577884919303908.Spec : Prop :=
  ∀ n, (P10092577884919303908.a n : ℤ) = A348946 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10092577884919303908.correct : P10092577884919303908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348946] [A348946.P10092577884919303908.a, A348946.P4778457590290959046.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A348944, A348944.P9603351630688322908.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, A080304, A080304.P9910366703239988167.a]

end A348946

/-! ## A348946.P4312594512700976452

`gcd(∑{d}[n+1, #], A348944(n+1))`
-/

namespace A348946.P4312594512700976452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A348944 (n + 1))

end

end A348946.P4312594512700976452

namespace A348946

/-- `gcd(∑{d}[n+1, #], A348944(n+1))` -/
def P4312594512700976452.Spec : Prop :=
  ∀ n, (P4312594512700976452.a n : ℤ) = A348946 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4312594512700976452.correct : P4312594512700976452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348946] [A348946.P4312594512700976452.f1, A348946.P4312594512700976452.a, A348946.P4778457590290959046.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A348944, A348944.P9603351630688322908.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a]

end A348946

/-! ## A348946.P8820128204731192498

`Δ[A160664(n)]/A348948(n+1)`
-/

namespace A348946.P8820128204731192498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348946.P8820128204731192498

namespace A348946

/-- `Δ[A160664(n)]/A348948(n+1)` -/
def P8820128204731192498.Spec : Prop :=
  ∀ n, P8820128204731192498.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P1097876487276514908

`gcd(Δ[A160664(n)], A348944(n+1))`
-/

namespace A348946.P1097876487276514908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A348944 (n + 1))

end

end A348946.P1097876487276514908

namespace A348946

/-- `gcd(Δ[A160664(n)], A348944(n+1))` -/
def P1097876487276514908.Spec : Prop :=
  ∀ n, (P1097876487276514908.a n : ℤ) = A348946 (n + 1)

end A348946

/-! ## A348946.P7923833101239123983

`(A162296(n+1)+A048250(n+1))/A348948(n+1)`
-/

namespace A348946.P7923833101239123983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162296 (n + 1) + A048250 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348946.P7923833101239123983

namespace A348946

/-- `(A162296(n+1)+A048250(n+1))/A348948(n+1)` -/
def P7923833101239123983.Spec : Prop :=
  ∀ n, P7923833101239123983.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P2635425541874940342

`(A348945(n+1)+A000203(n+1))/A348947(n+1)`
-/

namespace A348946.P2635425541874940342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348945 (n + 1) + A000203 (n + 1) : ℚ) / (A348947 (n + 1) : ℚ)

end

end A348946.P2635425541874940342

namespace A348946

/-- `(A348945(n+1)+A000203(n+1))/A348947(n+1)` -/
def P2635425541874940342.Spec : Prop :=
  ∀ n, P2635425541874940342.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P4146937453743263565

`(A003959(n+1)-A348029(n+1))/A348948(n+1)`
-/

namespace A348946.P4146937453743263565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) - A348029 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348946.P4146937453743263565

namespace A348946

/-- `(A003959(n+1)-A348029(n+1))/A348948(n+1)` -/
def P4146937453743263565.Spec : Prop :=
  ∀ n, P4146937453743263565.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P6104988258440742216

`(A348944(n+1)-A348945(n+1))/A348948(n+1)`
-/

namespace A348946.P6104988258440742216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) - A348945 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ)

end

end A348946.P6104988258440742216

namespace A348946

/-- `(A348944(n+1)-A348945(n+1))/A348948(n+1)` -/
def P6104988258440742216.Spec : Prop :=
  ∀ n, P6104988258440742216.a n = (A348946 (n + 1) : ℚ)

end A348946

/-! ## A348946.P795582325569566867

`A348984(n+1)/A348948(n+1)*A348985(n+1)`
-/

namespace A348946.P795582325569566867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348984 (n + 1) : ℚ) / (A348948 (n + 1) : ℚ) * (A348985 (n + 1) : ℚ)

end

end A348946.P795582325569566867

namespace A348946

/-- `A348984(n+1)/A348948(n+1)*A348985(n+1)` -/
def P795582325569566867.Spec : Prop :=
  ∀ n, P795582325569566867.a n = (A348946 (n + 1) : ℚ)

end A348946

/-!
# A348947: a(n) = A348944(n) / gcd(sigma(n), A348944(n)), where A348944 is the arithmetic mean of A003959 and A034448, and sigma is the sum of divisors function.

The programs for A348947, the canonical program `A348947.P920008061016305859` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348947 has offset 1).

The definition of A348947 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348944, A348946, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348947.P920008061016305859

`A348944(n+1)/A348946(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A348947

/-- `A348944(n+1)/A348946(n+1)` -/
def P920008061016305859.Spec : Prop :=
  ∀ n, P920008061016305859.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P18213537564264058332

`A348944(n+1)/gcd(A000203(n+1), A348944(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348947.P18213537564264058332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A348944 (n + 1)) : ℚ)

end

end A348947.P18213537564264058332

namespace A348947

/-- `A348944(n+1)/gcd(A000203(n+1), A348944(n+1))` -/
def P18213537564264058332.Spec : Prop :=
  ∀ n, P18213537564264058332.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P3106155296069029602

`A348948(n+1)+A348945(n+1)/A348946(n+1)`
-/

namespace A348947.P3106155296069029602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348948 (n + 1) : ℚ) + (A348945 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348947.P3106155296069029602

namespace A348947

/-- `A348948(n+1)+A348945(n+1)/A348946(n+1)` -/
def P3106155296069029602.Spec : Prop :=
  ∀ n, P3106155296069029602.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P13969455082581276714

`A348944(n+1)/A000203(n+1)*A348948(n+1)`
-/

namespace A348947.P13969455082581276714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ) * (A348948 (n + 1) : ℚ)

end

end A348947.P13969455082581276714

namespace A348947

/-- `A348944(n+1)/A000203(n+1)*A348948(n+1)` -/
def P13969455082581276714.Spec : Prop :=
  ∀ n, P13969455082581276714.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P3046291701220065005

`(A003959(n+1)-A348732(n+1)/2)/A348946(n+1)`
-/

namespace A348947.P3046291701220065005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A003959 (n + 1) : ℚ) - (A348732 (n + 1) : ℚ) / 2) / (A348946 (n + 1) : ℚ)

end

end A348947.P3046291701220065005

namespace A348947

/-- `(A003959(n+1)-A348732(n+1)/2)/A348946(n+1)` -/
def P3046291701220065005.Spec : Prop :=
  ∀ n, P3046291701220065005.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P823425731035205643

`(A034448(n+1)+A348029(n+1)-A348945(n+1))/A348946(n+1)`
-/

namespace A348947.P823425731035205643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) + (A348029 (n + 1) - A348945 (n + 1)) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348947.P823425731035205643

namespace A348947

/-- `(A034448(n+1)+A348029(n+1)-A348945(n+1))/A348946(n+1)` -/
def P823425731035205643.Spec : Prop :=
  ∀ n, P823425731035205643.a n = (A348947 (n + 1) : ℚ)

end A348947

/-! ## A348947.P14101417398807711412

`(A348945(n+1)+A216627(A000124(n)))/A348946(n+1)`
-/

namespace A348947.P14101417398807711412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348945 (n + 1) + A216627 (A000124 n).toNat : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348947.P14101417398807711412

namespace A348947

/-- `(A348945(n+1)+A216627(A000124(n)))/A348946(n+1)` -/
def P14101417398807711412.Spec : Prop :=
  ∀ n, P14101417398807711412.a n = (A348947 (n + 1) : ℚ)

end A348947

/-!
# A348948: a(n) = sigma(n) / gcd(sigma(n), A348944(n)), where A348944 is the arithmetic mean of A003959 and A034448, and sigma is the sum of divisors function.

The programs for A348948, the canonical program `A348948.P10997058227197864734` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348948 has offset 1).

The definition of A348948 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348946, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348948.P10997058227197864734

`A000203(n+1)/A348946(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A348948

/-- `A000203(n+1)/A348946(n+1)` -/
def P10997058227197864734.Spec : Prop :=
  ∀ n, P10997058227197864734.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P1091468312050945062

`A000203(n+1)/gcd(A000203(n+1), A348944(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348948.P1091468312050945062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A348944 (n + 1)) : ℚ)

end

end A348948.P1091468312050945062

namespace A348948

/-- `A000203(n+1)/gcd(A000203(n+1), A348944(n+1))` -/
def P1091468312050945062.Spec : Prop :=
  ∀ n, P1091468312050945062.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P760667370465286810

`∑{d}[n+1, #]/A348946(n+1)`
-/

namespace A348948.P760667370465286810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P760667370465286810

namespace A348948

/-- `∑{d}[n+1, #]/A348946(n+1)` -/
def P760667370465286810.Spec : Prop :=
  ∀ n, P760667370465286810.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P137431477917318118

`abs(A143348(n+1)/A348946(n+1))`
-/

namespace A348948.P137431477917318118
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A143348 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)|

end

end A348948.P137431477917318118

namespace A348948

/-- `abs(A143348(n+1)/A348946(n+1))` -/
def P137431477917318118.Spec : Prop :=
  ∀ n, P137431477917318118.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P287096815335679708

`sqrt(A072861(n+1))/A348946(n+1)`
-/

namespace A348948.P287096815335679708
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) / (A348946 (n + 1) : ℝ)

end

end A348948.P287096815335679708

namespace A348948

/-- `sqrt(A072861(n+1))/A348946(n+1)` -/
def P287096815335679708.Spec : Prop :=
  ∀ n, P287096815335679708.a n = (A348948 (n + 1) : ℝ)

end A348948

/-! ## A348948.P12065321861514632152

`A074400(n+1)/(2*A348946(n+1))`
-/

namespace A348948.P12065321861514632152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / (2 * A348946 (n + 1) : ℚ)

end

end A348948.P12065321861514632152

namespace A348948

/-- `A074400(n+1)/(2*A348946(n+1))` -/
def P12065321861514632152.Spec : Prop :=
  ∀ n, P12065321861514632152.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P5706240220380730723

`(A048146(n+1)+A034448(n+1))/A348946(n+1)`
-/

namespace A348948.P5706240220380730723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048146 (n + 1) + A034448 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P5706240220380730723

namespace A348948

/-- `(A048146(n+1)+A034448(n+1))/A348946(n+1)` -/
def P5706240220380730723.Spec : Prop :=
  ∀ n, P5706240220380730723.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P17401698354825495324

`(A003959(n+1)-A348029(n+1))/A348946(n+1)`
-/

namespace A348948.P17401698354825495324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) - A348029 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P17401698354825495324

namespace A348948

/-- `(A003959(n+1)-A348029(n+1))/A348946(n+1)` -/
def P17401698354825495324.Spec : Prop :=
  ∀ n, P17401698354825495324.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P10365588553407360426

`(A348944(n+1)-A348945(n+1))/A348946(n+1)`
-/

namespace A348948.P10365588553407360426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) - A348945 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P10365588553407360426

namespace A348948

/-- `(A348944(n+1)-A348945(n+1))/A348946(n+1)` -/
def P10365588553407360426.Spec : Prop :=
  ∀ n, P10365588553407360426.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P12756792859565011461

`A348947(n+1)-A348945(n+1)/A348946(n+1)`
-/

namespace A348948.P12756792859565011461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348947 (n + 1) : ℚ) - (A348945 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P12756792859565011461

namespace A348948

/-- `A348947(n+1)-A348945(n+1)/A348946(n+1)` -/
def P12756792859565011461.Spec : Prop :=
  ∀ n, P12756792859565011461.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P6642419753846802326

`A000203(n+1)/A348944(n+1)*A348947(n+1)`
-/

namespace A348948.P6642419753846802326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348944 (n + 1) : ℚ) * (A348947 (n + 1) : ℚ)

end

end A348948.P6642419753846802326

namespace A348948

/-- `A000203(n+1)/A348944(n+1)*A348947(n+1)` -/
def P6642419753846802326.Spec : Prop :=
  ∀ n, P6642419753846802326.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P14124647870461872900

`A348047(n+1)*A348048(n+1)/A348946(n+1)`
-/

namespace A348948.P14124647870461872900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348047 (n + 1) * A348048 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P14124647870461872900

namespace A348948

/-- `A348047(n+1)*A348048(n+1)/A348946(n+1)` -/
def P14124647870461872900.Spec : Prop :=
  ∀ n, P14124647870461872900.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P4945246785477657310

`A348503(n+1)*A348504(n+1)/A348946(n+1)`
-/

namespace A348948.P4945246785477657310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348503 (n + 1) * A348504 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P4945246785477657310

namespace A348948

/-- `A348503(n+1)*A348504(n+1)/A348946(n+1)` -/
def P4945246785477657310.Spec : Prop :=
  ∀ n, P4945246785477657310.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P13038114672774737254

`A348984(n+1)/A348946(n+1)*A348985(n+1)`
-/

namespace A348948.P13038114672774737254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348984 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ) * (A348985 (n + 1) : ℚ)

end

end A348948.P13038114672774737254

namespace A348948

/-- `A348984(n+1)/A348946(n+1)*A348985(n+1)` -/
def P13038114672774737254.Spec : Prop :=
  ∀ n, P13038114672774737254.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P12053456883520567960

`A326065(A103517(n))/A348946(n+1)`
-/

namespace A348948.P12053456883520567960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326065 (A103517 n).toNat : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P12053456883520567960

namespace A348948

/-- `A326065(A103517(n))/A348946(n+1)` -/
def P12053456883520567960.Spec : Prop :=
  ∀ n, P12053456883520567960.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P7695874676859969700

`A239050(n+1)/A008574(A348946(n+1))`
-/

namespace A348948.P7695874676859969700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239050 (n + 1) : ℚ) / (A008574 (A348946 (n + 1)).toNat : ℚ)

end

end A348948.P7695874676859969700

namespace A348948

/-- `A239050(n+1)/A008574(A348946(n+1))` -/
def P7695874676859969700.Spec : Prop :=
  ∀ n, P7695874676859969700.a n = (A348948 (n + 1) : ℚ)

end A348948

/-! ## A348948.P3693882969075476483

`A004525(A074400(n+1)/A348946(n+1))`
-/

namespace A348948.P3693882969075476483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (SequenceMachineLib.roundAway ((A074400 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ))).toNat

end

end A348948.P3693882969075476483

namespace A348948

/-- `A004525(A074400(n+1)/A348946(n+1))` -/
def P3693882969075476483.Spec : Prop :=
  ∀ n, P3693882969075476483.a n = A348948 (n + 1)

end A348948

/-! ## A348948.P6143416689730171588

`A025480(A074400(n+1)/A348946(n+1))`
-/

namespace A348948.P6143416689730171588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (SequenceMachineLib.roundAway ((A074400 (n + 1) : ℚ) / (A348946 (n + 1) : ℚ))).toNat

end

end A348948.P6143416689730171588

namespace A348948

/-- `A025480(A074400(n+1)/A348946(n+1))` -/
def P6143416689730171588.Spec : Prop :=
  ∀ n, P6143416689730171588.a n = A348948 (n + 1)

end A348948

/-! ## A348948.P5638664363804459635

`A216627(A000124(n))/A348946(n+1)`
-/

namespace A348948.P5638664363804459635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216627 (A000124 n).toNat : ℚ) / (A348946 (n + 1) : ℚ)

end

end A348948.P5638664363804459635

namespace A348948

/-- `A216627(A000124(n))/A348946(n+1)` -/
def P5638664363804459635.Spec : Prop :=
  ∀ n, P5638664363804459635.a n = (A348948 (n + 1) : ℚ)

end A348948

/-!
# A348949: a(n) = A003959(A276086(n)), where A003959 is multiplicative with a(p^e) = (p+1)^e, and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348949, the canonical program `A348949.P12293856470781191875` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348949 has offset 0).

The definition of A348949 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348949.P17546838062986530236

`A276086(n)+A348950(n)`
-/

namespace A348949.P17546838062986530236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n + A348950 n

end

end A348949.P17546838062986530236

namespace A348949

/-- `A276086(n)+A348950(n)` -/
def P17546838062986530236.Spec : Prop :=
  ∀ n, P17546838062986530236.a n = A348949 n

end A348949

/-! ## A348949.P12293856470781191875

`A003959(A276086(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348949

/-- `A003959(A276086(n))` -/
def P12293856470781191875.Spec : Prop :=
  ∀ n, P12293856470781191875.a n = A348949 n

theorem P12293856470781191875.correct : P12293856470781191875.Spec := by
  intro n
  simp only [A348949]

end A348949

/-! ## A348949.P10288259806907021775

`A348950(n)+A351225(n)+n`
-/

namespace A348949.P10288259806907021775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + (A351225 n + (n : ℤ))

end

end A348949.P10288259806907021775

namespace A348949

/-- `A348950(n)+A351225(n)+n` -/
def P10288259806907021775.Spec : Prop :=
  ∀ n, P10288259806907021775.a n = A348949 n

end A348949

/-! ## A348949.P3317943956627311984

`A348950(n)+A328571(n)*A328572(n)`
-/

namespace A348949.P3317943956627311984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A328571 n * A328572 n

end

end A348949.P3317943956627311984

namespace A348949

/-- `A348950(n)+A328571(n)*A328572(n)` -/
def P3317943956627311984.Spec : Prop :=
  ∀ n, P3317943956627311984.a n = A348949 n

end A348949

/-! ## A348949.P103569374488761828

`A348950(n)+A327858(n)*A351231(n)`
-/

namespace A348949.P103569374488761828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A327858 n * A351231 n

end

end A348949.P103569374488761828

namespace A348949

/-- `A348950(n)+A327858(n)*A351231(n)` -/
def P103569374488761828.Spec : Prop :=
  ∀ n, P103569374488761828.a n = A348949 n

end A348949

/-! ## A348949.P377763510282133639

`A348950(n)+A346101(A289234(n))`
-/

namespace A348949.P377763510282133639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A346101 (A289234 n).toNat

end

end A348949.P377763510282133639

namespace A348949

/-- `A348950(n)+A346101(A289234(n))` -/
def P377763510282133639.Spec : Prop :=
  ∀ n, P377763510282133639.a n = A348949 n

end A348949

/-! ## A348949.P3691014569585331303

`A328476(n)+A348950(n)+A328580(n)`
-/

namespace A348949.P3691014569585331303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328476 n + (A348950 n + A328580 n)

end

end A348949.P3691014569585331303

namespace A348949

/-- `A328476(n)+A348950(n)+A328580(n)` -/
def P3691014569585331303.Spec : Prop :=
  ∀ n, P3691014569585331303.a n = A348949 n

/-- Found by the tactic `unfold_references`. -/
theorem P3691014569585331303.correct : P3691014569585331303.Spec := by
  intro n
  simp only [A348949, Nat.add_sub_cancel, A348949.P3691014569585331303.a, A348949.P12293856470781191875.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A276086, A276086.P2628529171982043184.a, A328476, A328476.P13889086448788800309.a, A328580, A328580.P10440689403543205284.a, A348950, A348950.P17893735188543256066.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002110, A002110.P13704446489392701398.a, A014963, A014963.P5975177236000282614.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A276151, A276151.P1137095965937931880.a, A328570, A328570.P10584659979539038631.a, A348507, A348507.P8468116905144779811.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053589, A053589.P322801697897240214.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A257993, A257993.P18260690725132556195.a, A326810, A326810.P2710750494919610109.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348949

/-! ## A348949.P17088205503182214982

`A348950(n)+A328624(A328626(n))`
-/

namespace A348949.P17088205503182214982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A328624 (A328626 n).toNat

end

end A348949.P17088205503182214982

namespace A348949

/-- `A348950(n)+A328624(A328626(n))` -/
def P17088205503182214982.Spec : Prop :=
  ∀ n, P17088205503182214982.a n = A348949 n

end A348949

/-! ## A348949.P5095487764780040544

`A348950(n)+A328627(A328625(n))`
-/

namespace A348949.P5095487764780040544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A328627 (A328625 n).toNat

end

end A348949.P5095487764780040544

namespace A348949

/-- `A348950(n)+A328627(A328625(n))` -/
def P5095487764780040544.Spec : Prop :=
  ∀ n, P5095487764780040544.a n = A348949 n

end A348949

/-! ## A348949.P17236425781049695590

`A348950(n)+A054842(A049345(n))`
-/

namespace A348949.P17236425781049695590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348950 n + A054842 (A049345 n).toNat

end

end A348949.P17236425781049695590

namespace A348949

/-- `A348950(n)+A054842(A049345(n))` -/
def P17236425781049695590.Spec : Prop :=
  ∀ n, P17236425781049695590.a n = A348949 n

end A348949

/-!
# A348950: a(n) = A348507(A276086(n)), where A348507(n) = A003959(n) - n, A003959 is multiplicative with a(p^e) = (p+1)^e, and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348950, the canonical program `A348950.P17893735188543256066` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348950 has offset 0).

The definition of A348950 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348507, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348950.P16045140294854936490

`A348949(n)-A276086(n)`
-/

namespace A348950.P16045140294854936490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A276086 n

end

end A348950.P16045140294854936490

namespace A348950

/-- `A348949(n)-A276086(n)` -/
def P16045140294854936490.Spec : Prop :=
  ∀ n, P16045140294854936490.a n = A348950 n

end A348950

/-! ## A348950.P17893735188543256066

`A348507(A276086(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348950

/-- `A348507(A276086(n))` -/
def P17893735188543256066.Spec : Prop :=
  ∀ n, P17893735188543256066.a n = A348950 n

theorem P17893735188543256066.correct : P17893735188543256066.Spec := by
  intro n
  simp only [A348950]

end A348950

/-! ## A348950.P950527413480157938

`A348949(n)-(A351225(n)+n)`
-/

namespace A348950.P950527413480157938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - (A351225 n + (n : ℤ))

end

end A348950.P950527413480157938

namespace A348950

/-- `A348949(n)-(A351225(n)+n)` -/
def P950527413480157938.Spec : Prop :=
  ∀ n, P950527413480157938.a n = A348950 n

end A348950

/-! ## A348950.P10624237799492763481

`A342016(n)+A348949(n)-A327860(n)`
-/

namespace A348950.P10624237799492763481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342016 n + (A348949 n - A327860 n)

end

end A348950.P10624237799492763481

namespace A348950

/-- `A342016(n)+A348949(n)-A327860(n)` -/
def P10624237799492763481.Spec : Prop :=
  ∀ n, P10624237799492763481.a n = A348950 n

end A348950

/-! ## A348950.P1818889233694791746

`A348949(n)-A346101(A289234(n))`
-/

namespace A348950.P1818889233694791746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A346101 (A289234 n).toNat

end

end A348950.P1818889233694791746

namespace A348950

/-- `A348949(n)-A346101(A289234(n))` -/
def P1818889233694791746.Spec : Prop :=
  ∀ n, P1818889233694791746.a n = A348950 n

end A348950

/-! ## A348950.P8573514136637112306

`A348949(n)-A328624(A328626(n))`
-/

namespace A348950.P8573514136637112306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A328624 (A328626 n).toNat

end

end A348950.P8573514136637112306

namespace A348950

/-- `A348949(n)-A328624(A328626(n))` -/
def P8573514136637112306.Spec : Prop :=
  ∀ n, P8573514136637112306.a n = A348950 n

end A348950

/-! ## A348950.P7024370445127784893

`A348949(n)-A328627(A328625(n))`
-/

namespace A348950.P7024370445127784893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A328627 (A328625 n).toNat

end

end A348950.P7024370445127784893

namespace A348950

/-- `A348949(n)-A328627(A328625(n))` -/
def P7024370445127784893.Spec : Prop :=
  ∀ n, P7024370445127784893.a n = A348950 n

end A348950

/-! ## A348950.P3131357257963320669

`∑{d}[A276086(n), A348971(#)]`
-/

namespace A348950.P3131357257963320669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A348971 d

end

end A348950.P3131357257963320669

namespace A348950

/-- `∑{d}[A276086(n), A348971(#)]` -/
def P3131357257963320669.Spec : Prop :=
  ∀ n, P3131357257963320669.a n = A348950 n

end A348950

/-!
# A348951: a(n) = Sum_{d|n, d < sqrt(n)} (-1)^(n/d).

The programs for A348951, there is no canonical definition to state claims against.
-/

/-! ## A348951.P6849495059577640426

`A333781(n+1)-A048272(n+1)`
-/

namespace A348951.P6849495059577640426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333781 (n + 1) - A048272 (n + 1)

end

end A348951.P6849495059577640426

/-! ## A348951.P1296186405947804317

`A258998(n+1)-A348515(n+1)`
-/

namespace A348951.P1296186405947804317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258998 (n + 1) - A348515 (n + 1)

end

end A348951.P1296186405947804317

/-! ## A348951.P258453500947327173

`A056924(n+1)-2*A341594(n+1)`
-/

namespace A348951.P258453500947327173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (n + 1) - 2 * A341594 (n + 1)

end

end A348951.P258453500947327173

/-! ## A348951.P6340765830448517279

`A048272(n+1)%2-A348515(n+1)`
-/

namespace A348951.P6340765830448517279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048272 (n + 1)) 2 - A348515 (n + 1)

end

end A348951.P6340765830448517279

/-! ## A348951.P774633775335078954

`Δ[A000034(A000196(n))]-A348515(n+1)`
-/

namespace A348951.P774633775335078954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A000196 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A348515 (n + 1)

end

end A348951.P774633775335078954

/-! ## A348951.P3334366283495743232

`A056924(n+1)-A005843(A341594(n+1))`
-/

namespace A348951.P3334366283495743232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (n + 1) - A005843 (A341594 (n + 1)).toNat

end

end A348951.P3334366283495743232

/-! ## A348951.P6645542494889750438

`A010052(n+1)*A033999(n)-A348515(n+1)`
-/

namespace A348951.P6645542494889750438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (n + 1) * A033999 n - A348515 (n + 1)

end

end A348951.P6645542494889750438

/-! ## A348951.P9622212055068189306

`A333781(n+1)-(A348515(n+1)+A333809(n+1))`
-/

namespace A348951.P9622212055068189306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333781 (n + 1) - (A348515 (n + 1) + A333809 (n + 1))

end

end A348951.P9622212055068189306

/-! ## A348951.P4939709561069721922

`A258998(n+1)+A333809(n+1)-A048272(n+1)`
-/

namespace A348951.P4939709561069721922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258998 (n + 1) + (A333809 (n + 1) - A048272 (n + 1))

end

end A348951.P4939709561069721922

/-!
# A348952: a(n) = -Sum_{d|n, d < sqrt(n)} (-1)^(d + n/d).

The programs for A348952, the canonical program `A348952.P11377291942820923715` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348952 has offset 1).

The definition of A348952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348952.P11377291942820923715

`A010052(n+1)-A305152(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A348952

/-- `A010052(n+1)-A305152(n+1)` -/
def P11377291942820923715.Spec : Prop :=
  ∀ n, P11377291942820923715.a n = A348952 (n + 1)

theorem P11377291942820923715.correct : P11377291942820923715.Spec := by
  intro n
  simp only [A348952, Nat.add_sub_cancel]

end A348952

/-! ## A348952.P10899834542002696670

`(A010052(n+1)-A228441(n+1))/2`
-/

namespace A348952.P10899834542002696670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010052 (n + 1) - A228441 (n + 1) : ℚ) / 2

end

end A348952.P10899834542002696670

namespace A348952

/-- `(A010052(n+1)-A228441(n+1))/2` -/
def P10899834542002696670.Spec : Prop :=
  ∀ n, P10899834542002696670.a n = (A348952 (n + 1) : ℚ)

end A348952

/-! ## A348952.P18410387078002243650

`-floor(A228441(1+n)/2)`
-/

namespace A348952.P18410387078002243650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌊(A228441 (1 + n) : ℚ) / 2⌋

end

end A348952.P18410387078002243650

namespace A348952

/-- `-floor(A228441(1+n)/2)` -/
def P18410387078002243650.Spec : Prop :=
  ∀ n, P18410387078002243650.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P15240473494337040392

`char[(n-1)*(n+1)]-A305152(n+1)`
-/

namespace A348952.P15240473494337040392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (n + 1 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A305152 (n + 1)

end

end A348952.P15240473494337040392

namespace A348952

/-- `char[(n-1)*(n+1)]-A305152(n+1)` -/
def P15240473494337040392.Spec : Prop :=
  ∀ n, P15240473494337040392.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P159926949497555147

`A038548(n+1)-A112329(n+1)`
-/

namespace A348952.P159926949497555147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1) - A112329 (n + 1)

end

end A348952.P159926949497555147

namespace A348952

/-- `A038548(n+1)-A112329(n+1)` -/
def P159926949497555147.Spec : Prop :=
  ∀ n, P159926949497555147.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P3403035799421179534

`A305152(n+1)-A228441(n+1)`
-/

namespace A348952.P3403035799421179534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305152 (n + 1) - A228441 (n + 1)

end

end A348952.P3403035799421179534

namespace A348952

/-- `A305152(n+1)-A228441(n+1)` -/
def P3403035799421179534.Spec : Prop :=
  ∀ n, P3403035799421179534.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P9845925225461265523

`A038548(n+1)-abs(A048272(n+1))`
-/

namespace A348952.P9845925225461265523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1) - |A048272 (n + 1)|

end

end A348952.P9845925225461265523

namespace A348952

/-- `A038548(n+1)-abs(A048272(n+1))` -/
def P9845925225461265523.Spec : Prop :=
  ∀ n, P9845925225461265523.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P4026945005595814167

`A056924(n+1)-2*A100073(n+1)`
-/

namespace A348952.P4026945005595814167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (n + 1) - 2 * A100073 (n + 1)

end

end A348952.P4026945005595814167

namespace A348952

/-- `A056924(n+1)-2*A100073(n+1)` -/
def P4026945005595814167.Spec : Prop :=
  ∀ n, P4026945005595814167.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P3584674779443020825

`A000196(n+1)-(A305152(n+1)+A000196(n))`
-/

namespace A348952.P3584674779443020825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (n + 1) - (A305152 (n + 1) + A000196 n)

end

end A348952.P3584674779443020825

namespace A348952

/-- `A000196(n+1)-(A305152(n+1)+A000196(n))` -/
def P3584674779443020825.Spec : Prop :=
  ∀ n, P3584674779443020825.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P15498768583743898390

`A038548(n+1)-(A100073(n+1)+A034178(n+1))`
-/

namespace A348952.P15498768583743898390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1) - (A100073 (n + 1) + A034178 (n + 1))

end

end A348952.P15498768583743898390

namespace A348952

/-- `A038548(n+1)-(A100073(n+1)+A034178(n+1))` -/
def P15498768583743898390.Spec : Prop :=
  ∀ n, P15498768583743898390.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P5454189118053389381

`A220400(A008574(n+1))-A112329(n+1)`
-/

namespace A348952.P5454189118053389381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220400 (A008574 (n + 1)).toNat - A112329 (n + 1)

end

end A348952.P5454189118053389381

namespace A348952

/-- `A220400(A008574(n+1))-A112329(n+1)` -/
def P5454189118053389381.Spec : Prop :=
  ∀ n, P5454189118053389381.a n = A348952 (n + 1)

end A348952

/-! ## A348952.P15796926050996611927

`A220400(A008586(n+1))-A112329(n+1)`
-/

namespace A348952.P15796926050996611927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220400 (A008586 (n + 1)).toNat - A112329 (n + 1)

end

end A348952.P15796926050996611927

namespace A348952

/-- `A220400(A008586(n+1))-A112329(n+1)` -/
def P15796926050996611927.Spec : Prop :=
  ∀ n, P15796926050996611927.a n = A348952 (n + 1)

end A348952

/-!
# A348953: a(n) = -Sum_{d|n, d < sqrt(n)} (-1)^(d + n/d) * d.

The programs for A348953, there is no canonical definition to state claims against.
-/

/-! ## A348953.P17652461663936249815

`A037213(n+1)-A348608(n+1)`
-/

namespace A348953.P17652461663936249815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) - A348608 (n + 1)

end

end A348953.P17652461663936249815

/-! ## A348953.P9720991917825698647

`Δ[A000217(A000196(n))]-A348608(n+1)`
-/

namespace A348953.P9720991917825698647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000196 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A348608 (n + 1)

end

end A348953.P9720991917825698647

/-! ## A348953.P15782157396329300001

`A066839(n+1)-(A348608(n+1)+A070039(n+1))`
-/

namespace A348953.P15782157396329300001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066839 (n + 1) - (A348608 (n + 1) + A070039 (n + 1))

end

end A348953.P15782157396329300001

/-! ## A348953.P5198580860845307561

`A070038(n+1)-(A348608(n+1)+A238535(n+1))`
-/

namespace A348953.P5198580860845307561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070038 (n + 1) - (A348608 (n + 1) + A238535 (n + 1))

end

end A348953.P5198580860845307561

/-! ## A348953.P17729604192445779345

`2*A070038(n+1)-A079667(n+1)-(A348608(n+1)+A272027(n+1)/3)`
-/

namespace A348953.P17729604192445779345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A070038 (n + 1) - A079667 (n + 1) : ℚ) - ((A348608 (n + 1) : ℚ) + (A272027 (n + 1) : ℚ) / 3)

end

end A348953.P17729604192445779345

/-! ## A348953.P14786814089560343936

`A224777(A000124(n))-A348608(n+1)`
-/

namespace A348953.P14786814089560343936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224777 (A000124 n).toNat - A348608 (n + 1)

end

end A348953.P14786814089560343936

/-!
# A348954: a(n) = Sum_{d|n, d < sqrt(n)} (-1)^(n/d) * d.

The programs for A348954, there is no canonical definition to state claims against.
-/

/-! ## A348954.P15991051091640211812

`A333782(n+1)-(A348660(n+1)+A333810(n+1))`
-/

namespace A348954.P15991051091640211812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333782 (n + 1) - (A348660 (n + 1) + A333810 (n + 1))

end

end A348954.P15991051091640211812

/-! ## A348954.P429724780189406081

`-(A348660(n+1)%A128502(n))`
-/

namespace A348954.P429724780189406081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (A348660 (n + 1)) (A128502 n)

end

end A348954.P429724780189406081

/-!
# A348955: a(1) = 1; a(n) = Sum_{d|n, d <= sqrt(n)} a(d)^2.

The programs for A348955, there is no canonical definition to state claims against.
-/

/-! ## A348955.P7044362703174819748

`A046660(A072499(n+1)²)+1`
-/

namespace A348955.P7044362703174819748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A072499 (n + 1) ^ 2).toNat + 1

end

end A348955.P7044362703174819748

/-! ## A348955.P9760285778664076380

`A349326(A072499(n+1)²)+1`
-/

namespace A348955.P9760285778664076380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349326 (A072499 (n + 1) ^ 2).toNat + 1

end

end A348955.P9760285778664076380

/-! ## A348955.P8718769021464762365

`A000005(A162510(A072499(n+1)²))`
-/

namespace A348955.P8718769021464762365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A162510 (A072499 (n + 1) ^ 2).toNat).toNat

end

end A348955.P8718769021464762365

/-! ## A348955.P8984026843697448096

`∑{d}[A162510(A072499(n+1)²), A083312(#)]`
-/

namespace A348955.P8984026843697448096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162510 (A072499 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A083312 d

end

end A348955.P8984026843697448096

/-! ## A348955.P5193380862048123720

`A346018(A332031(n+1))`
-/

namespace A348955.P5193380862048123720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346018 (A332031 (n + 1)).toNat

end

end A348955.P5193380862048123720

/-!
# A348956: a(0) = 1; a(n) = Sum_{d|n, d < n} (-1)^(n/d + 1) * a(d - 1).

The programs for A348956, there is no canonical definition to state claims against.
-/

/-! ## A348956.P13713686745857318898

`Δ[A099475(∑[A326117(n)])]`
-/

namespace A348956.P13713686745857318898
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326117 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099475 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A348956.P13713686745857318898

/-! ## A348956.P7793402366591100672

`A353329(A352912(n+1))-A317531(n+1)`
-/

namespace A348956.P7793402366591100672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353329 (A352912 (n + 1)).toNat - A317531 (n + 1)

end

end A348956.P7793402366591100672

/-! ## A348956.P4672435252211769361

`Δ[A153246(A342089(n+1)+n)]`
-/

namespace A348956.P4672435252211769361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153246 (A342089 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A348956.P4672435252211769361

/-! ## A348956.P15860446543949485795

`Δ[A279497(A043333(n+1)+A061848(n+3))]`
-/

namespace A348956.P15860446543949485795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279497 (A043333 (n + 1) + A061848 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A348956.P15860446543949485795

/-! ## A348956.P16107783875676156059

`A071450(n+1)-A001221(A018044(n))`
-/

namespace A348956.P16107783875676156059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071450 (n + 1) - A001221 (A018044 n).toNat

end

end A348956.P16107783875676156059

/-!
# A348957: G.f. A(x) satisfies A(x) = (1 + x * A(-x)) / (1 - x * A(x)).

The programs for A348957, there is no canonical definition to state claims against.
-/

/-! ## A348957.P10591658624095109381

`A143555(n)-(-1)^n*a(n-1)` with `a(0)=1`
-/

namespace A348957.P10591658624095109381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A143555 n - (-1) ^ n * a (n - 1)

end

end A348957.P10591658624095109381

/-! ## A348957.P8300691965478691898

`A350944(A192490(n+1)+A167936(n))`
-/

namespace A348957.P8300691965478691898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350944 (A192490 (n + 1) + A167936 n).toNat

end

end A348957.P8300691965478691898

/-! ## A348957.P9308376100783576807

`A204890(or(A158691(n), A205845(n+1)))`
-/

namespace A348957.P9308376100783576807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204890 (Int.lor (A158691 n) (A205845 (n + 1))).toNat

end

end A348957.P9308376100783576807

/-!
# A348958: Triangular array read by rows. T(n,k) = A002884(n)/A002884(n-k)*2^((n-k)(n-k-1)), n>=0, 0<=k<=n.

The programs for A348958, the canonical program `A348958.P12427281611336609928` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348958 has offset 0).

The definition of A348958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348958.P12427281611336609928

`A002884(row(n))/A002884(row(n)-col(n))*2^((row(n)-col(n))*(row(n)-col(n)-1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A348958

/-- `A002884(row(n))/A002884(row(n)-col(n))*2^((row(n)-col(n))*(row(n)-col(n)-1))` -/
def P12427281611336609928.Spec : Prop :=
  ∀ n, P12427281611336609928.a n = (A348958 n : ℚ)

end A348958

/-! ## A348958.P8797416292116191432

`A385355(A061579(n))`
-/

namespace A348958.P8797416292116191432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385355 (A061579 n).toNat

end

end A348958.P8797416292116191432

namespace A348958

/-- `A385355(A061579(n))` -/
def P8797416292116191432.Spec : Prop :=
  ∀ n, P8797416292116191432.a n = A348958 n

end A348958

/-! ## A348958.P14321329966149070861

`A296548(n)*A349545(n)`
-/

namespace A348958.P14321329966149070861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296548 n * A349545 n

end

end A348958.P14321329966149070861

namespace A348958

/-- `A296548(n)*A349545(n)` -/
def P14321329966149070861.Spec : Prop :=
  ∀ n, P14321329966149070861.a n = A348958 n

end A348958

/-! ## A348958.P4682535641296625492

`A022166(n)*A117401(n)*A349545(n)`
-/

namespace A348958.P4682535641296625492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n * A117401 n * A349545 n

end

end A348958.P4682535641296625492

namespace A348958

/-- `A022166(n)*A117401(n)*A349545(n)` -/
def P4682535641296625492.Spec : Prop :=
  ∀ n, P4682535641296625492.a n = A348958 n

end A348958

/-! ## A348958.P12882489456782094492

`lcm(A117401(n)*A349545(n), A288853(n))`
-/

namespace A348958.P12882489456782094492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A117401 n * A349545 n) (A288853 n)

end

end A348958.P12882489456782094492

namespace A348958

/-- `lcm(A117401(n)*A349545(n), A288853(n))` -/
def P12882489456782094492.Spec : Prop :=
  ∀ n, (P12882489456782094492.a n : ℤ) = A348958 n

end A348958

/-!
# A348959: Childless terminal Wiener index of the rooted tree with Matula-Goebel number n.

The programs for A348959, there is no canonical definition to state claims against.
-/

/-! ## A348959.P17595288807628353035

`A196055(A288469(n+1))`
-/

namespace A348959.P17595288807628353035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196055 (A288469 (n + 1)).toNat

end

end A348959.P17595288807628353035

/-! ## A348959.P15411941186827441259

`A196055(n+1)-A196048(A089026(n+1))`
-/

namespace A348959.P15411941186827441259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196055 (n + 1) - A196048 (A089026 (n + 1)).toNat

end

end A348959.P15411941186827441259

/-! ## A348959.P16370464840740897306

`A196055(n+1)-A010051(n+1)*A196048(n+1)`
-/

namespace A348959.P16370464840740897306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196055 (n + 1) - A010051 (n + 1) * A196048 (n + 1)

end

end A348959.P16370464840740897306

/-! ## A348959.P8587337105868407096

`A196055(A000040(n+1))-A196048(A000040(n+1))`
-/

namespace A348959.P8587337105868407096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196055 (A000040 (n + 1)).toNat - A196048 (A000040 (n + 1)).toNat

end

end A348959.P8587337105868407096

/-! ## A348959.P1194048719047754122

`A317440(A250120(n)+A070187(n+1))%(n+1)`
-/

namespace A348959.P1194048719047754122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317440 (A250120 n + A070187 (n + 1)).toNat) (n + 1 : ℤ)

end

end A348959.P1194048719047754122

/-!
# A348960: a(n) = floor(log_10(Pi*n!)).

The programs for A348960, there is no canonical definition to state claims against.
-/

/-! ## A348960.P4085814916252097086

`∑{digits}[n*a(n-1), A036370(#)]-1` with `a(0)=3`
-/

namespace A348960.P4085814916252097086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A036370 x).sum - 1

end

end A348960.P4085814916252097086

/-! ## A348960.P6532258460501090805

`A137579(A286001(3*n+5))+A127034(n+1)`
-/

namespace A348960.P6532258460501090805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 (A286001 (3 * n + 5)).toNat + A127034 (n + 1)

end

end A348960.P6532258460501090805

/-! ## A348960.P13433247940061798293

`A127034(n+1)+A070109(A018128(n))`
-/

namespace A348960.P13433247940061798293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127034 (n + 1) + A070109 (A018128 n).toNat

end

end A348960.P13433247940061798293

/-! ## A348960.P16345354783579637694

`A164292(A347621(n))+A127034(n+1)`
-/

namespace A348960.P16345354783579637694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164292 (A347621 n).toNat + A127034 (n + 1)

end

end A348960.P16345354783579637694

/-! ## A348960.P14707155100023620581

`A185238(A332769(n+1))+A127034(n+1)`
-/

namespace A348960.P14707155100023620581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A332769 (n + 1)).toNat + A127034 (n + 1)

end

end A348960.P14707155100023620581

/-!
# A348961: Exponential harmonic (or e-harmonic) numbers of type 1: numbers k such that esigma(k) | k * d_e(k), where d_e(k) is the number of exponential divisors of k (A049419) and esigma(k) is their sum (A051377).

The programs for A348961, the canonical program `A348961.P8503093187257780372` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348961 has offset 1).

The definition of A348961 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 387 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348961.P8503093187257780372

`eq[1, A004736(A000190(n+1)²)]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348961

/-- `eq[1, A004736(A000190(n+1)²)]+1` -/
def P8503093187257780372.Spec : Prop :=
  ∀ n, (P8503093187257780372.a n : ℤ) = A348961 (n + 1)

theorem P8503093187257780372.correct : P8503093187257780372.Spec := by
  intro n
  simp only [A348961, Nat.add_sub_cancel]

end A348961

/-! ## A348961.P3022716304378190699

`record[A050985(A050985(n+1)*A348037(n+1))]`
-/

namespace A348961.P3022716304378190699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050985 (A050985 (n + 1) * A348037 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348961.P3022716304378190699

namespace A348961

/-- `record[A050985(A050985(n+1)*A348037(n+1))]` -/
def P3022716304378190699.Spec : Prop :=
  ∀ n, P3022716304378190699.a n = A348961 (n + 1)

end A348961

/-! ## A348961.P2136740925644835494

`record[A066990(A066990(n+1)*A348037(n+1))]`
-/

namespace A348961.P2136740925644835494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066990 (A066990 (n + 1) * A348037 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348961.P2136740925644835494

namespace A348961

/-- `record[A066990(A066990(n+1)*A348037(n+1))]` -/
def P2136740925644835494.Spec : Prop :=
  ∀ n, P2136740925644835494.a n = A348961 (n + 1)

end A348961

/-! ## A348961.P13639837219166433256

`eq[A000188(A003968(n+1)), A000190(n+1)]+1`
-/

namespace A348961.P13639837219166433256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A003968 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A348961.P13639837219166433256

namespace A348961

/-- `eq[A000188(A003968(n+1)), A000190(n+1)]+1` -/
def P13639837219166433256.Spec : Prop :=
  ∀ n, (P13639837219166433256.a n : ℤ) = A348961 (n + 1)

end A348961

/-! ## A348961.P10505315675665626400

`eq[A000188(A003968(n+1)), A003557(n+1)]+1`
-/

namespace A348961.P10505315675665626400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A003968 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A348961.P10505315675665626400

namespace A348961

/-- `eq[A000188(A003968(n+1)), A003557(n+1)]+1` -/
def P10505315675665626400.Spec : Prop :=
  ∀ n, (P10505315675665626400.a n : ℤ) = A348961 (n + 1)

end A348961

/-! ## A348961.P4265083324072352273

`record[gcd(A051377(n+1), A069782(n+1))]`
-/

namespace A348961.P4265083324072352273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051377 (n + 1)) (A069782 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348961.P4265083324072352273

namespace A348961

/-- `record[gcd(A051377(n+1), A069782(n+1))]` -/
def P4265083324072352273.Spec : Prop :=
  ∀ n, (P4265083324072352273.a n : ℤ) = A348961 (n + 1)

end A348961

/-! ## A348961.P9688552292574054254

`eq[1, A054531(A003557(n+1)²)]+1`
-/

namespace A348961.P9688552292574054254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A003557 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A348961.P9688552292574054254

namespace A348961

/-- `eq[1, A054531(A003557(n+1)²)]+1` -/
def P9688552292574054254.Spec : Prop :=
  ∀ n, (P9688552292574054254.a n : ℤ) = A348961 (n + 1)

end A348961

/-! ## A348961.P435481335411340000

`eq[1, A209278(A003557(n+1)²)]+1`
-/

namespace A348961.P435481335411340000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209278 (A003557 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A348961.P435481335411340000

namespace A348961

/-- `eq[1, A209278(A003557(n+1)²)]+1` -/
def P435481335411340000.Spec : Prop :=
  ∀ n, (P435481335411340000.a n : ℤ) = A348961 (n + 1)

end A348961

/-! ## A348961.P9851095150478362870

`filter[A360247(n+1), A353559(#)]`
-/

namespace A348961.P9851095150478362870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A348961.P9851095150478362870

namespace A348961

/-- `filter[A360247(n+1), A353559(#)]` -/
def P9851095150478362870.Spec : Prop :=
  ∀ n, P9851095150478362870.a n = A348961 (n + 1)

end A348961

/-! ## A348961.P6142280850250654430

`filter[A383106(n+1), A353559(#)]`
-/

namespace A348961.P6142280850250654430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A348961.P6142280850250654430

namespace A348961

/-- `filter[A383106(n+1), A353559(#)]` -/
def P6142280850250654430.Spec : Prop :=
  ∀ n, P6142280850250654430.a n = A348961 (n + 1)

end A348961

/-!
# A348962: Exponential harmonic numbers of type 1 (A348961) that are not squarefree.

The programs for A348962, the canonical program `A348962.P1767311607257798879` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348962 has offset 1).

The definition of A348962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A348962.P13531814709388998593

`filter[A348961(n+1), A065202(#)]`
-/

namespace A348962.P13531814709388998593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A348962.P13531814709388998593

namespace A348962

/-- `filter[A348961(n+1), A065202(#)]` -/
def P13531814709388998593.Spec : Prop :=
  ∀ n, P13531814709388998593.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P1276228164131799901

`filter[A348961(n+1), A342023(#)]`
-/

namespace A348962.P1276228164131799901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342023 (f1 j).toNat = 1) n)

end

end A348962.P1276228164131799901

namespace A348962

/-- `filter[A348961(n+1), A342023(#)]` -/
def P1276228164131799901.Spec : Prop :=
  ∀ n, P1276228164131799901.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P13623453526688464560

`filter[A348961(n+1), A342024(#)]`
-/

namespace A348962.P13623453526688464560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A348962.P13623453526688464560

namespace A348962

/-- `filter[A348961(n+1), A342024(#)]` -/
def P13623453526688464560.Spec : Prop :=
  ∀ n, P13623453526688464560.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P7108647798598033043

`filter[A348961(n+1), A353470(#)]`
-/

namespace A348962.P7108647798598033043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353470 (f1 j).toNat = 1) n)

end

end A348962.P7108647798598033043

namespace A348962

/-- `filter[A348961(n+1), A353470(#)]` -/
def P7108647798598033043.Spec : Prop :=
  ∀ n, P7108647798598033043.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P6989919936394183802

`filter[A348961(n+1), A353625(#)]`
-/

namespace A348962.P6989919936394183802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n)

end

end A348962.P6989919936394183802

namespace A348962

/-- `filter[A348961(n+1), A353625(#)]` -/
def P6989919936394183802.Spec : Prop :=
  ∀ n, P6989919936394183802.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P1767311607257798879

`filter[A348961(n+1), A353626(#)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348962

/-- `filter[A348961(n+1), A353626(#)]` -/
def P1767311607257798879.Spec : Prop :=
  ∀ n, P1767311607257798879.a n = A348962 (n + 1)

theorem P1767311607257798879.correct : P1767311607257798879.Spec := by
  intro n
  simp only [A348962, Nat.add_sub_cancel]

end A348962

/-! ## A348962.P8414330554343371877

`filter[A348961(n+1), A355447(#)]`
-/

namespace A348962.P8414330554343371877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A348962.P8414330554343371877

namespace A348962

/-- `filter[A348961(n+1), A355447(#)]` -/
def P8414330554343371877.Spec : Prop :=
  ∀ n, P8414330554343371877.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P13087994845083605130

`filter[A348961(n+1), A380454(#)]`
-/

namespace A348962.P13087994845083605130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380454 (f1 j).toNat = 1) n)

end

end A348962.P13087994845083605130

namespace A348962

/-- `filter[A348961(n+1), A380454(#)]` -/
def P13087994845083605130.Spec : Prop :=
  ∀ n, P13087994845083605130.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P539365050142237026

`filter[A348961(n+2), A087049(#)]`
-/

namespace A348962.P539365050142237026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A348962.P539365050142237026

namespace A348962

/-- `filter[A348961(n+2), A087049(#)]` -/
def P539365050142237026.Spec : Prop :=
  ∀ n, P539365050142237026.a n = A348962 (n + 1)

end A348962

/-! ## A348962.P6539490211404605505

`filter[A348961(n+1), A107078(#)]`
-/

namespace A348962.P6539490211404605505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A348962.P6539490211404605505

namespace A348962

/-- `filter[A348961(n+1), A107078(#)]` -/
def P6539490211404605505.Spec : Prop :=
  ∀ n, P6539490211404605505.a n = A348962 (n + 1)

end A348962

/-!
# A348963: a(n) is multiplicative with a(p^e) = Sum_{d|e} p^(e-d).

The programs for A348963, there is no canonical definition to state claims against.
-/

/-! ## A348963.P11372675913332957072

`A189803(n+1)%(2^∑{e}[n+1, #-1])+(n+1)/∏{p}[n+1, #]`
-/

namespace A348963.P11372675913332957072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A189803 (n + 1)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ))) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A348963.P11372675913332957072

/-! ## A348963.P18103070657175124506

`A320053(2^∑{e}[n+1, #-1])+floor(n/∏{p}[n+1, #])`
-/

namespace A348963.P18103070657175124506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320053 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ))).toNat + ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)⌋

end

end A348963.P18103070657175124506

/-! ## A348963.P8420627301388027947

`A070939(∏{e}[n+1, floor(#/2)+1]^((n+1)/∏{p}[n+1, #]))`
-/

namespace A348963.P8420627301388027947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), (⌊(Nat.factorization (f1 n) p : ℚ) / 2⌋ + 1) : ℤ) : ℝ) ^ ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) : ℝ))).toNat

end

end A348963.P8420627301388027947

/-! ## A348963.P15155964904078111802

`A113473(A046951(n+1)^((n+1)/∏{p}[n+1, #]))`
-/

namespace A348963.P15155964904078111802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (SequenceMachineLib.roundAway ((A046951 (n + 1) : ℝ) ^ ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) : ℝ))).toNat

end

end A348963.P15155964904078111802

/-! ## A348963.P3570741237688159988

`A000005((2^∑{e}[n+1, val(#!, 2)])^A000189(n+1))`
-/

namespace A348963.P3570741237688159988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2) : ℚ) ^ (A000189 (n + 1) : ℤ))).toNat

end

end A348963.P3570741237688159988

/-!
# A348964: Exponential harmonic (or e-harmonic) numbers of type 2: numbers k such that the harmonic mean of the exponential divisors of k is an integer.

The programs for A348964, there is no canonical definition to state claims against.
-/

/-! ## A348964.P6973958011789635415

`∪[A005117(n+1), A348965(n+1)]`
-/

namespace A348964.P6973958011789635415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A348964.P6973958011789635415

/-! ## A348964.P11543859684924377121

`∪[A348965(n+1), A349019(n+1)]`
-/

namespace A348964.P11543859684924377121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A348964.P11543859684924377121

/-! ## A348964.P8371277068478320552

`∪[record[A007913(n+1)], A348965(n+1)]`
-/

namespace A348964.P8371277068478320552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A348964.P8371277068478320552

/-! ## A348964.P4317492654978440486

`∪[record[A007947(n+1)], A348965(n+1)]`
-/

namespace A348964.P4317492654978440486
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A348964.P4317492654978440486

/-! ## A348964.P3383083408476343232

`∪[record[(n+1)*A008683(2*n+1-n)²], A348965(n+1)]`
-/

namespace A348964.P3383083408476343232
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008683 (2 * n + 1 - n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A348964.P3383083408476343232

/-! ## A348964.P13399276137332684800

`or(A014707(A196222(n)), A349026(n+1))`
-/

namespace A348964.P13399276137332684800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014707 (A196222 n).toNat) (A349026 (n + 1))

end

end A348964.P13399276137332684800

/-! ## A348964.P2467694140391939844

`or(A102683(A196222(n)²), A349026(n+1))`
-/

namespace A348964.P2467694140391939844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A102683 (A196222 n ^ 2).toNat) (A349026 (n + 1))

end

end A348964.P2467694140391939844

/-!
# A348965: Exponential harmonic numbers of type 2 that are not squarefree.

The programs for A348965, there is no canonical definition to state claims against.
-/

/-! ## A348965.P15296839690625764446

`filter[A348964(1+n), A355447(#)]`
-/

namespace A348965.P15296839690625764446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A348965.P15296839690625764446

/-! ## A348965.P4433345503638964687

`filter[A348964(2+n), A087049(#)]`
-/

namespace A348965.P4433345503638964687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A348965.P4433345503638964687

/-! ## A348965.P10235419058206127421

`∩[A013929(n+1), A348964(n+1)]`
-/

namespace A348965.P10235419058206127421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P10235419058206127421

/-! ## A348965.P9969127511871817055

`∩[A080756(n+1), A348964(n+1)]`
-/

namespace A348965.P9969127511871817055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P9969127511871817055

/-! ## A348965.P6346528735613749230

`∩[A126706(n+1), A348964(n+1)]`
-/

namespace A348965.P6346528735613749230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P6346528735613749230

/-! ## A348965.P12781056826598164399

`∩[A284342(n+1), A348964(n+1)]`
-/

namespace A348965.P12781056826598164399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P12781056826598164399

/-! ## A348965.P16227382953560051947

`∩[A348964(n+5), A078147(n)+a(n-1)]` with `a(0)=4`
-/

namespace A348965.P16227382953560051947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A078147 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P16227382953560051947

/-! ## A348965.P9386476342926016892

`∩[A015049(n+1)*A087050(n+1), A348964(n+1)]`
-/

namespace A348965.P9386476342926016892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015049 (n + 1) * A087050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A348965.P9386476342926016892

/-! ## A348965.P748854561616831803

`filter[A348964(n+1), A107078(#)]`
-/

namespace A348965.P748854561616831803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348964 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A348965.P748854561616831803

/-!
# A348966: Variation on the Inventory Sequence A342585: record the number of occurrences of the pair sum of all adjacent terms until 0 is recorded, then restart the count from 0. Start with a(0) = 0. See the Comments.

The programs for A348966, there is no canonical definition to state claims against.
-/

/-! ## A348966.P695414257704789885

`A057427(A304638(n+1))*A317988(n+1)`
-/

namespace A348966.P695414257704789885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A304638 (n + 1)).toNat * A317988 (n + 1)

end

end A348966.P695414257704789885

/-! ## A348966.P7773698127881660688

`A317988(n+1)%A263152(A281296(n+4)+1)`
-/

namespace A348966.P7773698127881660688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317988 (n + 1)) (A263152 (A281296 (n + 4) + 1).toNat)

end

end A348966.P7773698127881660688

/-! ## A348966.P13568816009837021849

`A255517(lt[A246169(3*n+13), A227819(4*n+9)])`
-/

namespace A348966.P13568816009837021849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246169 (3 * n + 13 + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227819 (4 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255517 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A348966.P13568816009837021849

/-! ## A348966.P8482370092452168357

`A228050(n+2)%A007895(A225171(n+1))`
-/

namespace A348966.P8482370092452168357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228050 (n + 2)) (A007895 (A225171 (n + 1)).toNat)

end

end A348966.P8482370092452168357

/-! ## A348966.P6709350394506463214

`A237593(n+1)+A073097(A346380(n))`
-/

namespace A348966.P6709350394506463214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237593 (n + 1) + A073097 (A346380 n).toNat

end

end A348966.P6709350394506463214

/-!
# A348967: Variation on the Inventory Sequence A342585: record the number of occurrences of the pair difference of all adjacent terms until 0 is recorded, then restart the count from 0. Start with a(0) = 0. See the Comments.

The programs for A348967, there is no canonical definition to state claims against.
-/

/-! ## A348967.P236176042701891403

`A054991(A110681(n+1))`
-/

namespace A348967.P236176042701891403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054991 (A110681 (n + 1)).toNat

end

end A348967.P236176042701891403

/-! ## A348967.P12953922099330730759

`A136568(A111544(n+1))`
-/

namespace A348967.P12953922099330730759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136568 (A111544 (n + 1)).toNat

end

end A348967.P12953922099330730759

/-! ## A348967.P7273420072609430203

`A363455(A103240(n+2))`
-/

namespace A348967.P7273420072609430203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363455 (A103240 (n + 2)).toNat

end

end A348967.P7273420072609430203

/-! ## A348967.P9508802611552573420

`A276167(A317674(n+2))`
-/

namespace A348967.P9508802611552573420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276167 (A317674 (n + 2)).toNat

end

end A348967.P9508802611552573420

/-! ## A348967.P18324138728911738909

`∑{e}[A063114(A168422(n+1))-1, #]`
-/

namespace A348967.P18324138728911738909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063114 (A168422 (n + 1)).toNat - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A348967.P18324138728911738909

/-!
# A348968: a(n) = gcd(n, A099377(n)), where A099377(n) is the numerator of the harmonic mean of the divisors of n.

The programs for A348968, the canonical program `A348968.P179748498785656082` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348968 has offset 1).

The definition of A348968 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A099377, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348968.P17971233082425560369

`(n+1)/A348969(n+1)`
-/

namespace A348968.P17971233082425560369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A348969 (n + 1) : ℚ)

end

end A348968.P17971233082425560369

namespace A348968

/-- `(n+1)/A348969(n+1)` -/
def P17971233082425560369.Spec : Prop :=
  ∀ n, P17971233082425560369.a n = (A348968 (n + 1) : ℚ)

end A348968

/-! ## A348968.P179748498785656082

`gcd(n+1, A099377(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348968

/-- `gcd(n+1, A099377(n+1))` -/
def P179748498785656082.Spec : Prop :=
  ∀ n, (P179748498785656082.a n : ℤ) = A348968 (n + 1)

theorem P179748498785656082.correct : P179748498785656082.Spec := by
  intro n
  simp only [A348968, Nat.add_sub_cancel]

end A348968

/-! ## A348968.P10958581516572352134

`gcd(n+1, A348510(n+1))`
-/

namespace A348968.P10958581516572352134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A348510 (n + 1))

end

end A348968.P10958581516572352134

namespace A348968

/-- `gcd(n+1, A348510(n+1))` -/
def P10958581516572352134.Spec : Prop :=
  ∀ n, (P10958581516572352134.a n : ℤ) = A348968 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10958581516572352134.correct : P10958581516572352134.Spec := by
  sequence_tactic Tactics.window7_closers_references [A348968] [A348968.P10958581516572352134.a, A348968.P179748498785656082.a] [A099377, A099377.P14121756677025909477.a, A348510, A348510.P9117605113874141124.a, A038040, A038040.P16512896840577774730.a, A324121, A324121.P5058798757553332466.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A348968

/-! ## A348968.P9124505196003160058

`A099377(n+1)/A057021(n+1)`
-/

namespace A348968.P9124505196003160058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099377 (n + 1) : ℚ) / (A057021 (n + 1) : ℚ)

end

end A348968.P9124505196003160058

namespace A348968

/-- `A099377(n+1)/A057021(n+1)` -/
def P9124505196003160058.Spec : Prop :=
  ∀ n, P9124505196003160058.a n = (A348968 (n + 1) : ℚ)

end A348968

/-! ## A348968.P10424504043816600291

`(n+1)/gcd(A057020(n+1), A153152(n))`
-/

namespace A348968.P10424504043816600291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A057020 (n + 1)) (A153152 n) : ℚ)

end

end A348968.P10424504043816600291

namespace A348968

/-- `(n+1)/gcd(A057020(n+1), A153152(n))` -/
def P10424504043816600291.Spec : Prop :=
  ∀ n, P10424504043816600291.a n = (A348968 (n + 1) : ℚ)

end A348968

/-! ## A348968.P8378482230392699346

`A234575(A348969(n+1)+∑[n])`
-/

namespace A348968.P8378482230392699346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A348969 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A348968.P8378482230392699346

namespace A348968

/-- `A234575(A348969(n+1)+∑[n])` -/
def P8378482230392699346.Spec : Prop :=
  ∀ n, P8378482230392699346.a n = A348968 (n + 1)

end A348968

/-!
# A348969: a(n) = n / gcd(n, A099377(n)).

The programs for A348969, the canonical program `A348969.P3434171516532769019` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348969 has offset 1).

The definition of A348969 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348968, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348969.P3434171516532769019

`(n+1)/A348968(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348969

/-- `(n+1)/A348968(n+1)` -/
def P3434171516532769019.Spec : Prop :=
  ∀ n, P3434171516532769019.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P10415695897454632589

`(n+1)/gcd(n+1, A099377(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348969.P10415695897454632589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A099377 (n + 1)) : ℚ)

end

end A348969.P10415695897454632589

namespace A348969

/-- `(n+1)/gcd(n+1, A099377(n+1))` -/
def P10415695897454632589.Spec : Prop :=
  ∀ n, P10415695897454632589.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P15634469958934392307

`gcd(1+n, A057020(n+1))`
-/

namespace A348969.P15634469958934392307
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A057020 (n + 1))

end

end A348969.P15634469958934392307

namespace A348969

/-- `gcd(1+n, A057020(n+1))` -/
def P15634469958934392307.Spec : Prop :=
  ∀ n, (P15634469958934392307.a n : ℤ) = A348969 (n + 1)

end A348969

/-! ## A348969.P6576245099965439248

`(n+1)/gcd(1-(n-2*n), A348510(n+1))`
-/

namespace A348969.P6576245099965439248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (1 - ((n : ℤ) - (2 * n : ℤ))) (A348510 (n + 1)) : ℚ)

end

end A348969.P6576245099965439248

namespace A348969

/-- `(n+1)/gcd(1-(n-2*n), A348510(n+1))` -/
def P6576245099965439248.Spec : Prop :=
  ∀ n, P6576245099965439248.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P1206859165228189833

`gcd(A057020(n+1), A131738(n))`
-/

namespace A348969.P1206859165228189833
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A057020 (n + 1)) (A131738 n)

end

end A348969.P1206859165228189833

namespace A348969

/-- `gcd(A057020(n+1), A131738(n))` -/
def P1206859165228189833.Spec : Prop :=
  ∀ n, (P1206859165228189833.a n : ℤ) = A348969 (n + 1)

end A348969

/-! ## A348969.P8727671183703979310

`A057020(n+1)/A099378(n+1)`
-/

namespace A348969.P8727671183703979310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057020 (n + 1) : ℚ) / (A099378 (n + 1) : ℚ)

end

end A348969.P8727671183703979310

namespace A348969

/-- `A057020(n+1)/A099378(n+1)` -/
def P8727671183703979310.Spec : Prop :=
  ∀ n, P8727671183703979310.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P9678368642028141759

`A324121(n+1)/A009205(n+1)`
-/

namespace A348969.P9678368642028141759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324121 (n + 1) : ℚ) / (A009205 (n + 1) : ℚ)

end

end A348969.P9678368642028141759

namespace A348969

/-- `A324121(n+1)/A009205(n+1)` -/
def P9678368642028141759.Spec : Prop :=
  ∀ n, P9678368642028141759.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P13116212271604473549

`(n+1)*A057021(n+1)/A099377(n+1)`
-/

namespace A348969.P13116212271604473549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A057021 (n + 1) : ℚ) / (A099377 (n + 1) : ℚ))

end

end A348969.P13116212271604473549

namespace A348969

/-- `(n+1)*A057021(n+1)/A099377(n+1)` -/
def P13116212271604473549.Spec : Prop :=
  ∀ n, P13116212271604473549.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P12885928222364505393

`A324121(n+1)/gcd(A000005(n+1), ∑{d}[n+1, #])`
-/

namespace A348969.P12885928222364505393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324121 (n + 1) : ℚ) / (Int.gcd (A000005 (n + 1)) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) : ℚ)

end

end A348969.P12885928222364505393

namespace A348969

/-- `A324121(n+1)/gcd(A000005(n+1), ∑{d}[n+1, #])` -/
def P12885928222364505393.Spec : Prop :=
  ∀ n, P12885928222364505393.a n = (A348969 (n + 1) : ℚ)

end A348969

/-! ## A348969.P14538478262204805052

`A324121(n+1)/gcd(A000005(n+1), A000203(n+1))`
-/

namespace A348969.P14538478262204805052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324121 (n + 1) : ℚ) / (Int.gcd (A000005 (n + 1)) (A000203 (n + 1)) : ℚ)

end

end A348969.P14538478262204805052

namespace A348969

/-- `A324121(n+1)/gcd(A000005(n+1), A000203(n+1))` -/
def P14538478262204805052.Spec : Prop :=
  ∀ n, P14538478262204805052.a n = (A348969 (n + 1) : ℚ)

end A348969

/-!
# A348970: a(n) = A003959(n) - A129283(n), where A003959 is multiplicative with a(p^e) = (p+1)^e and A129283(n) is sum of n and its arithmetic derivative.

The programs for A348970, the canonical program `A348970.P15142957412835109765` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348970 has offset 1).

The definition of A348970 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348970.P15142957412835109765

`A003959(n+1)-A129283(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348970

/-- `A003959(n+1)-A129283(n+1)` -/
def P15142957412835109765.Spec : Prop :=
  ∀ n, P15142957412835109765.a n = A348970 (n + 1)

theorem P15142957412835109765.correct : P15142957412835109765.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel]

end A348970

/-! ## A348970.P16229421281866914847

`A348507(n+1)-A003415(n+1)`
-/

namespace A348970.P16229421281866914847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1) - A003415 (n + 1)

end

end A348970.P16229421281866914847

namespace A348970

/-- `A348507(n+1)-A003415(n+1)` -/
def P16229421281866914847.Spec : Prop :=
  ∀ n, P16229421281866914847.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16229421281866914847.correct : P16229421281866914847.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P16229421281866914847.a, A348970.P15142957412835109765.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P9872609502105985313

`A348029(n+1)-A211991(n+1)`
-/

namespace A348970.P9872609502105985313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348029 (n + 1) - A211991 (n + 1)

end

end A348970.P9872609502105985313

namespace A348970

/-- `A348029(n+1)-A211991(n+1)` -/
def P9872609502105985313.Spec : Prop :=
  ∀ n, P9872609502105985313.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9872609502105985313.correct : P9872609502105985313.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P9872609502105985313.a, A348970.P15142957412835109765.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A211991, A211991.P15084257827643114560.a, A348029, A348029.P15301953817482989203.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P3475617832861695787

`A003959(n+1)-(n+1+A003415(n+1))`
-/

namespace A348970.P3475617832861695787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) - ((n + 1 : ℤ) + A003415 (n + 1))

end

end A348970.P3475617832861695787

namespace A348970

/-- `A003959(n+1)-(n+1+A003415(n+1))` -/
def P3475617832861695787.Spec : Prop :=
  ∀ n, P3475617832861695787.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3475617832861695787.correct : P3475617832861695787.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P3475617832861695787.a, A348970.P15142957412835109765.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P10062377318336281880

`A348508(n+1)-A168036(n+1)`
-/

namespace A348970.P10062377318336281880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348508 (n + 1) - A168036 (n + 1)

end

end A348970.P10062377318336281880

namespace A348970

/-- `A348508(n+1)-A168036(n+1)` -/
def P10062377318336281880.Spec : Prop :=
  ∀ n, P10062377318336281880.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10062377318336281880.correct : P10062377318336281880.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P10062377318336281880.a, A348970.P15142957412835109765.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A168036, A168036.P2098310487666722677.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P16553771201225640230

`A348507(n+1)+n+1-A129283(n+1)`
-/

namespace A348970.P16553771201225640230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1) + ((n + 1 : ℤ) - A129283 (n + 1))

end

end A348970.P16553771201225640230

namespace A348970

/-- `A348507(n+1)+n+1-A129283(n+1)` -/
def P16553771201225640230.Spec : Prop :=
  ∀ n, P16553771201225640230.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16553771201225640230.correct : P16553771201225640230.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P16553771201225640230.a, A348970.P15142957412835109765.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P12170061503353959237

`A348507(n+1)-(A348975(n+1)+A322582(n+1))`
-/

namespace A348970.P12170061503353959237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1) - (A348975 (n + 1) + A322582 (n + 1))

end

end A348970.P12170061503353959237

namespace A348970

/-- `A348507(n+1)-(A348975(n+1)+A322582(n+1))` -/
def P12170061503353959237.Spec : Prop :=
  ∀ n, P12170061503353959237.a n = A348970 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12170061503353959237.correct : P12170061503353959237.Spec := by
  intro n
  simp only [A348970, Nat.add_sub_cancel, A348970.P12170061503353959237.a, A348970.P15142957412835109765.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A322582, A322582.P8560399753878851377.a, A348507, A348507.P8468116905144779811.a, A348975, A348975.P14334171170777144493.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003958, A003958.P196685604458257440.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348970

/-! ## A348970.P2512732309261085371

`A003959(n+1)-A348972(n+1)*A348973(n+1)`
-/

namespace A348970.P2512732309261085371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) - A348972 (n + 1) * A348973 (n + 1)

end

end A348970.P2512732309261085371

namespace A348970

/-- `A003959(n+1)-A348972(n+1)*A348973(n+1)` -/
def P2512732309261085371.Spec : Prop :=
  ∀ n, P2512732309261085371.a n = A348970 (n + 1)

end A348970

/-! ## A348970.P9985496986285509976

`A348972(n+1)*A348974(n+1)-A129283(n+1)`
-/

namespace A348970.P9985496986285509976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348972 (n + 1) * A348974 (n + 1) - A129283 (n + 1)

end

end A348970.P9985496986285509976

namespace A348970

/-- `A348972(n+1)*A348974(n+1)-A129283(n+1)` -/
def P9985496986285509976.Spec : Prop :=
  ∀ n, P9985496986285509976.a n = A348970 (n + 1)

end A348970

/-! ## A348970.P3378774621717019789

`(A348974(n+1)-A348973(n+1))*A348972(n+1)`
-/

namespace A348970.P3378774621717019789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348974 (n + 1) - A348973 (n + 1)) * A348972 (n + 1)

end

end A348970.P3378774621717019789

namespace A348970

/-- `(A348974(n+1)-A348973(n+1))*A348972(n+1)` -/
def P3378774621717019789.Spec : Prop :=
  ∀ n, P3378774621717019789.a n = A348970 (n + 1)

end A348970

/-! ## A348970.P18233328957255889931

`A348507(n+1)-A319703(2*(n+1))`
-/

namespace A348970.P18233328957255889931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1) - A319703 (2 * (n + 1))

end

end A348970.P18233328957255889931

namespace A348970

/-- `A348507(n+1)-A319703(2*(n+1))` -/
def P18233328957255889931.Spec : Prop :=
  ∀ n, P18233328957255889931.a n = A348970 (n + 1)

end A348970

/-!
# A348971: a(n) = Product(p*(p+1)^(e-1)) - Product((p-1)*p^(e-1)), when n = Product(p^e), with p primes, and e their exponents.

The programs for A348971, the canonical program `A348971.P11156141318395468406` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348971 has offset 1).

The definition of A348971 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003968, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348971.P11156141318395468406

`A003968(n+1)-A000010(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A348971

/-- `A003968(n+1)-A000010(n+1)` -/
def P11156141318395468406.Spec : Prop :=
  ∀ n, P11156141318395468406.a n = A348971 (n + 1)

theorem P11156141318395468406.correct : P11156141318395468406.Spec := by
  intro n
  simp only [A348971, Nat.add_sub_cancel]

end A348971

/-! ## A348971.P3016244713651979519

`∑{d}[n+1, A008683((n+1)/#)*A348507(#)]`
-/

namespace A348971.P3016244713651979519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A348507 d

end

end A348971.P3016244713651979519

namespace A348971

/-- `∑{d}[n+1, A008683((n+1)/#)*A348507(#)]` -/
def P3016244713651979519.Spec : Prop :=
  ∀ n, P3016244713651979519.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P16937044551691835824

`A003968(n+1)-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A348971.P16937044551691835824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003968 (n + 1) : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)

end

end A348971.P16937044551691835824

namespace A348971

/-- `A003968(n+1)-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P16937044551691835824.Spec : Prop :=
  ∀ n, P16937044551691835824.a n = (A348971 (n + 1) : ℚ)

end A348971

/-! ## A348971.P14449906126673494648

`A003968(n+1)-Δ[A002088(n)]`
-/

namespace A348971.P14449906126673494648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - (f1 (n + 1) - f1 n)

end

end A348971.P14449906126673494648

namespace A348971

/-- `A003968(n+1)-Δ[A002088(n)]` -/
def P14449906126673494648.Spec : Prop :=
  ∀ n, P14449906126673494648.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P1139649487637776990

`A003968(1+n)-Δ[A005728(n)]`
-/

namespace A348971.P1139649487637776990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (1 + n) - (f1 (n + 1) - f1 n)

end

end A348971.P1139649487637776990

namespace A348971

/-- `A003968(1+n)-Δ[A005728(n)]` -/
def P1139649487637776990.Spec : Prop :=
  ∀ n, P1139649487637776990.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P564228580527625141

`A348030(n+1)+A051953(n+1)`
-/

namespace A348971.P564228580527625141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348030 (n + 1) + A051953 (n + 1)

end

end A348971.P564228580527625141

namespace A348971

/-- `A348030(n+1)+A051953(n+1)` -/
def P564228580527625141.Spec : Prop :=
  ∀ n, P564228580527625141.a n = A348971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P564228580527625141.correct : P564228580527625141.Spec := by
  intro n
  simp only [A348971, Nat.add_sub_cancel, A348971.P564228580527625141.a, A348971.P11156141318395468406.a, A000010, A000010.P4673923239450215316.a, A003968, A003968.P10961526323602588276.a, A051953, A051953.P11179276897610979764.a, A348030, A348030.P17211473318799311416.a, A001615, A001615.P12078511981713404634.a, A003557, A003557.P6364735403900941810.a, A167338, A167338.P16855439668138890439.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A014963, A014963.P5975177236000282614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348971

/-! ## A348971.P10239602180351868309

`A003968(n+1)-Δ[A100449(n)/4]`
-/

namespace A348971.P10239602180351868309
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003968 (n + 1) : ℚ) - (f1 (n + 1) - f1 n)

end

end A348971.P10239602180351868309

namespace A348971

/-- `A003968(n+1)-Δ[A100449(n)/4]` -/
def P10239602180351868309.Spec : Prop :=
  ∀ n, P10239602180351868309.a n = (A348971 (n + 1) : ℚ)

end A348971

/-! ## A348971.P170037933489156758

`A003968(n+1)-(A109606(n+1)+1)`
-/

namespace A348971.P170037933489156758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - (A109606 (n + 1) + 1)

end

end A348971.P170037933489156758

namespace A348971

/-- `A003968(n+1)-(A109606(n+1)+1)` -/
def P170037933489156758.Spec : Prop :=
  ∀ n, P170037933489156758.a n = A348971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P170037933489156758.correct : P170037933489156758.Spec := by
  intro n
  simp only [A348971, Nat.add_sub_cancel, A348971.P170037933489156758.a, A348971.P11156141318395468406.a, A000010, A000010.P4673923239450215316.a, A003968, A003968.P10961526323602588276.a, A109606, A109606.P2415810041766612210.a, A001615, A001615.P12078511981713404634.a, A003557, A003557.P6364735403900941810.a, A167338, A167338.P16855439668138890439.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A014963, A014963.P5975177236000282614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348971

/-! ## A348971.P5967513644776835032

`A003968(n+1)+A219428(n+1)-n`
-/

namespace A348971.P5967513644776835032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) + (A219428 (n + 1) - (n : ℤ))

end

end A348971.P5967513644776835032

namespace A348971

/-- `A003968(n+1)+A219428(n+1)-n` -/
def P5967513644776835032.Spec : Prop :=
  ∀ n, P5967513644776835032.a n = A348971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5967513644776835032.correct : P5967513644776835032.Spec := by
  intro n
  simp only [A348971, Nat.add_sub_cancel, A348971.P5967513644776835032.a, A348971.P11156141318395468406.a, A000010, A000010.P4673923239450215316.a, A003968, A003968.P10961526323602588276.a, A219428, A219428.P9184341513320465947.a, A001615, A001615.P12078511981713404634.a, A003557, A003557.P6364735403900941810.a, A167338, A167338.P16855439668138890439.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A014963, A014963.P5975177236000282614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348971

/-! ## A348971.P12010173667937777502

`A003968(n+1)-round(A002246(n+1)/4)`
-/

namespace A348971.P12010173667937777502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - SequenceMachineLib.roundAway ((A002246 (n + 1) : ℚ) / 4)

end

end A348971.P12010173667937777502

namespace A348971

/-- `A003968(n+1)-round(A002246(n+1)/4)` -/
def P12010173667937777502.Spec : Prop :=
  ∀ n, P12010173667937777502.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P7300261968919717433

`A003968(n+1)-(1-A051953(n+1)+n)`
-/

namespace A348971.P7300261968919717433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - (1 - A051953 (n + 1) + (n : ℤ))

end

end A348971.P7300261968919717433

namespace A348971

/-- `A003968(n+1)-(1-A051953(n+1)+n)` -/
def P7300261968919717433.Spec : Prop :=
  ∀ n, P7300261968919717433.a n = A348971 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7300261968919717433.correct : P7300261968919717433.Spec := by
  intro n
  simp only [A348971, Nat.add_sub_cancel, A348971.P7300261968919717433.a, A348971.P11156141318395468406.a, A000010, A000010.P4673923239450215316.a, A003968, A003968.P10961526323602588276.a, A051953, A051953.P11179276897610979764.a, A001615, A001615.P12078511981713404634.a, A003557, A003557.P6364735403900941810.a, A167338, A167338.P16855439668138890439.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A014963, A014963.P5975177236000282614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348971

/-! ## A348971.P6311048595339442904

`∑{d}[n+1, A046692(#)*A349140((n+1)/#)]`
-/

namespace A348971.P6311048595339442904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A349140 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348971.P6311048595339442904

namespace A348971

/-- `∑{d}[n+1, A046692(#)*A349140((n+1)/#)]` -/
def P6311048595339442904.Spec : Prop :=
  ∀ n, P6311048595339442904.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P4421264305831572986

`∑{d}[n+1, A055615(#)*A349141((n+1)/#)]`
-/

namespace A348971.P4421264305831572986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A349141 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348971.P4421264305831572986

namespace A348971

/-- `∑{d}[n+1, A055615(#)*A349141((n+1)/#)]` -/
def P4421264305831572986.Spec : Prop :=
  ∀ n, P4421264305831572986.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P8286172858902769064

`∑{d}[n+1, A327960(#)*A349143((n+1)/#)]`
-/

namespace A348971.P8286172858902769064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A327960 d * A349143 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348971.P8286172858902769064

namespace A348971

/-- `∑{d}[n+1, A327960(#)*A349143((n+1)/#)]` -/
def P8286172858902769064.Spec : Prop :=
  ∀ n, P8286172858902769064.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P6325335905692130439

`A003968(n+1)-(n+1)/∏{p}[n+1, #]*A173557(n+1)`
-/

namespace A348971.P6325335905692130439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003968 (n + 1) : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A173557 (n + 1) : ℚ)

end

end A348971.P6325335905692130439

namespace A348971

/-- `A003968(n+1)-(n+1)/∏{p}[n+1, #]*A173557(n+1)` -/
def P6325335905692130439.Spec : Prop :=
  ∀ n, P6325335905692130439.a n = (A348971 (n + 1) : ℚ)

end A348971

/-! ## A348971.P3955270282165914723

`A003968(n+1)-(A005728(n+1)-A005728(n))`
-/

namespace A348971.P3955270282165914723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - (A005728 (n + 1) - A005728 n)

end

end A348971.P3955270282165914723

namespace A348971

/-- `A003968(n+1)-(A005728(n+1)-A005728(n))` -/
def P3955270282165914723.Spec : Prop :=
  ∀ n, P3955270282165914723.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P13350617252809444715

`A007947(n+1)*A327564(n+1)-A000010(n+1)`
-/

namespace A348971.P13350617252809444715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A327564 (n + 1) - A000010 (n + 1)

end

end A348971.P13350617252809444715

namespace A348971

/-- `A007947(n+1)*A327564(n+1)-A000010(n+1)` -/
def P13350617252809444715.Spec : Prop :=
  ∀ n, P13350617252809444715.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P15122187982596729356

`A348036(n+1)*A348038(n+1)-A000010(n+1)`
-/

namespace A348971.P15122187982596729356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348036 (n + 1) * A348038 (n + 1) - A000010 (n + 1)

end

end A348971.P15122187982596729356

namespace A348971

/-- `A348036(n+1)*A348038(n+1)-A000010(n+1)` -/
def P15122187982596729356.Spec : Prop :=
  ∀ n, P15122187982596729356.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P899865673763265020

`A003968(n+1)-A353643(n+1)*A353644(n+1)`
-/

namespace A348971.P899865673763265020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) - A353643 (n + 1) * A353644 (n + 1)

end

end A348971.P899865673763265020

namespace A348971

/-- `A003968(n+1)-A353643(n+1)*A353644(n+1)` -/
def P899865673763265020.Spec : Prop :=
  ∀ n, P899865673763265020.a n = A348971 (n + 1)

end A348971

/-! ## A348971.P4537756566197623297

`A003968(n+1)+Δ[A057427(n)-A049643(n)]`
-/

namespace A348971.P4537756566197623297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n - A049643 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) + (f1 (n + 1) - f1 n)

end

end A348971.P4537756566197623297

namespace A348971

/-- `A003968(n+1)+Δ[A057427(n)-A049643(n)]` -/
def P4537756566197623297.Spec : Prop :=
  ∀ n, P4537756566197623297.a n = A348971 (n + 1)

end A348971

/-!
# A348972: a(n) = gcd(A003959(n), A129283(n)), where A003959 is multiplicative with a(p^e) = (p+1)^e and A129283(n) is sum of n and its arithmetic derivative.

The programs for A348972, the canonical program `A348972.P942558158600498541` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348972 has offset 1).

The definition of A348972 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348972.P1316690560583007656

`A003959(n+1)/A348974(n+1)`
-/

namespace A348972.P1316690560583007656
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A348974 (n + 1) : ℚ)

end

end A348972.P1316690560583007656

namespace A348972

/-- `A003959(n+1)/A348974(n+1)` -/
def P1316690560583007656.Spec : Prop :=
  ∀ n, P1316690560583007656.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P17366871842466118113

`A129283(n+1)/A348973(n+1)`
-/

namespace A348972.P17366871842466118113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129283 (n + 1) : ℚ) / (A348973 (n + 1) : ℚ)

end

end A348972.P17366871842466118113

namespace A348972

/-- `A129283(n+1)/A348973(n+1)` -/
def P17366871842466118113.Spec : Prop :=
  ∀ n, P17366871842466118113.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P942558158600498541

`gcd(A003959(n+1), A129283(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348972

/-- `gcd(A003959(n+1), A129283(n+1))` -/
def P942558158600498541.Spec : Prop :=
  ∀ n, (P942558158600498541.a n : ℤ) = A348972 (n + 1)

theorem P942558158600498541.correct : P942558158600498541.Spec := by
  intro n
  simp only [A348972, Nat.add_sub_cancel]

end A348972

/-! ## A348972.P10896015006964752180

`gcd(A003959(n+1), A348970(n+1))`
-/

namespace A348972.P10896015006964752180
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003959 (n + 1)) (A348970 (n + 1))

end

end A348972.P10896015006964752180

namespace A348972

/-- `gcd(A003959(n+1), A348970(n+1))` -/
def P10896015006964752180.Spec : Prop :=
  ∀ n, (P10896015006964752180.a n : ℤ) = A348972 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10896015006964752180.correct : P10896015006964752180.Spec := by
  sequence_tactic Tactics.window7_closers_references [A348972] [A348972.P10896015006964752180.a, A348972.P942558158600498541.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A348970, A348970.P15142957412835109765.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a]

end A348972

/-! ## A348972.P9200419573657599802

`gcd(A129283(n+1), A348970(n+1))`
-/

namespace A348972.P9200419573657599802
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A129283 (n + 1)) (A348970 (n + 1))

end

end A348972.P9200419573657599802

namespace A348972

/-- `gcd(A129283(n+1), A348970(n+1))` -/
def P9200419573657599802.Spec : Prop :=
  ∀ n, (P9200419573657599802.a n : ℤ) = A348972 (n + 1)

end A348972

/-! ## A348972.P18121284571416455052

`gcd(A003959(n+1), n+1+A003415(n+1))`
-/

namespace A348972.P18121284571416455052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003959 (n + 1)) ((n + 1 : ℤ) + A003415 (n + 1))

end

end A348972.P18121284571416455052

namespace A348972

/-- `gcd(A003959(n+1), n+1+A003415(n+1))` -/
def P18121284571416455052.Spec : Prop :=
  ∀ n, (P18121284571416455052.a n : ℤ) = A348972 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18121284571416455052.correct : P18121284571416455052.Spec := by
  intro n
  simp only [A348972, Nat.add_sub_cancel, A348972.P18121284571416455052.a, A348972.P942558158600498541.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A129283, A129283.P3962818557550655141.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A080304, A080304.P9910366703239988167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348972

/-! ## A348972.P14959340088692672936

`sqrt(A167349(n+1))/A348974(n+1)`
-/

namespace A348972.P14959340088692672936
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167349 (n + 1) : ℝ) / (A348974 (n + 1) : ℝ)

end

end A348972.P14959340088692672936

namespace A348972

/-- `sqrt(A167349(n+1))/A348974(n+1)` -/
def P14959340088692672936.Spec : Prop :=
  ∀ n, P14959340088692672936.a n = (A348972 (n + 1) : ℝ)

end A348972

/-! ## A348972.P10151257273280726721

`(A003415(n+1)+n+1)/A348973(n+1)`
-/

namespace A348972.P10151257273280726721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 (n + 1) + (n + 1 : ℤ) : ℚ) / (A348973 (n + 1) : ℚ)

end

end A348972.P10151257273280726721

namespace A348972

/-- `(A003415(n+1)+n+1)/A348973(n+1)` -/
def P10151257273280726721.Spec : Prop :=
  ∀ n, P10151257273280726721.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P13090965251074433776

`(A348970(n+1)+A129283(n+1))/A348974(n+1)`
-/

namespace A348972.P13090965251074433776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348970 (n + 1) + A129283 (n + 1) : ℚ) / (A348974 (n + 1) : ℚ)

end

end A348972.P13090965251074433776

namespace A348972

/-- `(A348970(n+1)+A129283(n+1))/A348974(n+1)` -/
def P13090965251074433776.Spec : Prop :=
  ∀ n, P13090965251074433776.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P4757055958522324599

`(A003959(n+1)-A348970(n+1))/A348973(n+1)`
-/

namespace A348972.P4757055958522324599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) - A348970 (n + 1) : ℚ) / (A348973 (n + 1) : ℚ)

end

end A348972.P4757055958522324599

namespace A348972

/-- `(A003959(n+1)-A348970(n+1))/A348973(n+1)` -/
def P4757055958522324599.Spec : Prop :=
  ∀ n, P4757055958522324599.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P14765987199040491144

`A343226(n+1)*A345059(n+1)/A348973(n+1)`
-/

namespace A348972.P14765987199040491144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A343226 (n + 1) * A345059 (n + 1) : ℚ) / (A348973 (n + 1) : ℚ)

end

end A348972.P14765987199040491144

namespace A348972

/-- `A343226(n+1)*A345059(n+1)/A348973(n+1)` -/
def P14765987199040491144.Spec : Prop :=
  ∀ n, P14765987199040491144.a n = (A348972 (n + 1) : ℚ)

end A348972

/-! ## A348972.P15326842463192382680

`A327564(A064549(n+1))/A348974(n+1)`
-/

namespace A348972.P15326842463192382680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327564 (A064549 (n + 1)).toNat : ℚ) / (A348974 (n + 1) : ℚ)

end

end A348972.P15326842463192382680

namespace A348972

/-- `A327564(A064549(n+1))/A348974(n+1)` -/
def P15326842463192382680.Spec : Prop :=
  ∀ n, P15326842463192382680.a n = (A348972 (n + 1) : ℚ)

end A348972

/-!
# A348973: Numerator of ratio A129283(n) / A003959(n), where A003959 is multiplicative with a(p^e) = (p+1)^e and A129283(n) is sum of n and its arithmetic derivative.

The programs for A348973, the canonical program `A348973.P427689290796728672` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348973 has offset 1).

The definition of A348973 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348972, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348973.P427689290796728672

`A129283(n+1)/A348972(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348973

/-- `A129283(n+1)/A348972(n+1)` -/
def P427689290796728672.Spec : Prop :=
  ∀ n, P427689290796728672.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P13996971135624639134

`A129283(n+1)/gcd(A003959(n+1), A129283(n+1))`
-/

namespace A348973.P13996971135624639134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129283 (n + 1) : ℚ) / (Int.gcd (A003959 (n + 1)) (A129283 (n + 1)) : ℚ)

end

end A348973.P13996971135624639134

namespace A348973

/-- `A129283(n+1)/gcd(A003959(n+1), A129283(n+1))` -/
def P13996971135624639134.Spec : Prop :=
  ∀ n, P13996971135624639134.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P8218740500359097700

`∑[A258057(n)+1]/A348972(n+1)`
-/

namespace A348973.P8218740500359097700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P8218740500359097700

namespace A348973

/-- `∑[A258057(n)+1]/A348972(n+1)` -/
def P8218740500359097700.Spec : Prop :=
  ∀ n, P8218740500359097700.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P2354410178411256151

`(A003415(n+1)+n+1)/A348972(n+1)`
-/

namespace A348973.P2354410178411256151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 (n + 1) + (n + 1 : ℤ) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P2354410178411256151

namespace A348973

/-- `(A003415(n+1)+n+1)/A348972(n+1)` -/
def P2354410178411256151.Spec : Prop :=
  ∀ n, P2354410178411256151.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P16448608260925373126

`(A211991(n+1)+A000203(n+1))/A348972(n+1)`
-/

namespace A348973.P16448608260925373126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211991 (n + 1) + A000203 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P16448608260925373126

namespace A348973

/-- `(A211991(n+1)+A000203(n+1))/A348972(n+1)` -/
def P16448608260925373126.Spec : Prop :=
  ∀ n, P16448608260925373126.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P12821060685677295778

`(A003959(n+1)-A348970(n+1))/A348972(n+1)`
-/

namespace A348973.P12821060685677295778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) - A348970 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P12821060685677295778

namespace A348973

/-- `(A003959(n+1)-A348970(n+1))/A348972(n+1)` -/
def P12821060685677295778.Spec : Prop :=
  ∀ n, P12821060685677295778.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P4335147526423322398

`A348974(n+1)-A348970(n+1)/A348972(n+1)`
-/

namespace A348973.P4335147526423322398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348974 (n + 1) : ℚ) - (A348970 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P4335147526423322398

namespace A348973

/-- `A348974(n+1)-A348970(n+1)/A348972(n+1)` -/
def P4335147526423322398.Spec : Prop :=
  ∀ n, P4335147526423322398.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P17673001379626797125

`A129283(n+1)/A003959(n+1)*A348974(n+1)`
-/

namespace A348973.P17673001379626797125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129283 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A348974 (n + 1) : ℚ)

end

end A348973.P17673001379626797125

namespace A348973

/-- `A129283(n+1)/A003959(n+1)*A348974(n+1)` -/
def P17673001379626797125.Spec : Prop :=
  ∀ n, P17673001379626797125.a n = (A348973 (n + 1) : ℚ)

end A348973

/-! ## A348973.P3610978795130361758

`A343226(n+1)*A345059(n+1)/A348972(n+1)`
-/

namespace A348973.P3610978795130361758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A343226 (n + 1) * A345059 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348973.P3610978795130361758

namespace A348973

/-- `A343226(n+1)*A345059(n+1)/A348972(n+1)` -/
def P3610978795130361758.Spec : Prop :=
  ∀ n, P3610978795130361758.a n = (A348973 (n + 1) : ℚ)

end A348973

/-!
# A348974: Denominator of ratio A129283(n) / A003959(n), where A003959 is multiplicative with a(p^e) = (p+1)^e and A129283(n) is sum of n and its arithmetic derivative.

The programs for A348974, the canonical program `A348974.P12713574773461642602` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348974 has offset 1).

The definition of A348974 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, A348972, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348974.P12713574773461642602

`A003959(n+1)/A348972(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348974

/-- `A003959(n+1)/A348972(n+1)` -/
def P12713574773461642602.Spec : Prop :=
  ∀ n, P12713574773461642602.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P3432451987182436874

`A003959(n+1)/gcd(A003959(n+1), A129283(n+1))`
-/

namespace A348974.P3432451987182436874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (Int.gcd (A003959 (n + 1)) (A129283 (n + 1)) : ℚ)

end

end A348974.P3432451987182436874

namespace A348974

/-- `A003959(n+1)/gcd(A003959(n+1), A129283(n+1))` -/
def P3432451987182436874.Spec : Prop :=
  ∀ n, P3432451987182436874.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P1440329416634386248

`sqrt(A167349(n+1))/A348972(n+1)`
-/

namespace A348974.P1440329416634386248
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167349 (n + 1) : ℝ) / (A348972 (n + 1) : ℝ)

end

end A348974.P1440329416634386248

namespace A348974

/-- `sqrt(A167349(n+1))/A348972(n+1)` -/
def P1440329416634386248.Spec : Prop :=
  ∀ n, P1440329416634386248.a n = (A348974 (n + 1) : ℝ)

end A348974

/-! ## A348974.P3409922176639251844

`(A348970(n+1)+A129283(n+1))/A348972(n+1)`
-/

namespace A348974.P3409922176639251844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348970 (n + 1) + A129283 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348974.P3409922176639251844

namespace A348974

/-- `(A348970(n+1)+A129283(n+1))/A348972(n+1)` -/
def P3409922176639251844.Spec : Prop :=
  ∀ n, P3409922176639251844.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P13130597491289303440

`A348973(n+1)+A348970(n+1)/A348972(n+1)`
-/

namespace A348974.P13130597491289303440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348973 (n + 1) : ℚ) + (A348970 (n + 1) : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348974.P13130597491289303440

namespace A348974

/-- `A348973(n+1)+A348970(n+1)/A348972(n+1)` -/
def P13130597491289303440.Spec : Prop :=
  ∀ n, P13130597491289303440.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P1066521456339418551

`A003959(n+1)/A129283(n+1)*A348973(n+1)`
-/

namespace A348974.P1066521456339418551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A129283 (n + 1) : ℚ) * (A348973 (n + 1) : ℚ)

end

end A348974.P1066521456339418551

namespace A348974

/-- `A003959(n+1)/A129283(n+1)*A348973(n+1)` -/
def P1066521456339418551.Spec : Prop :=
  ∀ n, P1066521456339418551.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P6843077553199354232

`A167351(n+1)/(A166590(n+1)*A348972(n+1))`
-/

namespace A348974.P6843077553199354232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167351 (n + 1) : ℚ) / (A166590 (n + 1) * A348972 (n + 1) : ℚ)

end

end A348974.P6843077553199354232

namespace A348974

/-- `A167351(n+1)/(A166590(n+1)*A348972(n+1))` -/
def P6843077553199354232.Spec : Prop :=
  ∀ n, P6843077553199354232.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P4756230168224751246

`A167353(n+1)/(A166591(n+1)*A348972(n+1))`
-/

namespace A348974.P4756230168224751246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167353 (n + 1) : ℚ) / (A166591 (n + 1) * A348972 (n + 1) : ℚ)

end

end A348974.P4756230168224751246

namespace A348974

/-- `A167353(n+1)/(A166591(n+1)*A348972(n+1))` -/
def P4756230168224751246.Spec : Prop :=
  ∀ n, P4756230168224751246.a n = (A348974 (n + 1) : ℚ)

end A348974

/-! ## A348974.P17551851562944981414

`A327564(A064549(n+1))/A348972(n+1)`
-/

namespace A348974.P17551851562944981414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327564 (A064549 (n + 1)).toNat : ℚ) / (A348972 (n + 1) : ℚ)

end

end A348974.P17551851562944981414

namespace A348974

/-- `A327564(A064549(n+1))/A348972(n+1)` -/
def P17551851562944981414.Spec : Prop :=
  ∀ n, P17551851562944981414.a n = (A348974 (n + 1) : ℚ)

end A348974

/-!
# A348975: a(n) = A003415(n) + A003958(n) - n, where A003415 is the arithmetic derivative and A003958 is fully multiplicative with a(p) = (p-1).

The programs for A348975, the canonical program `A348975.P14334171170777144493` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348975 has offset 1).

The definition of A348975 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348975.P1740557142164826519

`A003958(n+1)+A168036(n+1)`
-/

namespace A348975.P1740557142164826519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1) + A168036 (n + 1)

end

end A348975.P1740557142164826519

namespace A348975

/-- `A003958(n+1)+A168036(n+1)` -/
def P1740557142164826519.Spec : Prop :=
  ∀ n, P1740557142164826519.a n = A348975 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1740557142164826519.correct : P1740557142164826519.Spec := by
  intro n
  simp only [A348975, Nat.add_sub_cancel, A348975.P1740557142164826519.a, A348975.P14334171170777144493.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003958, A003958.P196685604458257440.a, A168036, A168036.P2098310487666722677.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A120007, A120007.P17212889191585270917.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061397, A061397.P17730824645895443051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348975

/-! ## A348975.P5482740021028728824

`A003415(n+1)-A322582(n+1)`
-/

namespace A348975.P5482740021028728824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) - A322582 (n + 1)

end

end A348975.P5482740021028728824

namespace A348975

/-- `A003415(n+1)-A322582(n+1)` -/
def P5482740021028728824.Spec : Prop :=
  ∀ n, P5482740021028728824.a n = A348975 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5482740021028728824.correct : P5482740021028728824.Spec := by
  intro n
  simp only [A348975, Nat.add_sub_cancel, A348975.P5482740021028728824.a, A348975.P14334171170777144493.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003958, A003958.P196685604458257440.a, A322582, A322582.P8560399753878851377.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A120007, A120007.P17212889191585270917.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061397, A061397.P17730824645895443051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348975

/-! ## A348975.P14334171170777144493

`A003415(n+1)+A003958(n+1)-(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348975

/-- `A003415(n+1)+A003958(n+1)-(n+1)` -/
def P14334171170777144493.Spec : Prop :=
  ∀ n, P14334171170777144493.a n = A348975 (n + 1)

theorem P14334171170777144493.correct : P14334171170777144493.Spec := by
  intro n
  simp only [A348975, Nat.add_sub_cancel]

end A348975

/-! ## A348975.P156753054982051324

`A324044(n+1)+A211991(n+1)`
-/

namespace A348975.P156753054982051324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324044 (n + 1) + A211991 (n + 1)

end

end A348975.P156753054982051324

namespace A348975

/-- `A324044(n+1)+A211991(n+1)` -/
def P156753054982051324.Spec : Prop :=
  ∀ n, P156753054982051324.a n = A348975 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P156753054982051324.correct : P156753054982051324.Spec := by
  intro n
  simp only [A348975, Nat.add_sub_cancel, A348975.P156753054982051324.a, A348975.P14334171170777144493.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003958, A003958.P196685604458257440.a, A211991, A211991.P15084257827643114560.a, A324044, A324044.P16013423005150912487.a, A001065, A001065.P4097147489331274860.a, A033879, A033879.P5965131822542929609.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A349394, A349394.P210516795435731064.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A120007, A120007.P17212889191585270917.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061397, A061397.P17730824645895443051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348975

/-! ## A348975.P4841953641711443155

`A333787(A000265(n+1))+A168036(n+1)`
-/

namespace A348975.P4841953641711443155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333787 (A000265 (n + 1)).toNat + A168036 (n + 1)

end

end A348975.P4841953641711443155

namespace A348975

/-- `A333787(A000265(n+1))+A168036(n+1)` -/
def P4841953641711443155.Spec : Prop :=
  ∀ n, P4841953641711443155.a n = A348975 (n + 1)

end A348975

/-! ## A348975.P9130362110382109005

`A339905(A064989(n+1))+A168036(n+1)`
-/

namespace A348975.P9130362110382109005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339905 (A064989 (n + 1)).toNat + A168036 (n + 1)

end

end A348975.P9130362110382109005

namespace A348975

/-- `A339905(A064989(n+1))+A168036(n+1)` -/
def P9130362110382109005.Spec : Prop :=
  ∀ n, P9130362110382109005.a n = A348975 (n + 1)

end A348975

/-! ## A348975.P7303011770063183283

`A168036(n+1)+lcm(A006466(n), A125131(n+1))`
-/

namespace A348975.P7303011770063183283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 (n + 1) + (Int.lcm (A006466 n) (A125131 (n + 1)) : ℤ)

end

end A348975.P7303011770063183283

namespace A348975

/-- `A168036(n+1)+lcm(A006466(n), A125131(n+1))` -/
def P7303011770063183283.Spec : Prop :=
  ∀ n, P7303011770063183283.a n = A348975 (n + 1)

end A348975

/-! ## A348975.P18286306787459746829

`A348507(n+1)-(A348970(n+1)+A322582(n+1))`
-/

namespace A348975.P18286306787459746829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348507 (n + 1) - (A348970 (n + 1) + A322582 (n + 1))

end

end A348975.P18286306787459746829

namespace A348975

/-- `A348507(n+1)-(A348970(n+1)+A322582(n+1))` -/
def P18286306787459746829.Spec : Prop :=
  ∀ n, P18286306787459746829.a n = A348975 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18286306787459746829.correct : P18286306787459746829.Spec := by
  intro n
  simp only [A348975, Nat.add_sub_cancel, A348975.P18286306787459746829.a, A348975.P14334171170777144493.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003958, A003958.P196685604458257440.a, A322582, A322582.P8560399753878851377.a, A348507, A348507.P8468116905144779811.a, A348970, A348970.P15142957412835109765.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A014963, A014963.P5975177236000282614.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A120007, A120007.P17212889191585270917.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A061397, A061397.P17730824645895443051.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348975

/-! ## A348975.P8739807487073721272

`A129283(n+1)-A322582(2*(n+1))`
-/

namespace A348975.P8739807487073721272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129283 (n + 1) - A322582 (2 * (n + 1))

end

end A348975.P8739807487073721272

namespace A348975

/-- `A129283(n+1)-A322582(2*(n+1))` -/
def P8739807487073721272.Spec : Prop :=
  ∀ n, P8739807487073721272.a n = A348975 (n + 1)

end A348975

/-!
# A348976: Möbius transform of A129283, which is sum of n and its arithmetic derivative.

The programs for A348976, the canonical program `A348976.P9987790780550882752` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348976 has offset 1).

The definition of A348976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348976.P9987790780550882752

`A000010(n+1)+A300251(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348976

/-- `A000010(n+1)+A300251(n+1)` -/
def P9987790780550882752.Spec : Prop :=
  ∀ n, P9987790780550882752.a n = A348976 (n + 1)

theorem P9987790780550882752.correct : P9987790780550882752.Spec := by
  intro n
  simp only [A348976, Nat.add_sub_cancel]

end A348976

/-! ## A348976.P7938135190623164944

`∑{d}[n+1, A008683((n+1)/#)*A129283(#)]`
-/

namespace A348976.P7938135190623164944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A129283 d

end

end A348976.P7938135190623164944

namespace A348976

/-- `∑{d}[n+1, A008683((n+1)/#)*A129283(#)]` -/
def P7938135190623164944.Spec : Prop :=
  ∀ n, P7938135190623164944.a n = A348976 (n + 1)

end A348976

/-! ## A348976.P6616577844781558260

`A300251(1+n)+Δ[A002088(n)]`
-/

namespace A348976.P6616577844781558260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300251 (1 + n) + (f1 (n + 1) - f1 n)

end

end A348976.P6616577844781558260

namespace A348976

/-- `A300251(1+n)+Δ[A002088(n)]` -/
def P6616577844781558260.Spec : Prop :=
  ∀ n, P6616577844781558260.a n = A348976 (n + 1)

end A348976

/-! ## A348976.P10344624580859998405

`A300251(n+1)+sqrt(A127473(n+1))`
-/

namespace A348976.P10344624580859998405
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A300251 (n + 1) : ℝ) + Real.sqrt (A127473 (n + 1) : ℝ)

end

end A348976.P10344624580859998405

namespace A348976

/-- `A300251(n+1)+sqrt(A127473(n+1))` -/
def P10344624580859998405.Spec : Prop :=
  ∀ n, P10344624580859998405.a n = (A348976 (n + 1) : ℝ)

end A348976

/-! ## A348976.P17199081110450312515

`A109606(n+1)+A300251(n+1)+1`
-/

namespace A348976.P17199081110450312515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) + (A300251 (n + 1) + 1)

end

end A348976.P17199081110450312515

namespace A348976

/-- `A109606(n+1)+A300251(n+1)+1` -/
def P17199081110450312515.Spec : Prop :=
  ∀ n, P17199081110450312515.a n = A348976 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17199081110450312515.correct : P17199081110450312515.Spec := by
  intro n
  simp only [A348976, Nat.add_sub_cancel, A348976.P17199081110450312515.a, A348976.P9987790780550882752.a, A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A300251, A300251.P1650091160704991913.f1, A300251.P1650091160704991913.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348976

/-! ## A348976.P8964633571157383871

`A300251(n+1)+n+1-A051953(n+1)`
-/

namespace A348976.P8964633571157383871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300251 (n + 1) + ((n + 1 : ℤ) - A051953 (n + 1))

end

end A348976.P8964633571157383871

namespace A348976

/-- `A300251(n+1)+n+1-A051953(n+1)` -/
def P8964633571157383871.Spec : Prop :=
  ∀ n, P8964633571157383871.a n = A348976 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8964633571157383871.correct : P8964633571157383871.Spec := by
  intro n
  simp only [A348976, Nat.add_sub_cancel, A348976.P8964633571157383871.a, A348976.P9987790780550882752.a, A000010, A000010.P4673923239450215316.a, A051953, A051953.P11179276897610979764.a, A300251, A300251.P1650091160704991913.f1, A300251.P1650091160704991913.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348976

/-! ## A348976.P16589392549840969184

`A300251(n+1)+A002618(n+1)/(n+1)`
-/

namespace A348976.P16589392549840969184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300251 (n + 1) : ℚ) + (A002618 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A348976.P16589392549840969184

namespace A348976

/-- `A300251(n+1)+A002618(n+1)/(n+1)` -/
def P16589392549840969184.Spec : Prop :=
  ∀ n, P16589392549840969184.a n = (A348976 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16589392549840969184.correct : P16589392549840969184.Spec := by
  intro n
  simp only [A348976, Nat.add_sub_cancel, A348976.P16589392549840969184.a, A348976.P9987790780550882752.a, A000010, A000010.P4673923239450215316.a, A002618, A002618.P8397693677428532773.a, A300251, A300251.P1650091160704991913.f1, A300251.P1650091160704991913.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348976

/-! ## A348976.P15908060877680409945

`A300251(n+1)+A053191(n+1)%(n+2)`
-/

namespace A348976.P15908060877680409945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300251 (n + 1) + Int.tmod (A053191 (n + 1)) (n + 2 : ℤ)

end

end A348976.P15908060877680409945

namespace A348976

/-- `A300251(n+1)+A053191(n+1)%(n+2)` -/
def P15908060877680409945.Spec : Prop :=
  ∀ n, P15908060877680409945.a n = A348976 (n + 1)

end A348976

/-! ## A348976.P6491174081677865270

`∑{d}[n+1, A349338(#)*A349434((n+1)/#)]`
-/

namespace A348976.P6491174081677865270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A349338 d * A349434 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348976.P6491174081677865270

namespace A348976

/-- `∑{d}[n+1, A349338(#)*A349434((n+1)/#)]` -/
def P6491174081677865270.Spec : Prop :=
  ∀ n, P6491174081677865270.a n = A348976 (n + 1)

end A348976

/-! ## A348976.P16032728210385893209

`A003968(n+1)+A300251(n+1)-A348971(n+1)`
-/

namespace A348976.P16032728210385893209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (n + 1) + (A300251 (n + 1) - A348971 (n + 1))

end

end A348976.P16032728210385893209

namespace A348976

/-- `A003968(n+1)+A300251(n+1)-A348971(n+1)` -/
def P16032728210385893209.Spec : Prop :=
  ∀ n, P16032728210385893209.a n = A348976 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16032728210385893209.correct : P16032728210385893209.Spec := by
  intro n
  simp only [A348976, Nat.add_sub_cancel, A348976.P16032728210385893209.a, A348976.P9987790780550882752.a, A000010, A000010.P4673923239450215316.a, A003968, A003968.P10961526323602588276.a, A300251, A300251.P1650091160704991913.f1, A300251.P1650091160704991913.a, A348971, A348971.P11156141318395468406.a, A001615, A001615.P12078511981713404634.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A167338, A167338.P16855439668138890439.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a, A014963, A014963.P5975177236000282614.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348976

/-!
# A348977: a(n) = gcd(sigma(n), A332993(n)).

The programs for A348977, the canonical program `A348977.P9442463870436647820` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348977 has offset 1).

The definition of A348977 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348977.P10278223635483561749

`A000203(n+1)/A348979(n+1)`
-/

namespace A348977.P10278223635483561749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348979 (n + 1) : ℚ)

end

end A348977.P10278223635483561749

namespace A348977

/-- `A000203(n+1)/A348979(n+1)` -/
def P10278223635483561749.Spec : Prop :=
  ∀ n, P10278223635483561749.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P8812920227552278924

`A332993(n+1)/A348978(n+1)`
-/

namespace A348977.P8812920227552278924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332993 (n + 1) : ℚ) / (A348978 (n + 1) : ℚ)

end

end A348977.P8812920227552278924

namespace A348977

/-- `A332993(n+1)/A348978(n+1)` -/
def P8812920227552278924.Spec : Prop :=
  ∀ n, P8812920227552278924.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P9442463870436647820

`gcd(A000203(n+1), A332993(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348977

/-- `gcd(A000203(n+1), A332993(n+1))` -/
def P9442463870436647820.Spec : Prop :=
  ∀ n, (P9442463870436647820.a n : ℤ) = A348977 (n + 1)

theorem P9442463870436647820.correct : P9442463870436647820.Spec := by
  intro n
  simp only [A348977, Nat.add_sub_cancel]

end A348977

/-! ## A348977.P3309133454115349671

`gcd(A000203(n+1), A333783(n+1))`
-/

namespace A348977.P3309133454115349671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A333783 (n + 1))

end

end A348977.P3309133454115349671

namespace A348977

/-- `gcd(A000203(n+1), A333783(n+1))` -/
def P3309133454115349671.Spec : Prop :=
  ∀ n, (P3309133454115349671.a n : ℤ) = A348977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3309133454115349671.correct : P3309133454115349671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348977] [A348977.P3309133454115349671.a, A348977.P9442463870436647820.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A332993, A332993.P13593024363960652636.a, A333783, A333783.P9869141103438301298.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A348977

/-! ## A348977.P6029245336899129248

`gcd(A332993(n+1), A333783(n+1))`
-/

namespace A348977.P6029245336899129248
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A332993 (n + 1)) (A333783 (n + 1))

end

end A348977.P6029245336899129248

namespace A348977

/-- `gcd(A332993(n+1), A333783(n+1))` -/
def P6029245336899129248.Spec : Prop :=
  ∀ n, (P6029245336899129248.a n : ℤ) = A348977 (n + 1)

end A348977

/-! ## A348977.P7361299933387978838

`∑{d}[n+1, #]/A348979(n+1)`
-/

namespace A348977.P7361299933387978838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A348979 (n + 1) : ℚ)

end

end A348977.P7361299933387978838

namespace A348977

/-- `∑{d}[n+1, #]/A348979(n+1)` -/
def P7361299933387978838.Spec : Prop :=
  ∀ n, P7361299933387978838.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P17038051273488772548

`gcd(∑{d}[n+1, #], A332993(n+1))`
-/

namespace A348977.P17038051273488772548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A332993 (n + 1))

end

end A348977.P17038051273488772548

namespace A348977

/-- `gcd(∑{d}[n+1, #], A332993(n+1))` -/
def P17038051273488772548.Spec : Prop :=
  ∀ n, (P17038051273488772548.a n : ℤ) = A348977 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17038051273488772548.correct : P17038051273488772548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348977] [A348977.P17038051273488772548.f1, A348977.P17038051273488772548.a, A348977.P9442463870436647820.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A332993, A332993.P13593024363960652636.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A348977

/-! ## A348977.P7607567915515781766

`Δ[A160664(n)]/A348979(n+1)`
-/

namespace A348977.P7607567915515781766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A348979 (n + 1) : ℚ)

end

end A348977.P7607567915515781766

namespace A348977

/-- `Δ[A160664(n)]/A348979(n+1)` -/
def P7607567915515781766.Spec : Prop :=
  ∀ n, P7607567915515781766.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P4306230535057581866

`gcd(Δ[A160664(n)], A332993(n+1))`
-/

namespace A348977.P4306230535057581866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A332993 (n + 1))

end

end A348977.P4306230535057581866

namespace A348977

/-- `gcd(Δ[A160664(n)], A332993(n+1))` -/
def P4306230535057581866.Spec : Prop :=
  ∀ n, (P4306230535057581866.a n : ℤ) = A348977 (n + 1)

end A348977

/-! ## A348977.P4729500565802706003

`gcd(Δ[A330725(n)], A333783(n+1))`
-/

namespace A348977.P4729500565802706003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A333783 (n + 1))

end

end A348977.P4729500565802706003

namespace A348977

/-- `gcd(Δ[A330725(n)], A333783(n+1))` -/
def P4729500565802706003.Spec : Prop :=
  ∀ n, (P4729500565802706003.a n : ℤ) = A348977 (n + 1)

end A348977

/-! ## A348977.P1866693529987914348

`gcd(A006022(n+1)+1+n, A143348(n+1))`
-/

namespace A348977.P1866693529987914348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006022 (n + 1) + 1 + (n : ℤ)) (A143348 (n + 1))

end

end A348977.P1866693529987914348

namespace A348977

/-- `gcd(A006022(n+1)+1+n, A143348(n+1))` -/
def P1866693529987914348.Spec : Prop :=
  ∀ n, (P1866693529987914348.a n : ℤ) = A348977 (n + 1)

end A348977

/-! ## A348977.P8952870100624526068

`(A333783(n+1)+A332993(n+1))/A348979(n+1)`
-/

namespace A348977.P8952870100624526068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333783 (n + 1) + A332993 (n + 1) : ℚ) / (A348979 (n + 1) : ℚ)

end

end A348977.P8952870100624526068

namespace A348977

/-- `(A333783(n+1)+A332993(n+1))/A348979(n+1)` -/
def P8952870100624526068.Spec : Prop :=
  ∀ n, P8952870100624526068.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P2733209718673615155

`(A333784(n+1)+A332994(n+1))/A348979(n+1)`
-/

namespace A348977.P2733209718673615155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333784 (n + 1) + A332994 (n + 1) : ℚ) / (A348979 (n + 1) : ℚ)

end

end A348977.P2733209718673615155

namespace A348977

/-- `(A333784(n+1)+A332994(n+1))/A348979(n+1)` -/
def P2733209718673615155.Spec : Prop :=
  ∀ n, P2733209718673615155.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P7640849178180961682

`(A333791(n+1)+A332994(n+1))/A348978(n+1)`
-/

namespace A348977.P7640849178180961682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333791 (n + 1) + A332994 (n + 1) : ℚ) / (A348978 (n + 1) : ℚ)

end

end A348977.P7640849178180961682

namespace A348977

/-- `(A333791(n+1)+A332994(n+1))/A348978(n+1)` -/
def P7640849178180961682.Spec : Prop :=
  ∀ n, P7640849178180961682.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P10701421777106342042

`(A000203(n+1)-A333783(n+1))/A348978(n+1)`
-/

namespace A348977.P10701421777106342042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - A333783 (n + 1) : ℚ) / (A348978 (n + 1) : ℚ)

end

end A348977.P10701421777106342042

namespace A348977

/-- `(A000203(n+1)-A333783(n+1))/A348978(n+1)` -/
def P10701421777106342042.Spec : Prop :=
  ∀ n, P10701421777106342042.a n = (A348977 (n + 1) : ℚ)

end A348977

/-! ## A348977.P4428991253115698627

`gcd(A006022(A285109(n+1)), A143348(n+1))`
-/

namespace A348977.P4428991253115698627
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006022 (A285109 (n + 1)).toNat) (A143348 (n + 1))

end

end A348977.P4428991253115698627

namespace A348977

/-- `gcd(A006022(A285109(n+1)), A143348(n+1))` -/
def P4428991253115698627.Spec : Prop :=
  ∀ n, (P4428991253115698627.a n : ℤ) = A348977 (n + 1)

end A348977

/-!
# A348978: Numerator of ratio A332993(n) / sigma(n).

The programs for A348978, the canonical program `A348978.P606956241417076387` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348978 has offset 1).

The definition of A348978 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348978.P606956241417076387

`A332993(n+1)/A348977(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348978

/-- `A332993(n+1)/A348977(n+1)` -/
def P606956241417076387.Spec : Prop :=
  ∀ n, P606956241417076387.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P13306379573488656633

`A332993(n+1)/gcd(A000203(n+1), A332993(n+1))`
-/

namespace A348978.P13306379573488656633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332993 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A332993 (n + 1)) : ℚ)

end

end A348978.P13306379573488656633

namespace A348978

/-- `A332993(n+1)/gcd(A000203(n+1), A332993(n+1))` -/
def P13306379573488656633.Spec : Prop :=
  ∀ n, P13306379573488656633.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P4213317798548436261

`(A006022(n+1)+1+n)/A348977(n+1)`
-/

namespace A348978.P4213317798548436261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006022 (n + 1) + 1 + (n : ℤ) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348978.P4213317798548436261

namespace A348978

/-- `(A006022(n+1)+1+n)/A348977(n+1)` -/
def P4213317798548436261.Spec : Prop :=
  ∀ n, P4213317798548436261.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P15277957155413455674

`(A333791(n+1)+A332994(n+1))/A348977(n+1)`
-/

namespace A348978.P15277957155413455674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333791 (n + 1) + A332994 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348978.P15277957155413455674

namespace A348978

/-- `(A333791(n+1)+A332994(n+1))/A348977(n+1)` -/
def P15277957155413455674.Spec : Prop :=
  ∀ n, P15277957155413455674.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P7339265494957207226

`(A000203(n+1)-A333783(n+1))/A348977(n+1)`
-/

namespace A348978.P7339265494957207226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - A333783 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348978.P7339265494957207226

namespace A348978

/-- `(A000203(n+1)-A333783(n+1))/A348977(n+1)` -/
def P7339265494957207226.Spec : Prop :=
  ∀ n, P7339265494957207226.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P10432069764280220504

`A348979(n+1)-A333783(n+1)/A348977(n+1)`
-/

namespace A348978.P10432069764280220504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348979 (n + 1) : ℚ) - (A333783 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348978.P10432069764280220504

namespace A348978

/-- `A348979(n+1)-A333783(n+1)/A348977(n+1)` -/
def P10432069764280220504.Spec : Prop :=
  ∀ n, P10432069764280220504.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P1929746522148020279

`A332993(n+1)/A000203(n+1)*A348979(n+1)`
-/

namespace A348978.P1929746522148020279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332993 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ) * (A348979 (n + 1) : ℚ)

end

end A348978.P1929746522148020279

namespace A348978

/-- `A332993(n+1)/A000203(n+1)*A348979(n+1)` -/
def P1929746522148020279.Spec : Prop :=
  ∀ n, P1929746522148020279.a n = (A348978 (n + 1) : ℚ)

end A348978

/-! ## A348978.P14558879277743417738

`A006022(2*(n+1))/A348977(n+1)`
-/

namespace A348978.P14558879277743417738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006022 (2 * (n + 1)) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348978.P14558879277743417738

namespace A348978

/-- `A006022(2*(n+1))/A348977(n+1)` -/
def P14558879277743417738.Spec : Prop :=
  ∀ n, P14558879277743417738.a n = (A348978 (n + 1) : ℚ)

end A348978

/-!
# A348979: Denominator of ratio A332993(n) / sigma(n).

The programs for A348979, the canonical program `A348979.P15532692036909443139` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348979 has offset 1).

The definition of A348979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348979.P15532692036909443139

`A000203(n+1)/A348977(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348979

/-- `A000203(n+1)/A348977(n+1)` -/
def P15532692036909443139.Spec : Prop :=
  ∀ n, P15532692036909443139.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P9160873856125445689

`A000203(n+1)/gcd(A000203(n+1), A332993(n+1))`
-/

namespace A348979.P9160873856125445689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A332993 (n + 1)) : ℚ)

end

end A348979.P9160873856125445689

namespace A348979

/-- `A000203(n+1)/gcd(A000203(n+1), A332993(n+1))` -/
def P9160873856125445689.Spec : Prop :=
  ∀ n, P9160873856125445689.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P9194416756182079827

`∑{d}[n+1, #]/gcd(∑{d}[n+1, #], A333783(n+1))`
-/

namespace A348979.P9194416756182079827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (Int.gcd ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) (A333783 (n + 1)) : ℚ)

end

end A348979.P9194416756182079827

namespace A348979

/-- `∑{d}[n+1, #]/gcd(∑{d}[n+1, #], A333783(n+1))` -/
def P9194416756182079827.Spec : Prop :=
  ∀ n, P9194416756182079827.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P6052884066249219612

`Δ[A160664(n)]/A348977(n+1)`
-/

namespace A348979.P6052884066249219612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P6052884066249219612

namespace A348979

/-- `Δ[A160664(n)]/A348977(n+1)` -/
def P6052884066249219612.Spec : Prop :=
  ∀ n, P6052884066249219612.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P10591373722846092685

`abs(Δ[A330725(n)]/A348977(n+1))`
-/

namespace A348979.P10591373722846092685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) - f1 n : ℚ) / (A348977 (n + 1) : ℚ)|

end

end A348979.P10591373722846092685

namespace A348979

/-- `abs(Δ[A330725(n)]/A348977(n+1))` -/
def P10591373722846092685.Spec : Prop :=
  ∀ n, P10591373722846092685.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P3983174238810701356

`abs(A143348(n+1)/A348977(n+1))`
-/

namespace A348979.P3983174238810701356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A143348 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)|

end

end A348979.P3983174238810701356

namespace A348979

/-- `abs(A143348(n+1)/A348977(n+1))` -/
def P3983174238810701356.Spec : Prop :=
  ∀ n, P3983174238810701356.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P6787332959893531044

`sqrt(A072861(n+1))/A348977(n+1)`
-/

namespace A348979.P6787332959893531044
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) / (A348977 (n + 1) : ℝ)

end

end A348979.P6787332959893531044

namespace A348979

/-- `sqrt(A072861(n+1))/A348977(n+1)` -/
def P6787332959893531044.Spec : Prop :=
  ∀ n, P6787332959893531044.a n = (A348979 (n + 1) : ℝ)

end A348979

/-! ## A348979.P13892827439104624126

`(A333783(n+1)+A332993(n+1))/A348977(n+1)`
-/

namespace A348979.P13892827439104624126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333783 (n + 1) + A332993 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P13892827439104624126

namespace A348979

/-- `(A333783(n+1)+A332993(n+1))/A348977(n+1)` -/
def P13892827439104624126.Spec : Prop :=
  ∀ n, P13892827439104624126.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P16380413786832130784

`(A333784(n+1)+A332994(n+1))/A348977(n+1)`
-/

namespace A348979.P16380413786832130784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333784 (n + 1) + A332994 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P16380413786832130784

namespace A348979

/-- `(A333784(n+1)+A332994(n+1))/A348977(n+1)` -/
def P16380413786832130784.Spec : Prop :=
  ∀ n, P16380413786832130784.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P7116010803627608863

`A348978(n+1)+A333783(n+1)/A348977(n+1)`
-/

namespace A348979.P7116010803627608863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348978 (n + 1) : ℚ) + (A333783 (n + 1) : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P7116010803627608863

namespace A348979

/-- `A348978(n+1)+A333783(n+1)/A348977(n+1)` -/
def P7116010803627608863.Spec : Prop :=
  ∀ n, P7116010803627608863.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P9360188464473824848

`A000203(n+1)/A332993(n+1)*A348978(n+1)`
-/

namespace A348979.P9360188464473824848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A332993 (n + 1) : ℚ) * (A348978 (n + 1) : ℚ)

end

end A348979.P9360188464473824848

namespace A348979

/-- `A000203(n+1)/A332993(n+1)*A348978(n+1)` -/
def P9360188464473824848.Spec : Prop :=
  ∀ n, P9360188464473824848.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P8572980202352531599

`A000720(A067161(n+1))/A348977(n+1)`
-/

namespace A348979.P8572980202352531599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000720 (A067161 (n + 1)).toNat : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P8572980202352531599

namespace A348979

/-- `A000720(A067161(n+1))/A348977(n+1)` -/
def P8572980202352531599.Spec : Prop :=
  ∀ n, P8572980202352531599.a n = (A348979 (n + 1) : ℚ)

end A348979

/-! ## A348979.P8186458493050553965

`A003602(A002659(n+1))/A348977(n+1)`
-/

namespace A348979.P8186458493050553965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003602 (A002659 (n + 1)).toNat : ℚ) / (A348977 (n + 1) : ℚ)

end

end A348979.P8186458493050553965

namespace A348979

/-- `A003602(A002659(n+1))/A348977(n+1)` -/
def P8186458493050553965.Spec : Prop :=
  ∀ n, P8186458493050553965.a n = (A348979 (n + 1) : ℚ)

end A348979

/-!
# A348980: a(n) = Sum_{d|n} d * A322582(n/d), where A322582(n) = n - A003958(n), and A003958 is fully multiplicative with a(p) = (p-1).

The programs for A348980, the canonical program `A348980.P7651113664669267661` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348980 has offset 1).

The definition of A348980 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A322582, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348980.P7651113664669267661

`∑{d}[n+1, #*A322582((n+1)/#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348980

/-- `∑{d}[n+1, #*A322582((n+1)/#)]` -/
def P7651113664669267661.Spec : Prop :=
  ∀ n, P7651113664669267661.a n = A348980 (n + 1)

theorem P7651113664669267661.correct : P7651113664669267661.Spec := by
  intro n
  simp only [A348980, Nat.add_sub_cancel]

end A348980

/-! ## A348980.P10011471114815597672

`A038040(n+1)-A349130(n+1)`
-/

namespace A348980.P10011471114815597672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - A349130 (n + 1)

end

end A348980.P10011471114815597672

namespace A348980

/-- `A038040(n+1)-A349130(n+1)` -/
def P10011471114815597672.Spec : Prop :=
  ∀ n, P10011471114815597672.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P16123108672224824967

`∑{d}[1+n, A348981(#)]`
-/

namespace A348980.P16123108672224824967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A348981 d

end

end A348980.P16123108672224824967

namespace A348980

/-- `∑{d}[1+n, A348981(#)]` -/
def P16123108672224824967.Spec : Prop :=
  ∀ n, P16123108672224824967.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P1462400097569819065

`(n+1)*∑{d}[n+1, C(#, n+1)!]-A349130(n+1)`
-/

namespace A348980.P1462400097569819065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∑ d ∈ Nat.divisors (f1 n), Nat.factorial (Nat.choose d (n + 1))) : ℕ) : ℤ) - A349130 (n + 1)

end

end A348980.P1462400097569819065

namespace A348980

/-- `(n+1)*∑{d}[n+1, C(#, n+1)!]-A349130(n+1)` -/
def P1462400097569819065.Spec : Prop :=
  ∀ n, P1462400097569819065.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P6133540881263191028

`(n+1)*A000005(n+1)-A349130(n+1)`
-/

namespace A348980.P6133540881263191028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000005 (n + 1) - A349130 (n + 1)

end

end A348980.P6133540881263191028

namespace A348980

/-- `(n+1)*A000005(n+1)-A349130(n+1)` -/
def P6133540881263191028.Spec : Prop :=
  ∀ n, P6133540881263191028.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P3053625040404509589

`∑{d}[n+1, A008836(#)*A348982((n+1)/#)]`
-/

namespace A348980.P3053625040404509589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A348982 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348980.P3053625040404509589

namespace A348980

/-- `∑{d}[n+1, A008836(#)*A348982((n+1)/#)]` -/
def P3053625040404509589.Spec : Prop :=
  ∀ n, P3053625040404509589.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P17403205084847561968

`∑{d}[n+1, A055615(#)*A348983((n+1)/#)]`
-/

namespace A348980.P17403205084847561968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A348983 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348980.P17403205084847561968

namespace A348980

/-- `∑{d}[n+1, A055615(#)*A348983((n+1)/#)]` -/
def P17403205084847561968.Spec : Prop :=
  ∀ n, P17403205084847561968.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P9865564039723738977

`A349170(n+1)-(A349139(n+1)+A349129(n+1))`
-/

namespace A348980.P9865564039723738977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349170 (n + 1) - (A349139 (n + 1) + A349129 (n + 1))

end

end A348980.P9865564039723738977

namespace A348980

/-- `A349170(n+1)-(A349139(n+1)+A349129(n+1))` -/
def P9865564039723738977.Spec : Prop :=
  ∀ n, P9865564039723738977.a n = A348980 (n + 1)

end A348980

/-! ## A348980.P7052172138149769431

`A349170(n+1)-(A349140(n+1)+A349130(n+1))`
-/

namespace A348980.P7052172138149769431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349170 (n + 1) - (A349140 (n + 1) + A349130 (n + 1))

end

end A348980.P7052172138149769431

namespace A348980

/-- `A349170(n+1)-(A349140(n+1)+A349130(n+1))` -/
def P7052172138149769431.Spec : Prop :=
  ∀ n, P7052172138149769431.a n = A348980 (n + 1)

end A348980

/-!
# A348981: a(n) = Sum_{d|n} phi(n/d) * A322582(d), where A322582(n) = n - A003958(n), and A003958 is fully multiplicative with a(p) = (p-1).

The programs for A348981, the canonical program `A348981.P6979830065070060988` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348981 has offset 1).

The definition of A348981 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A322582, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348981.P16476763877953404374

`A018804(n+1)-A349131(n+1)`
-/

namespace A348981.P16476763877953404374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018804 (n + 1) - A349131 (n + 1)

end

end A348981.P16476763877953404374

namespace A348981

/-- `A018804(n+1)-A349131(n+1)` -/
def P16476763877953404374.Spec : Prop :=
  ∀ n, P16476763877953404374.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P6979830065070060988

`∑{d}[n+1, A000010((n+1)/#)*A322582(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348981

/-- `∑{d}[n+1, A000010((n+1)/#)*A322582(#)]` -/
def P6979830065070060988.Spec : Prop :=
  ∀ n, P6979830065070060988.a n = A348981 (n + 1)

theorem P6979830065070060988.correct : P6979830065070060988.Spec := by
  intro n
  simp only [A348981, Nat.add_sub_cancel]

end A348981

/-! ## A348981.P12950701484549677855

`∑{d}[n+1, A008683((n+1)/#)*A348980(#)]`
-/

namespace A348981.P12950701484549677855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A348980 d

end

end A348981.P12950701484549677855

namespace A348981

/-- `∑{d}[n+1, A008683((n+1)/#)*A348980(#)]` -/
def P12950701484549677855.Spec : Prop :=
  ∀ n, P12950701484549677855.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P17728087978125586972

`∑{#}[n, A322582(gcd(n+1, #))]`
-/

namespace A348981.P17728087978125586972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A322582 (Nat.gcd (n + 1) k)

end

end A348981.P17728087978125586972

namespace A348981

/-- `∑{#}[n, A322582(gcd(n+1, #))]` -/
def P17728087978125586972.Spec : Prop :=
  ∀ n, P17728087978125586972.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P15537009504574232442

`Δ[A209981(n)/32]-A349131(n+1)`
-/

namespace A348981.P15537009504574232442
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209981 n : ℚ) / 32

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A349131 (n + 1) : ℚ)

end

end A348981.P15537009504574232442

namespace A348981

/-- `Δ[A209981(n)/32]-A349131(n+1)` -/
def P15537009504574232442.Spec : Prop :=
  ∀ n, P15537009504574232442.a n = (A348981 (n + 1) : ℚ)

end A348981

/-! ## A348981.P8325140113687369237

`∑[Δ[A209295(n)]-1]-A349131(n+1)`
-/

namespace A348981.P8325140113687369237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A349131 (n + 1)

end

end A348981.P8325140113687369237

namespace A348981

/-- `∑[Δ[A209295(n)]-1]-A349131(n+1)` -/
def P8325140113687369237.Spec : Prop :=
  ∀ n, P8325140113687369237.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P4351516111828879643

`A006579(n+1)+1+n-A349131(n+1)`
-/

namespace A348981.P4351516111828879643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006579 (n + 1) + 1 + (n : ℤ) - A349131 (n + 1)

end

end A348981.P4351516111828879643

namespace A348981

/-- `A006579(n+1)+1+n-A349131(n+1)` -/
def P4351516111828879643.Spec : Prop :=
  ∀ n, P4351516111828879643.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P14167212745628849083

`A209295(n+1)-(n+1)-A349131(n+1)`
-/

namespace A348981.P14167212745628849083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209295 (n + 1) - (n + 1 : ℤ) - A349131 (n + 1)

end

end A348981.P14167212745628849083

namespace A348981

/-- `A209295(n+1)-(n+1)-A349131(n+1)` -/
def P14167212745628849083.Spec : Prop :=
  ∀ n, P14167212745628849083.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P156538209563570506

`A268631(n+1)+Δ[n²]-A349131(n+1)`
-/

namespace A348981.P156538209563570506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268631 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) - A349131 (n + 1)

end

end A348981.P156538209563570506

namespace A348981

/-- `A268631(n+1)+Δ[n²]-A349131(n+1)` -/
def P156538209563570506.Spec : Prop :=
  ∀ n, P156538209563570506.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P394970985029802263

`∑{d}[n+1, A046692(#)*A348983((n+1)/#)]`
-/

namespace A348981.P394970985029802263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A348983 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348981.P394970985029802263

namespace A348981

/-- `∑{d}[n+1, A046692(#)*A348983((n+1)/#)]` -/
def P394970985029802263.Spec : Prop :=
  ∀ n, P394970985029802263.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P14486265515763799849

`∑{d}[n+1, A158522(#)*A348982((n+1)/#)]`
-/

namespace A348981.P14486265515763799849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158522 d * A348982 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348981.P14486265515763799849

namespace A348981

/-- `∑{d}[n+1, A158522(#)*A348982((n+1)/#)]` -/
def P14486265515763799849.Spec : Prop :=
  ∀ n, P14486265515763799849.a n = A348981 (n + 1)

end A348981

/-! ## A348981.P653221506863132968

`A349171(n+1)-(A349141(n+1)+A349131(n+1))`
-/

namespace A348981.P653221506863132968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349171 (n + 1) - (A349141 (n + 1) + A349131 (n + 1))

end

end A348981.P653221506863132968

namespace A348981

/-- `A349171(n+1)-(A349141(n+1)+A349131(n+1))` -/
def P653221506863132968.Spec : Prop :=
  ∀ n, P653221506863132968.a n = A348981 (n + 1)

end A348981

/-!
# A348982: a(n) = Sum_{d|n} psi(n/d) * A322582(d), where psi is Dedekind psi (A001615), A322582(n) = n - A003958(n), and A003958 is fully multiplicative with a(p) = (p-1).

The programs for A348982, the canonical program `A348982.P3645871020152581300` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348982 has offset 1).

The definition of A348982 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A322582, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348982.P11925930229995224239

`A327251(n+1)-A349132(n+1)`
-/

namespace A348982.P11925930229995224239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327251 (n + 1) - A349132 (n + 1)

end

end A348982.P11925930229995224239

namespace A348982

/-- `A327251(n+1)-A349132(n+1)` -/
def P11925930229995224239.Spec : Prop :=
  ∀ n, P11925930229995224239.a n = A348982 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11925930229995224239.correct : P11925930229995224239.Spec := by
  intro n
  simp only [A348982, Nat.add_sub_cancel, A348982.P11925930229995224239.a, A348982.P3645871020152581300.f1, A348982.P3645871020152581300.a, A001615, A001615.P12078511981713404634.a, A322582, A322582.P8560399753878851377.a, A327251, A327251.P797972638567740504.f1, A327251.P797972638567740504.a, A349132, A349132.P869711925521774844.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003958, A003958.P196685604458257440.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A322577, A322577.P2466038700097355167.f1, A322577.P2466038700097355167.a, A063659, A063659.P17976112420004081821.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A063658, A063658.P2835377320300210005.f1, A063658.P2835377320300210005.a, A120007, A120007.P17212889191585270917.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348982

/-! ## A348982.P3645871020152581300

`∑{d}[n+1, A001615((n+1)/#)*A322582(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348982

/-- `∑{d}[n+1, A001615((n+1)/#)*A322582(#)]` -/
def P3645871020152581300.Spec : Prop :=
  ∀ n, P3645871020152581300.a n = A348982 (n + 1)

theorem P3645871020152581300.correct : P3645871020152581300.Spec := by
  intro n
  simp only [A348982, Nat.add_sub_cancel]

end A348982

/-! ## A348982.P12132534447976322005

`∑{d}[n+1, A008966(#)*A348980((n+1)/#)]`
-/

namespace A348982.P12132534447976322005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A348980 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348982.P12132534447976322005

namespace A348982

/-- `∑{d}[n+1, A008966(#)*A348980((n+1)/#)]` -/
def P12132534447976322005.Spec : Prop :=
  ∀ n, P12132534447976322005.a n = A348982 (n + 1)

end A348982

/-! ## A348982.P18085015728826135697

`∑{d}[n+1, A034444(#)*A348981((n+1)/#)]`
-/

namespace A348982.P18085015728826135697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A348981 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348982.P18085015728826135697

namespace A348982

/-- `∑{d}[n+1, A034444(#)*A348981((n+1)/#)]` -/
def P18085015728826135697.Spec : Prop :=
  ∀ n, P18085015728826135697.a n = A348982 (n + 1)

end A348982

/-! ## A348982.P13899031078466745015

`∑{d}[n+1, A328729(#)*A348983((n+1)/#)]`
-/

namespace A348982.P13899031078466745015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328729 d * A348983 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348982.P13899031078466745015

namespace A348982

/-- `∑{d}[n+1, A328729(#)*A348983((n+1)/#)]` -/
def P13899031078466745015.Spec : Prop :=
  ∀ n, P13899031078466745015.a n = A348982 (n + 1)

end A348982

/-! ## A348982.P12186756328817959518

`A349172(n+1)-(A349142(n+1)+A349132(n+1))`
-/

namespace A348982.P12186756328817959518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349172 (n + 1) - (A349142 (n + 1) + A349132 (n + 1))

end

end A348982.P12186756328817959518

namespace A348982

/-- `A349172(n+1)-(A349142(n+1)+A349132(n+1))` -/
def P12186756328817959518.Spec : Prop :=
  ∀ n, P12186756328817959518.a n = A348982 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12186756328817959518.correct : P12186756328817959518.Spec := by
  intro n
  simp only [A348982, Nat.add_sub_cancel, A348982.P12186756328817959518.a, A348982.P3645871020152581300.f1, A348982.P3645871020152581300.a, A001615, A001615.P12078511981713404634.a, A322582, A322582.P8560399753878851377.a, A349132, A349132.P869711925521774844.a, A349142, A349142.P2043599666543959663.f1, A349142.P2043599666543959663.a, A349172, A349172.P9409775987477653705.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003958, A003958.P196685604458257440.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A327251, A327251.P797972638567740504.f1, A327251.P797972638567740504.a, A348507, A348507.P8468116905144779811.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A322577, A322577.P2466038700097355167.f1, A322577.P2466038700097355167.a, A014963, A014963.P5975177236000282614.a, A063659, A063659.P17976112420004081821.a, A120007, A120007.P17212889191585270917.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A348982

/-!
# A348983: a(n) = Sum_{d|n} A038040(d) * A322582(n/d), where A038040(n) = n*d(n), A322582(n) = n - A003958(n), and A003958 is fully multiplicative with a(p) = (p-1).

The programs for A348983, the canonical program `A348983.P369901415120582114` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348983 has offset 1).

The definition of A348983 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A322582, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348983.P13130046007357734622

`∑{d}[n+1, #*A348980((n+1)/#)]`
-/

namespace A348983.P13130046007357734622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A348980 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348983.P13130046007357734622

namespace A348983

/-- `∑{d}[n+1, #*A348980((n+1)/#)]` -/
def P13130046007357734622.Spec : Prop :=
  ∀ n, P13130046007357734622.a n = A348983 (n + 1)

end A348983

/-! ## A348983.P8768533226890208014

`∑{d}[n+1, A000203(#)*A348981((n+1)/#)]`
-/

namespace A348983.P8768533226890208014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A348981 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348983.P8768533226890208014

namespace A348983

/-- `∑{d}[n+1, A000203(#)*A348981((n+1)/#)]` -/
def P8768533226890208014.Spec : Prop :=
  ∀ n, P8768533226890208014.a n = A348983 (n + 1)

end A348983

/-! ## A348983.P12985655028574874710

`∑{d}[n+1, A038040((n+1)/#)*A322582(#)]`
-/

namespace A348983.P12985655028574874710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038040 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A322582 d

end

end A348983.P12985655028574874710

namespace A348983

/-- `∑{d}[n+1, A038040((n+1)/#)*A322582(#)]` -/
def P12985655028574874710.Spec : Prop :=
  ∀ n, P12985655028574874710.a n = A348983 (n + 1)

end A348983

/-! ## A348983.P369901415120582114

`∑{d}[n+1, A038040(#)*A322582((n+1)/#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348983

/-- `∑{d}[n+1, A038040(#)*A322582((n+1)/#)]` -/
def P369901415120582114.Spec : Prop :=
  ∀ n, P369901415120582114.a n = A348983 (n + 1)

theorem P369901415120582114.correct : P369901415120582114.Spec := by
  intro n
  simp only [A348983, Nat.add_sub_cancel]

end A348983

/-! ## A348983.P9684505624203060798

`∑{d}[n+1, A206369(#)*A348982((n+1)/#)]`
-/

namespace A348983.P9684505624203060798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A206369 d * A348982 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A348983.P9684505624203060798

namespace A348983

/-- `∑{d}[n+1, A206369(#)*A348982((n+1)/#)]` -/
def P9684505624203060798.Spec : Prop :=
  ∀ n, P9684505624203060798.a n = A348983 (n + 1)

end A348983

/-!
# A348984: a(n) = gcd(sigma(n), A325973(n)), where A325973 is the arithmetic mean of {sum of squarefree divisors} and {sum of unitary divisors}.

The programs for A348984, the canonical program `A348984.P8034432277354798354` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348984 has offset 1).

The definition of A348984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348984.P1667696245684693176

`A000203(n+1)/A348985(n+1)`
-/

namespace A348984.P1667696245684693176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P1667696245684693176

namespace A348984

/-- `A000203(n+1)/A348985(n+1)` -/
def P1667696245684693176.Spec : Prop :=
  ∀ n, P1667696245684693176.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P6996869251808947074

`A325973(n+1)/A348986(n+1)`
-/

namespace A348984.P6996869251808947074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325973 (n + 1) : ℚ) / (A348986 (n + 1) : ℚ)

end

end A348984.P6996869251808947074

namespace A348984

/-- `A325973(n+1)/A348986(n+1)` -/
def P6996869251808947074.Spec : Prop :=
  ∀ n, P6996869251808947074.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P8034432277354798354

`gcd(A000203(n+1), A325973(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A348984

/-- `gcd(A000203(n+1), A325973(n+1))` -/
def P8034432277354798354.Spec : Prop :=
  ∀ n, (P8034432277354798354.a n : ℤ) = A348984 (n + 1)

theorem P8034432277354798354.correct : P8034432277354798354.Spec := by
  intro n
  simp only [A348984, Nat.add_sub_cancel]

end A348984

/-! ## A348984.P17784255926718069232

`gcd(A000203(n+1), A325974(n+1))`
-/

namespace A348984.P17784255926718069232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A325974 (n + 1))

end

end A348984.P17784255926718069232

namespace A348984

/-- `gcd(A000203(n+1), A325974(n+1))` -/
def P17784255926718069232.Spec : Prop :=
  ∀ n, (P17784255926718069232.a n : ℤ) = A348984 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17784255926718069232.correct : P17784255926718069232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348984] [A348984.P17784255926718069232.a, A348984.P8034432277354798354.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A325973, A325973.P1592013717773654083.a, A325974, A325974.P5304343172121658747.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a]

end A348984

/-! ## A348984.P5949688617739176701

`gcd(A325973(n+1), A325974(n+1))`
-/

namespace A348984.P5949688617739176701
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A325973 (n + 1)) (A325974 (n + 1))

end

end A348984.P5949688617739176701

namespace A348984

/-- `gcd(A325973(n+1), A325974(n+1))` -/
def P5949688617739176701.Spec : Prop :=
  ∀ n, (P5949688617739176701.a n : ℤ) = A348984 (n + 1)

end A348984

/-! ## A348984.P17029477994220923884

`gcd(∑{d}[n+1, #], A325974(n+1))`
-/

namespace A348984.P17029477994220923884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A325974 (n + 1))

end

end A348984.P17029477994220923884

namespace A348984

/-- `gcd(∑{d}[n+1, #], A325974(n+1))` -/
def P17029477994220923884.Spec : Prop :=
  ∀ n, (P17029477994220923884.a n : ℤ) = A348984 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17029477994220923884.correct : P17029477994220923884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348984] [A348984.P17029477994220923884.f1, A348984.P17029477994220923884.a, A348984.P8034432277354798354.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A325973, A325973.P1592013717773654083.a, A325974, A325974.P5304343172121658747.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a]

end A348984

/-! ## A348984.P15896177556886148098

`Δ[A160664(n)]/A348985(n+1)`
-/

namespace A348984.P15896177556886148098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P15896177556886148098

namespace A348984

/-- `Δ[A160664(n)]/A348985(n+1)` -/
def P15896177556886148098.Spec : Prop :=
  ∀ n, P15896177556886148098.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P7210598067285883053

`abs(Δ[A330725(n)])/A348985(n+1)`
-/

namespace A348984.P7210598067285883053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|f1 (n + 1) - f1 n| : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P7210598067285883053

namespace A348984

/-- `abs(Δ[A330725(n)])/A348985(n+1)` -/
def P7210598067285883053.Spec : Prop :=
  ∀ n, P7210598067285883053.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P3556035340743222132

`A074400(n+1)/(2*A348985(n+1))`
-/

namespace A348984.P3556035340743222132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / (2 * A348985 (n + 1) : ℚ)

end

end A348984.P3556035340743222132

namespace A348984

/-- `A074400(n+1)/(2*A348985(n+1))` -/
def P3556035340743222132.Spec : Prop :=
  ∀ n, P3556035340743222132.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P14418896861938357615

`(A048146(n+1)+A034448(n+1))/A348985(n+1)`
-/

namespace A348984.P14418896861938357615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048146 (n + 1) + A034448 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P14418896861938357615

namespace A348984

/-- `(A048146(n+1)+A034448(n+1))/A348985(n+1)` -/
def P14418896861938357615.Spec : Prop :=
  ∀ n, P14418896861938357615.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P16479600584962268718

`(A162296(n+1)+A048250(n+1))/A348985(n+1)`
-/

namespace A348984.P16479600584962268718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162296 (n + 1) + A048250 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P16479600584962268718

namespace A348984

/-- `(A162296(n+1)+A048250(n+1))/A348985(n+1)` -/
def P16479600584962268718.Spec : Prop :=
  ∀ n, P16479600584962268718.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P580922133216167838

`(A064212(n+1)-A034448(n+1))/A348985(n+1)`
-/

namespace A348984.P580922133216167838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064212 (n + 1) - A034448 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P580922133216167838

namespace A348984

/-- `(A064212(n+1)-A034448(n+1))/A348985(n+1)` -/
def P580922133216167838.Spec : Prop :=
  ∀ n, P580922133216167838.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P6330502472492805735

`(A003959(n+1)-A348029(n+1))/A348985(n+1)`
-/

namespace A348984.P6330502472492805735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) - A348029 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P6330502472492805735

namespace A348984

/-- `(A003959(n+1)-A348029(n+1))/A348985(n+1)` -/
def P6330502472492805735.Spec : Prop :=
  ∀ n, P6330502472492805735.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P996859535837271413

`A348503(n+1)*A348504(n+1)/A348985(n+1)`
-/

namespace A348984.P996859535837271413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348503 (n + 1) * A348504 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P996859535837271413

namespace A348984

/-- `A348503(n+1)*A348504(n+1)/A348985(n+1)` -/
def P996859535837271413.Spec : Prop :=
  ∀ n, P996859535837271413.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P14128063330420655716

`A348946(n+1)*A348948(n+1)/A348985(n+1)`
-/

namespace A348984.P14128063330420655716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348946 (n + 1) * A348948 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ)

end

end A348984.P14128063330420655716

namespace A348984

/-- `A348946(n+1)*A348948(n+1)/A348985(n+1)` -/
def P14128063330420655716.Spec : Prop :=
  ∀ n, P14128063330420655716.a n = (A348984 (n + 1) : ℚ)

end A348984

/-! ## A348984.P1829731965838360859

`A004526(A074400(n+1)/A348985(n+1))`
-/

namespace A348984.P1829731965838360859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.roundAway ((A074400 (n + 1) : ℚ) / (A348985 (n + 1) : ℚ))).toNat

end

end A348984.P1829731965838360859

namespace A348984

/-- `A004526(A074400(n+1)/A348985(n+1))` -/
def P1829731965838360859.Spec : Prop :=
  ∀ n, P1829731965838360859.a n = A348984 (n + 1)

end A348984

/-!
# A348985: Numerator of ratio sigma(n) / A325973(n), where A325973 is the arithmetic mean of {sum of squarefree divisors} and {sum of unitary divisors}.

The programs for A348985, the canonical program `A348985.P13379498630196334524` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348985 has offset 1).

The definition of A348985 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348985.P13379498630196334524

`A000203(n+1)/A348984(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348985

/-- `A000203(n+1)/A348984(n+1)` -/
def P13379498630196334524.Spec : Prop :=
  ∀ n, P13379498630196334524.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P229871693902534465

`A000203(n+1)/gcd(A000203(n+1), A325973(n+1))`
-/

namespace A348985.P229871693902534465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A325973 (n + 1)) : ℚ)

end

end A348985.P229871693902534465

namespace A348985

/-- `A000203(n+1)/gcd(A000203(n+1), A325973(n+1))` -/
def P229871693902534465.Spec : Prop :=
  ∀ n, P229871693902534465.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P11248072822443047982

`∑{d}[n+1, #/A348984(n+1)]`
-/

namespace A348985.P11248072822443047982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P11248072822443047982

namespace A348985

/-- `∑{d}[n+1, #/A348984(n+1)]` -/
def P11248072822443047982.Spec : Prop :=
  ∀ n, P11248072822443047982.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P2823396828257914860

`(A048146(n+1)+A034448(n+1))/A348984(n+1)`
-/

namespace A348985.P2823396828257914860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048146 (n + 1) + A034448 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P2823396828257914860

namespace A348985

/-- `(A048146(n+1)+A034448(n+1))/A348984(n+1)` -/
def P2823396828257914860.Spec : Prop :=
  ∀ n, P2823396828257914860.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P8142710960863726915

`(A162296(n+1)+A048250(n+1))/A348984(n+1)`
-/

namespace A348985.P8142710960863726915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162296 (n + 1) + A048250 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P8142710960863726915

namespace A348985

/-- `(A162296(n+1)+A048250(n+1))/A348984(n+1)` -/
def P8142710960863726915.Spec : Prop :=
  ∀ n, P8142710960863726915.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P4126870708172823278

`(A325974(n+1)+A325973(n+1))/A348984(n+1)`
-/

namespace A348985.P4126870708172823278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325974 (n + 1) + A325973 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P4126870708172823278

namespace A348985

/-- `(A325974(n+1)+A325973(n+1))/A348984(n+1)` -/
def P4126870708172823278.Spec : Prop :=
  ∀ n, P4126870708172823278.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P16908877529017099796

`A348986(n+1)+A325974(n+1)/A348984(n+1)`
-/

namespace A348985.P16908877529017099796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348986 (n + 1) : ℚ) + (A325974 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P16908877529017099796

namespace A348985

/-- `A348986(n+1)+A325974(n+1)/A348984(n+1)` -/
def P16908877529017099796.Spec : Prop :=
  ∀ n, P16908877529017099796.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P7091217028528935000

`(A348944(n+1)-A348945(n+1))/A348984(n+1)`
-/

namespace A348985.P7091217028528935000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348944 (n + 1) - A348945 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P7091217028528935000

namespace A348985

/-- `(A348944(n+1)-A348945(n+1))/A348984(n+1)` -/
def P7091217028528935000.Spec : Prop :=
  ∀ n, P7091217028528935000.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P3023451491189401440

`A000203(n+1)/A325973(n+1)*A348986(n+1)`
-/

namespace A348985.P3023451491189401440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A325973 (n + 1) : ℚ) * (A348986 (n + 1) : ℚ)

end

end A348985.P3023451491189401440

namespace A348985

/-- `A000203(n+1)/A325973(n+1)*A348986(n+1)` -/
def P3023451491189401440.Spec : Prop :=
  ∀ n, P3023451491189401440.a n = (A348985 (n + 1) : ℚ)

end A348985

/-! ## A348985.P17320772224725736784

`A348946(n+1)*A348948(n+1)/A348984(n+1)`
-/

namespace A348985.P17320772224725736784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348946 (n + 1) * A348948 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348985.P17320772224725736784

namespace A348985

/-- `A348946(n+1)*A348948(n+1)/A348984(n+1)` -/
def P17320772224725736784.Spec : Prop :=
  ∀ n, P17320772224725736784.a n = (A348985 (n + 1) : ℚ)

end A348985

/-!
# A348986: Denominator of ratio sigma(n) / A325973(n), where A325973 is the arithmetic mean of {sum of squarefree divisors} and {sum of unitary divisors}.

The programs for A348986, the canonical program `A348986.P14080058604187377946` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348986 has offset 1).

The definition of A348986 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348986.P14080058604187377946

`A325973(n+1)/A348984(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348986

/-- `A325973(n+1)/A348984(n+1)` -/
def P14080058604187377946.Spec : Prop :=
  ∀ n, P14080058604187377946.a n = (A348986 (n + 1) : ℚ)

end A348986

/-! ## A348986.P395471853416804583

`A325973(n+1)/gcd(A000203(n+1), A325973(n+1))`
-/

namespace A348986.P395471853416804583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325973 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A325973 (n + 1)) : ℚ)

end

end A348986.P395471853416804583

namespace A348986

/-- `A325973(n+1)/gcd(A000203(n+1), A325973(n+1))` -/
def P395471853416804583.Spec : Prop :=
  ∀ n, P395471853416804583.a n = (A348986 (n + 1) : ℚ)

end A348986

/-! ## A348986.P10140688725297492099

`(A000203(n+1)-A325974(n+1))/A348984(n+1)`
-/

namespace A348986.P10140688725297492099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - A325974 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348986.P10140688725297492099

namespace A348986

/-- `(A000203(n+1)-A325974(n+1))/A348984(n+1)` -/
def P10140688725297492099.Spec : Prop :=
  ∀ n, P10140688725297492099.a n = (A348986 (n + 1) : ℚ)

end A348986

/-! ## A348986.P9627123273588643212

`A348985(n+1)-A325974(n+1)/A348984(n+1)`
-/

namespace A348986.P9627123273588643212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348985 (n + 1) : ℚ) - (A325974 (n + 1) : ℚ) / (A348984 (n + 1) : ℚ)

end

end A348986.P9627123273588643212

namespace A348986

/-- `A348985(n+1)-A325974(n+1)/A348984(n+1)` -/
def P9627123273588643212.Spec : Prop :=
  ∀ n, P9627123273588643212.a n = (A348986 (n + 1) : ℚ)

end A348986

/-! ## A348986.P5758655434235168904

`A325973(n+1)/A000203(n+1)*A348985(n+1)`
-/

namespace A348986.P5758655434235168904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325973 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ) * (A348985 (n + 1) : ℚ)

end

end A348986.P5758655434235168904

namespace A348986

/-- `A325973(n+1)/A000203(n+1)*A348985(n+1)` -/
def P5758655434235168904.Spec : Prop :=
  ∀ n, P5758655434235168904.a n = (A348986 (n + 1) : ℚ)

end A348986

/-!
# A348987: a(n) = gcd(sigma(n), A332994(n)).

The programs for A348987, the canonical program `A348987.P12412784051833771184` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348987 has offset 1).

The definition of A348987 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348987.P11263144025970980905

`A000203(n+1)/A348989(n+1)`
-/

namespace A348987.P11263144025970980905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348989 (n + 1) : ℚ)

end

end A348987.P11263144025970980905

namespace A348987

/-- `A000203(n+1)/A348989(n+1)` -/
def P11263144025970980905.Spec : Prop :=
  ∀ n, P11263144025970980905.a n = (A348987 (n + 1) : ℚ)

end A348987

/-! ## A348987.P6074189298832527709

`A332994(n+1)/A348988(n+1)`
-/

namespace A348987.P6074189298832527709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332994 (n + 1) : ℚ) / (A348988 (n + 1) : ℚ)

end

end A348987.P6074189298832527709

namespace A348987

/-- `A332994(n+1)/A348988(n+1)` -/
def P6074189298832527709.Spec : Prop :=
  ∀ n, P6074189298832527709.a n = (A348987 (n + 1) : ℚ)

end A348987

/-! ## A348987.P12412784051833771184

`gcd(A000203(n+1), A332994(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348987

/-- `gcd(A000203(n+1), A332994(n+1))` -/
def P12412784051833771184.Spec : Prop :=
  ∀ n, (P12412784051833771184.a n : ℤ) = A348987 (n + 1)

theorem P12412784051833771184.correct : P12412784051833771184.Spec := by
  intro n
  simp only [A348987, Nat.add_sub_cancel]

end A348987

/-! ## A348987.P7816051197813200312

`gcd(A000203(n+1), A333784(n+1))`
-/

namespace A348987.P7816051197813200312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A333784 (n + 1))

end

end A348987.P7816051197813200312

namespace A348987

/-- `gcd(A000203(n+1), A333784(n+1))` -/
def P7816051197813200312.Spec : Prop :=
  ∀ n, (P7816051197813200312.a n : ℤ) = A348987 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7816051197813200312.correct : P7816051197813200312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348987] [A348987.P7816051197813200312.a, A348987.P12412784051833771184.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A332994, A332994.P8797339182167292350.a, A333784, A333784.P5112711257938794451.a, A052126, A052126.P1944428405920482243.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A348987

/-! ## A348987.P4255943147172248925

`gcd(A332994(n+1), A333784(n+1))`
-/

namespace A348987.P4255943147172248925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A332994 (n + 1)) (A333784 (n + 1))

end

end A348987.P4255943147172248925

namespace A348987

/-- `gcd(A332994(n+1), A333784(n+1))` -/
def P4255943147172248925.Spec : Prop :=
  ∀ n, (P4255943147172248925.a n : ℤ) = A348987 (n + 1)

end A348987

/-! ## A348987.P1984823674174473313

`gcd(∑{d}[n+1, #], A333784(n+1))`
-/

namespace A348987.P1984823674174473313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A333784 (n + 1))

end

end A348987.P1984823674174473313

namespace A348987

/-- `gcd(∑{d}[n+1, #], A333784(n+1))` -/
def P1984823674174473313.Spec : Prop :=
  ∀ n, (P1984823674174473313.a n : ℤ) = A348987 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1984823674174473313.correct : P1984823674174473313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A348987] [A348987.P1984823674174473313.f1, A348987.P1984823674174473313.a, A348987.P12412784051833771184.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A332994, A332994.P8797339182167292350.a, A333784, A333784.P5112711257938794451.a, A052126, A052126.P1944428405920482243.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A348987

/-! ## A348987.P13094134067729077591

`gcd(Δ[A160664(n)], A332994(n+1))`
-/

namespace A348987.P13094134067729077591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A332994 (n + 1))

end

end A348987.P13094134067729077591

namespace A348987

/-- `gcd(Δ[A160664(n)], A332994(n+1))` -/
def P13094134067729077591.Spec : Prop :=
  ∀ n, (P13094134067729077591.a n : ℤ) = A348987 (n + 1)

end A348987

/-! ## A348987.P1779896153335825199

`gcd(Δ[A330725(n)], A333784(n+1))`
-/

namespace A348987.P1779896153335825199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A333784 (n + 1))

end

end A348987.P1779896153335825199

namespace A348987

/-- `gcd(Δ[A330725(n)], A333784(n+1))` -/
def P1779896153335825199.Spec : Prop :=
  ∀ n, (P1779896153335825199.a n : ℤ) = A348987 (n + 1)

end A348987

/-! ## A348987.P11737691331343873644

`gcd(A322382(n+1)+1+n, A009278(n+1))`
-/

namespace A348987.P11737691331343873644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A322382 (n + 1) + 1 + (n : ℤ)) (A009278 (n + 1))

end

end A348987.P11737691331343873644

namespace A348987

/-- `gcd(A322382(n+1)+1+n, A009278(n+1))` -/
def P11737691331343873644.Spec : Prop :=
  ∀ n, (P11737691331343873644.a n : ℤ) = A348987 (n + 1)

end A348987

/-! ## A348987.P16366579370513563711

`gcd(A009278(n+1), A332994(A000027(n+1)))`
-/

namespace A348987.P16366579370513563711
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009278 (n + 1)) (A332994 (A000027 (n + 1)).toNat)

end

end A348987.P16366579370513563711

namespace A348987

/-- `gcd(A009278(n+1), A332994(A000027(n+1)))` -/
def P16366579370513563711.Spec : Prop :=
  ∀ n, (P16366579370513563711.a n : ℤ) = A348987 (n + 1)

end A348987

/-!
# A348988: Numerator of A332994(n) / sigma(n).

The programs for A348988, the canonical program `A348988.P10464308939748732985` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348988 has offset 1).

The definition of A348988 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348988.P2726916133006105015

`A332994(n+1)/gcd(A000203(n+1), A332994(n+1))`
-/

namespace A348988.P2726916133006105015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332994 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A332994 (n + 1)) : ℚ)

end

end A348988.P2726916133006105015

namespace A348988

/-- `A332994(n+1)/gcd(A000203(n+1), A332994(n+1))` -/
def P2726916133006105015.Spec : Prop :=
  ∀ n, P2726916133006105015.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P10464308939748732985

`A332994(n+1)/A348987(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348988

/-- `A332994(n+1)/A348987(n+1)` -/
def P10464308939748732985.Spec : Prop :=
  ∀ n, P10464308939748732985.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P13917999410914078846

`A332994(n+1)/gcd(∑{d}[n+1, #], A333784(n+1))`
-/

namespace A348988.P13917999410914078846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332994 (n + 1) : ℚ) / (Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A333784 (n + 1)) : ℚ)

end

end A348988.P13917999410914078846

namespace A348988

/-- `A332994(n+1)/gcd(∑{d}[n+1, #], A333784(n+1))` -/
def P13917999410914078846.Spec : Prop :=
  ∀ n, P13917999410914078846.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P439819208000551740

`A332994(n+1)/A000203(n+1)*A348989(n+1)`
-/

namespace A348988.P439819208000551740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332994 (n + 1) : ℚ) / (A000203 (n + 1) : ℚ) * (A348989 (n + 1) : ℚ)

end

end A348988.P439819208000551740

namespace A348988

/-- `A332994(n+1)/A000203(n+1)*A348989(n+1)` -/
def P439819208000551740.Spec : Prop :=
  ∀ n, P439819208000551740.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P6923234773765725257

`(A322382(n+1)+1+n)/A348987(n+1)`
-/

namespace A348988.P6923234773765725257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (n + 1) + 1 + (n : ℤ) : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P6923234773765725257

namespace A348988

/-- `(A322382(n+1)+1+n)/A348987(n+1)` -/
def P6923234773765725257.Spec : Prop :=
  ∀ n, P6923234773765725257.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P3407740093511474283

`A322382(A020338(n+1))/A348987(n+1)`
-/

namespace A348988.P3407740093511474283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (A020338 (n + 1)).toNat : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P3407740093511474283

namespace A348988

/-- `A322382(A020338(n+1))/A348987(n+1)` -/
def P3407740093511474283.Spec : Prop :=
  ∀ n, P3407740093511474283.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P346019125121852851

`A322382(A053024(n+1))/A348987(n+1)`
-/

namespace A348988.P346019125121852851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (A053024 (n + 1)).toNat : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P346019125121852851

namespace A348988

/-- `A322382(A053024(n+1))/A348987(n+1)` -/
def P346019125121852851.Spec : Prop :=
  ∀ n, P346019125121852851.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P8821675643492764630

`A322382(A119416(n+1))/A348987(n+1)`
-/

namespace A348988.P8821675643492764630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (A119416 (n + 1)).toNat : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P8821675643492764630

namespace A348988

/-- `A322382(A119416(n+1))/A348987(n+1)` -/
def P8821675643492764630.Spec : Prop :=
  ∀ n, P8821675643492764630.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P15087536426017513832

`A322382(A129598(n+1))/A348987(n+1)`
-/

namespace A348988.P15087536426017513832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (A129598 (n + 1)).toNat : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P15087536426017513832

namespace A348988

/-- `A322382(A129598(n+1))/A348987(n+1)` -/
def P15087536426017513832.Spec : Prop :=
  ∀ n, P15087536426017513832.a n = (A348988 (n + 1) : ℚ)

end A348988

/-! ## A348988.P9597961584371175909

`A322382(A256017(n+1))/A348987(n+1)`
-/

namespace A348988.P9597961584371175909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322382 (A256017 (n + 1)).toNat : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348988.P9597961584371175909

namespace A348988

/-- `A322382(A256017(n+1))/A348987(n+1)` -/
def P9597961584371175909.Spec : Prop :=
  ∀ n, P9597961584371175909.a n = (A348988 (n + 1) : ℚ)

end A348988

/-!
# A348989: Denominator of A332994(n) / sigma(n).

The programs for A348989, the canonical program `A348989.P3881012856814254505` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348989 has offset 1).

The definition of A348989 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348989.P3881012856814254505

`A000203(n+1)/gcd(A000203(n+1), A332994(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348989

/-- `A000203(n+1)/gcd(A000203(n+1), A332994(n+1))` -/
def P3881012856814254505.Spec : Prop :=
  ∀ n, P3881012856814254505.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P18168702730243023677

`A000203(n+1)/A348987(n+1)`
-/

namespace A348989.P18168702730243023677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348989.P18168702730243023677

namespace A348989

/-- `A000203(n+1)/A348987(n+1)` -/
def P18168702730243023677.Spec : Prop :=
  ∀ n, P18168702730243023677.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P1795867362388107223

`A000203(n+1)/gcd(∑{d}[n+1, #], A333784(n+1))`
-/

namespace A348989.P1795867362388107223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A333784 (n + 1)) : ℚ)

end

end A348989.P1795867362388107223

namespace A348989

/-- `A000203(n+1)/gcd(∑{d}[n+1, #], A333784(n+1))` -/
def P1795867362388107223.Spec : Prop :=
  ∀ n, P1795867362388107223.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P3780381588493577990

`A000203(n+1)/A332994(n+1)*A348988(n+1)`
-/

namespace A348989.P3780381588493577990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A332994 (n + 1) : ℚ) * (A348988 (n + 1) : ℚ)

end

end A348989.P3780381588493577990

namespace A348989

/-- `A000203(n+1)/A332994(n+1)*A348988(n+1)` -/
def P3780381588493577990.Spec : Prop :=
  ∀ n, P3780381588493577990.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P10941794415670651138

`(A039653(n+1)+1)/A000027(A332994(n+1)/A348988(n+1))`
-/

namespace A348989.P10941794415670651138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039653 (n + 1) + 1 : ℚ) / (A000027 (SequenceMachineLib.roundAway ((A332994 (n + 1) : ℚ) / (A348988 (n + 1) : ℚ))).toNat : ℚ)

end

end A348989.P10941794415670651138

namespace A348989

/-- `(A039653(n+1)+1)/A000027(A332994(n+1)/A348988(n+1))` -/
def P10941794415670651138.Spec : Prop :=
  ∀ n, P10941794415670651138.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P12760020172884410861

`Δ[A160664(n)]/A348987(n+1)`
-/

namespace A348989.P12760020172884410861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348989.P12760020172884410861

namespace A348989

/-- `Δ[A160664(n)]/A348987(n+1)` -/
def P12760020172884410861.Spec : Prop :=
  ∀ n, P12760020172884410861.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P12464344993294600931

`abs(Δ[A330725(n)]/A348987(n+1))`
-/

namespace A348989.P12464344993294600931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) - f1 n : ℚ) / (A348987 (n + 1) : ℚ)|

end

end A348989.P12464344993294600931

namespace A348989

/-- `abs(Δ[A330725(n)]/A348987(n+1))` -/
def P12464344993294600931.Spec : Prop :=
  ∀ n, P12464344993294600931.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P9224785584875063864

`abs(A143348(n+1)/A348987(n+1))`
-/

namespace A348989.P9224785584875063864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A143348 (n + 1) : ℚ) / (A348987 (n + 1) : ℚ)|

end

end A348989.P9224785584875063864

namespace A348989

/-- `abs(A143348(n+1)/A348987(n+1))` -/
def P9224785584875063864.Spec : Prop :=
  ∀ n, P9224785584875063864.a n = (A348989 (n + 1) : ℚ)

end A348989

/-! ## A348989.P4730022703253735553

`sqrt(A072861(n+1))/A348987(n+1)`
-/

namespace A348989.P4730022703253735553
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) / (A348987 (n + 1) : ℝ)

end

end A348989.P4730022703253735553

namespace A348989

/-- `sqrt(A072861(n+1))/A348987(n+1)` -/
def P4730022703253735553.Spec : Prop :=
  ∀ n, P4730022703253735553.a n = (A348989 (n + 1) : ℝ)

end A348989

/-! ## A348989.P6347482659956818500

`(A333783(n+1)+A332993(n+1))/A348987(n+1)`
-/

namespace A348989.P6347482659956818500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A333783 (n + 1) + A332993 (n + 1) : ℚ) / (A348987 (n + 1) : ℚ)

end

end A348989.P6347482659956818500

namespace A348989

/-- `(A333783(n+1)+A332993(n+1))/A348987(n+1)` -/
def P6347482659956818500.Spec : Prop :=
  ∀ n, P6347482659956818500.a n = (A348989 (n + 1) : ℚ)

end A348989

/-!
# A348990: a(n) = n / gcd(n, A003961(n)), where A003961(n) is fully multiplicative function with a(prime(k)) = prime(k+1).

The programs for A348990, the canonical program `A348990.P9008814680679274139` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348990 has offset 1).

The definition of A348990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348990.P9008814680679274139

`(n+1)/A322361(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348990

/-- `(n+1)/A322361(n+1)` -/
def P9008814680679274139.Spec : Prop :=
  ∀ n, P9008814680679274139.a n = (A348990 (n + 1) : ℚ)

end A348990

/-! ## A348990.P17866336784379451296

`(n+1)/gcd(n+1, A003961(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348990.P17866336784379451296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A003961 (n + 1)) : ℚ)

end

end A348990.P17866336784379451296

namespace A348990

/-- `(n+1)/gcd(n+1, A003961(n+1))` -/
def P17866336784379451296.Spec : Prop :=
  ∀ n, P17866336784379451296.a n = (A348990 (n + 1) : ℚ)

end A348990

/-! ## A348990.P4693931127466771511

`A319627(A003961(n+1))`
-/

namespace A348990.P4693931127466771511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319627 (A003961 (n + 1)).toNat

end

end A348990.P4693931127466771511

namespace A348990

/-- `A319627(A003961(n+1))` -/
def P4693931127466771511.Spec : Prop :=
  ∀ n, P4693931127466771511.a n = A348990 (n + 1)

end A348990

/-! ## A348990.P7609955646824751529

`(n+1)/A003961(A330749(n+1))`
-/

namespace A348990.P7609955646824751529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A003961 (A330749 (n + 1)).toNat : ℚ)

end

end A348990.P7609955646824751529

namespace A348990

/-- `(n+1)/A003961(A330749(n+1))` -/
def P7609955646824751529.Spec : Prop :=
  ∀ n, P7609955646824751529.a n = (A348990 (n + 1) : ℚ)

end A348990

/-! ## A348990.P5003597062375584389

`(n+1)/A330749(A045965(n+1))`
-/

namespace A348990.P5003597062375584389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A330749 (A045965 (n + 1)).toNat : ℚ)

end

end A348990.P5003597062375584389

namespace A348990

/-- `(n+1)/A330749(A045965(n+1))` -/
def P5003597062375584389.Spec : Prop :=
  ∀ n, P5003597062375584389.a n = (A348990 (n + 1) : ℚ)

end A348990

/-!
# A348991: a(n) = A333791(A276086(n)).

The programs for A348991, the canonical program `A348991.P15825205112431336988` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348991 has offset 0).

The definition of A348991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348991.P15825205112431336988

`A333791(A276086(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348991

/-- `A333791(A276086(n))` -/
def P15825205112431336988.Spec : Prop :=
  ∀ n, P15825205112431336988.a n = A348991 n

theorem P15825205112431336988.correct : P15825205112431336988.Spec := by
  intro n
  simp only [A348991]

end A348991

/-!
# A348992: a(n) = A000265(sigma(n)) / gcd(sigma(n), A003961(n)), where A003961(n) is fully multiplicative with a(prime(k)) = prime(k+1), and sigma is the sum of divisors function.

The programs for A348992, the canonical program `A348992.P12661163686237205488` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348992 has offset 1).

The definition of A348992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348992.P5399930928589844674

`A000265(A349162(n+1))`
-/

namespace A348992.P5399930928589844674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A349162 (n + 1)).toNat

end

end A348992.P5399930928589844674

namespace A348992

/-- `A000265(A349162(n+1))` -/
def P5399930928589844674.Spec : Prop :=
  ∀ n, P5399930928589844674.a n = A348992 (n + 1)

end A348992

/-! ## A348992.P12661163686237205488

`A161942(n+1)/A342671(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A348992

/-- `A161942(n+1)/A342671(n+1)` -/
def P12661163686237205488.Spec : Prop :=
  ∀ n, P12661163686237205488.a n = (A348992 (n + 1) : ℚ)

end A348992

/-! ## A348992.P2673726148556827165

`A000265(A000203(n+1))/gcd(A000203(n+1), A003961(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348992.P2673726148556827165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (A000203 (n + 1)).toNat : ℚ) / (Int.gcd (A000203 (n + 1)) (A003961 (n + 1)) : ℚ)

end

end A348992.P2673726148556827165

namespace A348992

/-- `A000265(A000203(n+1))/gcd(A000203(n+1), A003961(n+1))` -/
def P2673726148556827165.Spec : Prop :=
  ∀ n, P2673726148556827165.a n = (A348992 (n + 1) : ℚ)

end A348992

/-! ## A348992.P3810960138921772485

`A003961(A348993(n+1))`
-/

namespace A348992.P3810960138921772485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A348993 (n + 1)).toNat

end

end A348992.P3810960138921772485

namespace A348992

/-- `A003961(A348993(n+1))` -/
def P3810960138921772485.Spec : Prop :=
  ∀ n, P3810960138921772485.a n = A348992 (n + 1)

end A348992

/-! ## A348992.P17743710561783295338

`A349162(n+1)/A082903(n+1)`
-/

namespace A348992.P17743710561783295338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349162 (n + 1) : ℚ) / (A082903 (n + 1) : ℚ)

end

end A348992.P17743710561783295338

namespace A348992

/-- `A349162(n+1)/A082903(n+1)` -/
def P17743710561783295338.Spec : Prop :=
  ∀ n, P17743710561783295338.a n = (A348992 (n + 1) : ℚ)

end A348992

/-! ## A348992.P9664240456657368547

`gcd(A161942(n+1), A349162(n+1))`
-/

namespace A348992.P9664240456657368547
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A161942 (n + 1)) (A349162 (n + 1))

end

end A348992.P9664240456657368547

namespace A348992

/-- `gcd(A161942(n+1), A349162(n+1))` -/
def P9664240456657368547.Spec : Prop :=
  ∀ n, (P9664240456657368547.a n : ℤ) = A348992 (n + 1)

end A348992

/-! ## A348992.P8368181744118520579

`A161942(n+1)/A003961(n+1)*A349161(n+1)`
-/

namespace A348992.P8368181744118520579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161942 (n + 1) : ℚ) / (A003961 (n + 1) : ℚ) * (A349161 (n + 1) : ℚ)

end

end A348992.P8368181744118520579

namespace A348992

/-- `A161942(n+1)/A003961(n+1)*A349161(n+1)` -/
def P8368181744118520579.Spec : Prop :=
  ∀ n, P8368181744118520579.a n = (A348992 (n + 1) : ℚ)

end A348992

/-! ## A348992.P10151836821151105929

`A003961(A350073(n+1))/A342671(n+1)`
-/

namespace A348992.P10151836821151105929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (A350073 (n + 1)).toNat : ℚ) / (A342671 (n + 1) : ℚ)

end

end A348992.P10151836821151105929

namespace A348992

/-- `A003961(A350073(n+1))/A342671(n+1)` -/
def P10151836821151105929.Spec : Prop :=
  ∀ n, P10151836821151105929.a n = (A348992 (n + 1) : ℚ)

end A348992

/-! ## A348992.P201629887284799107

`A028234(2*A349162(n+1))`
-/

namespace A348992.P201629887284799107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (2 * A349162 (n + 1)).toNat

end

end A348992.P201629887284799107

namespace A348992

/-- `A028234(2*A349162(n+1))` -/
def P201629887284799107.Spec : Prop :=
  ∀ n, P201629887284799107.a n = A348992 (n + 1)

end A348992

/-!
# A348993: a(n) = A064989(sigma(n) / gcd(sigma(n), A003961(n))), where A003961 shifts the prime factorization of n one step towards larger primes, while A064989 shifts it back towards smaller primes, and sigma is the sum of divisors function.

The programs for A348993, the canonical program `A348993.P3859083894911945124` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348993 has offset 1).

The definition of A348993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A064989(A000203(n+1)/gcd(A000203(n+1), A003961(n+1)))` (program `A348993.P3859083894911945124`, by `A348993.P3859083894911945124.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A348993.P13881550542698472109

`A064989(A348992(n+1))`
-/

namespace A348993.P13881550542698472109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A348992 (n + 1)).toNat

end

end A348993.P13881550542698472109

namespace A348993

/-- `A064989(A348992(n+1))` -/
def P13881550542698472109.Spec : Prop :=
  ∀ n, P13881550542698472109.a n = A348993 (n + 1)

end A348993

/-! ## A348993.P7983426067509428432

`A064989(A349162(n+1))`
-/

namespace A348993.P7983426067509428432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A349162 (n + 1)).toNat

end

end A348993.P7983426067509428432

namespace A348993

/-- `A064989(A349162(n+1))` -/
def P7983426067509428432.Spec : Prop :=
  ∀ n, P7983426067509428432.a n = A348993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7983426067509428432.correct : P7983426067509428432.Spec := by
  intro n
  simp only [A348993, Nat.add_sub_cancel, A348993.P7983426067509428432.a, A348993.P3859083894911945124.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A349162, A349162.P4701200943170105662.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A342671, A342671.P9094584972548148984.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348993

/-! ## A348993.P3859083894911945124

`A064989(A000203(n+1)/gcd(A000203(n+1), A003961(n+1)))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A348993

/-- `A064989(A000203(n+1)/gcd(A000203(n+1), A003961(n+1)))` -/
def P3859083894911945124.Spec : Prop :=
  ∀ n, P3859083894911945124.a n = A348993 (n + 1)

theorem P3859083894911945124.correct : P3859083894911945124.Spec := by
  intro n
  simp only [A348993, Nat.add_sub_cancel]

end A348993

/-! ## A348993.P13150873070643502152

`A350073(n+1)/A349163(n+1)`
-/

namespace A348993.P13150873070643502152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350073 (n + 1) : ℚ) / (A349163 (n + 1) : ℚ)

end

end A348993.P13150873070643502152

namespace A348993

/-- `A350073(n+1)/A349163(n+1)` -/
def P13150873070643502152.Spec : Prop :=
  ∀ n, P13150873070643502152.a n = (A348993 (n + 1) : ℚ)

end A348993

/-! ## A348993.P1976217312599741573

`A350073(n+1)/A064989(A342671(n+1))`
-/

namespace A348993.P1976217312599741573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350073 (n + 1) : ℚ) / (A064989 (A342671 (n + 1)).toNat : ℚ)

end

end A348993.P1976217312599741573

namespace A348993

/-- `A350073(n+1)/A064989(A342671(n+1))` -/
def P1976217312599741573.Spec : Prop :=
  ∀ n, P1976217312599741573.a n = (A348993 (n + 1) : ℚ)

end A348993

/-! ## A348993.P17679733624609343528

`A064989(A000203(n+1))/A349163(n+1)`
-/

namespace A348993.P17679733624609343528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064989 (A000203 (n + 1)).toNat : ℚ) / (A349163 (n + 1) : ℚ)

end

end A348993.P17679733624609343528

namespace A348993

/-- `A064989(A000203(n+1))/A349163(n+1)` -/
def P17679733624609343528.Spec : Prop :=
  ∀ n, P17679733624609343528.a n = (A348993 (n + 1) : ℚ)

end A348993

/-! ## A348993.P710131958732794808

`A246277(3*A348992(n+1))`
-/

namespace A348993.P710131958732794808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (3 * A348992 (n + 1)).toNat

end

end A348993.P710131958732794808

namespace A348993

/-- `A246277(3*A348992(n+1))` -/
def P710131958732794808.Spec : Prop :=
  ∀ n, P710131958732794808.a n = A348993 (n + 1)

end A348993

/-!
# A348994: a(n) = A003961(n) / gcd(n, A003961(n)), where A003961(n) is fully multiplicative with a(prime(k)) = prime(k+1).

The programs for A348994, the canonical program `A348994.P10230310546806871422` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348994 has offset 1).

The definition of A348994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A348994.P11208360725147384970

`A003961(n+1)/gcd(n+1, A003961(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A348994.P11208360725147384970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A003961 (n + 1)) : ℚ)

end

end A348994.P11208360725147384970

namespace A348994

/-- `A003961(n+1)/gcd(n+1, A003961(n+1))` -/
def P11208360725147384970.Spec : Prop :=
  ∀ n, P11208360725147384970.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P10230310546806871422

`A319626(A003961(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A348994

/-- `A319626(A003961(n+1))` -/
def P10230310546806871422.Spec : Prop :=
  ∀ n, P10230310546806871422.a n = A348994 (n + 1)

theorem P10230310546806871422.correct : P10230310546806871422.Spec := by
  intro n
  simp only [A348994, Nat.add_sub_cancel]

end A348994

/-! ## A348994.P14511232300000724295

`lcm(n+1, A003961(n+1))/(n+1)`
-/

namespace A348994.P14511232300000724295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A003961 (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A348994.P14511232300000724295

namespace A348994

/-- `lcm(n+1, A003961(n+1))/(n+1)` -/
def P14511232300000724295.Spec : Prop :=
  ∀ n, P14511232300000724295.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P1049629030192807891

`A003961(n+1)/A322361(n+1)`
-/

namespace A348994.P1049629030192807891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) : ℚ) / (A322361 (n + 1) : ℚ)

end

end A348994.P1049629030192807891

namespace A348994

/-- `A003961(n+1)/A322361(n+1)` -/
def P1049629030192807891.Spec : Prop :=
  ∀ n, P1049629030192807891.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P12514296496104634421

`A003961((n+1)/A330749(n+1))`
-/

namespace A348994.P12514296496104634421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A330749 (n + 1) : ℚ))).toNat

end

end A348994.P12514296496104634421

namespace A348994

/-- `A003961((n+1)/A330749(n+1))` -/
def P12514296496104634421.Spec : Prop :=
  ∀ n, P12514296496104634421.a n = A348994 (n + 1)

end A348994

/-! ## A348994.P2201873632500003114

`A003961(n+1)/gcd(A003961(n+1), A030640(n))`
-/

namespace A348994.P2201873632500003114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) : ℚ) / (Int.gcd (A003961 (n + 1)) (A030640 n) : ℚ)

end

end A348994.P2201873632500003114

namespace A348994

/-- `A003961(n+1)/gcd(A003961(n+1), A030640(n))` -/
def P2201873632500003114.Spec : Prop :=
  ∀ n, P2201873632500003114.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P15176182457363495822

`(A348937(n+1)+A003415(n+1))/A322361(n+1)`
-/

namespace A348994.P15176182457363495822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348937 (n + 1) + A003415 (n + 1) : ℚ) / (A322361 (n + 1) : ℚ)

end

end A348994.P15176182457363495822

namespace A348994

/-- `(A348937(n+1)+A003415(n+1))/A322361(n+1)` -/
def P15176182457363495822.Spec : Prop :=
  ∀ n, P15176182457363495822.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P3825085013338873415

`A003961(n+1)*A324644(n+1)/A379487(n+1)`
-/

namespace A348994.P3825085013338873415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) * A324644 (n + 1) : ℚ) / (A379487 (n + 1) : ℚ)

end

end A348994.P3825085013338873415

namespace A348994

/-- `A003961(n+1)*A324644(n+1)/A379487(n+1)` -/
def P3825085013338873415.Spec : Prop :=
  ∀ n, P3825085013338873415.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P15263237353360713843

`A342671(n+1)/A322361(n+1)*A349161(n+1)`
-/

namespace A348994.P15263237353360713843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A342671 (n + 1) : ℚ) / (A322361 (n + 1) : ℚ) * (A349161 (n + 1) : ℚ)

end

end A348994.P15263237353360713843

namespace A348994

/-- `A342671(n+1)/A322361(n+1)*A349161(n+1)` -/
def P15263237353360713843.Spec : Prop :=
  ∀ n, P15263237353360713843.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P5644772668020342704

`A003961(n+1)/A000265(n+1)*A003961(A319627(n+1))`
-/

namespace A348994.P5644772668020342704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003961 (n + 1) : ℚ) / (A000265 (n + 1) : ℚ) * (A003961 (A319627 (n + 1)).toNat : ℚ)

end

end A348994.P5644772668020342704

namespace A348994

/-- `A003961(n+1)/A000265(n+1)*A003961(A319627(n+1))` -/
def P5644772668020342704.Spec : Prop :=
  ∀ n, P5644772668020342704.a n = (A348994 (n + 1) : ℚ)

end A348994

/-! ## A348994.P14149112118635239511

`A297166(2*(n+1))/gcd(2*(n+1), A297166(2*(n+1)))`
-/

namespace A348994.P14149112118635239511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A297166 (2 * (n + 1)) : ℚ) / (Int.gcd (2 * (n + 1) : ℤ) (A297166 (2 * (n + 1))) : ℚ)

end

end A348994.P14149112118635239511

namespace A348994

/-- `A297166(2*(n+1))/gcd(2*(n+1), A297166(2*(n+1)))` -/
def P14149112118635239511.Spec : Prop :=
  ∀ n, P14149112118635239511.a n = (A348994 (n + 1) : ℚ)

end A348994

/-!
# A348995: Positions of ones in A347084, which is the Dirichlet inverse of (n + arithmetic derivative of n).

The programs for A348995, there is no canonical definition to state claims against.
-/

/-! ## A348995.P4807762602994427051

`eq[1, A347084(n+1)]+1`
-/

namespace A348995.P4807762602994427051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347084 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A348995.P4807762602994427051

/-! ## A348995.P3400110525757395422

`record[A249817(A096458(A025475(n+1)))]`
-/

namespace A348995.P3400110525757395422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (A096458 (A025475 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348995.P3400110525757395422

/-! ## A348995.P4425624052513438170

`record[A250245(A025475(A274533(n+1)))]`
-/

namespace A348995.P4425624052513438170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250245 (A025475 (A274533 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A348995.P4425624052513438170

/-! ## A348995.P7287947024488103401

`A001597(lt[A296188(3*n+2), A001597(3*n+1)])`
-/

namespace A348995.P7287947024488103401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296188 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A348995.P7287947024488103401

/-! ## A348995.P7253149792372110666

`filter[A125007(n+2), A075802(#)]`
-/

namespace A348995.P7253149792372110666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125007 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A348995.P7253149792372110666

/-!
# A348996: a(n) = usigma(A276086(n)), where usigma (A034448) is multiplicative with a(p^e) = (p^e)+1, and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348996, the canonical program `A348996.P7613641597238718429` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348996 has offset 0).

The definition of A348996 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A034448(A276086(n))` (program `A348996.P7613641597238718429`, by `A348996.P7613641597238718429.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A348996.P7613641597238718429

`A034448(A276086(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348996

/-- `A034448(A276086(n))` -/
def P7613641597238718429.Spec : Prop :=
  ∀ n, P7613641597238718429.a n = A348996 n

theorem P7613641597238718429.correct : P7613641597238718429.Spec := by
  intro n
  simp only [A348996]

end A348996

/-! ## A348996.P5483054916555418097

`A324653(n)-A048146(A276086(n))`
-/

namespace A348996.P5483054916555418097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324653 n - A048146 (A276086 n).toNat

end

end A348996.P5483054916555418097

namespace A348996

/-- `A324653(n)-A048146(A276086(n))` -/
def P5483054916555418097.Spec : Prop :=
  ∀ n, P5483054916555418097.a n = A348996 n

/-- Found by the tactic `unfold_references`. -/
theorem P5483054916555418097.correct : P5483054916555418097.Spec := by
  intro n
  simp only [A348996, Nat.add_sub_cancel, A348996.P5483054916555418097.a, A348996.P7613641597238718429.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048146, A048146.P9985884013456677192.a, A276086, A276086.P2628529171982043184.a, A324653, A324653.P8023573940300185720.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A254503, A254503.P16877197465467938331.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002618, A002618.P8397693677428532773.a, A257993, A257993.P18260690725132556195.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348996

/-! ## A348996.P7785728895359567885

`A348949(n)-A348732(A276086(n))`
-/

namespace A348996.P7785728895359567885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A348732 (A276086 n).toNat

end

end A348996.P7785728895359567885

namespace A348996

/-- `A348949(n)-A348732(A276086(n))` -/
def P7785728895359567885.Spec : Prop :=
  ∀ n, P7785728895359567885.a n = A348996 n

/-- Found by the tactic `unfold_references`. -/
theorem P7785728895359567885.correct : P7785728895359567885.Spec := by
  intro n
  simp only [A348996, Nat.add_sub_cancel, A348996.P7785728895359567885.a, A348996.P7613641597238718429.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A276086, A276086.P2628529171982043184.a, A348732, A348732.P348791247222302933.a, A348949, A348949.P12293856470781191875.a, A002110, A002110.P13704446489392701398.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A254503, A254503.P16877197465467938331.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002618, A002618.P8397693677428532773.a, A014963, A014963.P5975177236000282614.a, A257993, A257993.P18260690725132556195.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A348996

/-! ## A348996.P13410463499344508968

`A332882(A276086(n))*A349000(n)`
-/

namespace A348996.P13410463499344508968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332882 (A276086 n).toNat * A349000 n

end

end A348996.P13410463499344508968

namespace A348996

/-- `A332882(A276086(n))*A349000(n)` -/
def P13410463499344508968.Spec : Prop :=
  ∀ n, P13410463499344508968.a n = A348996 n

end A348996

/-! ## A348996.P2614766252571905551

`lcm(A161946(A276086(n)), A348997(n))`
-/

namespace A348996.P2614766252571905551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A161946 (A276086 n).toNat) (A348997 n)

end

end A348996.P2614766252571905551

namespace A348996

/-- `lcm(A161946(A276086(n)), A348997(n))` -/
def P2614766252571905551.Spec : Prop :=
  ∀ n, (P2614766252571905551.a n : ℤ) = A348996 n

end A348996

/-!
# A348997: a(n) = A348733(A276086(n)), where A348733(n) = gcd(A003959(n), A034448(n)), and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348997, the canonical program `A348997.P9513318544021167722` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348997 has offset 0).

The definition of A348997 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348733, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348997.P14424703722906261760

`gcd(A348949(n), A348996(n))`
-/

namespace A348997.P14424703722906261760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A348949 n) (A348996 n)

end

end A348997.P14424703722906261760

namespace A348997

/-- `gcd(A348949(n), A348996(n))` -/
def P14424703722906261760.Spec : Prop :=
  ∀ n, (P14424703722906261760.a n : ℤ) = A348997 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14424703722906261760.correct : P14424703722906261760.Spec := by
  sequence_tactic Tactics.offset_window_closers [A348997] [A348997.P14424703722906261760.a, A348997.P9513318544021167722.a] []

end A348997

/-! ## A348997.P9513318544021167722

`A348733(A276086(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348997

/-- `A348733(A276086(n))` -/
def P9513318544021167722.Spec : Prop :=
  ∀ n, P9513318544021167722.a n = A348997 n

theorem P9513318544021167722.correct : P9513318544021167722.Spec := by
  intro n
  simp only [A348997]

end A348997

/-! ## A348997.P33358918221451143

`gcd(A107904(n), A348996(n))`
-/

namespace A348997.P33358918221451143
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A107904 n) (A348996 n)

end

end A348997.P33358918221451143

namespace A348997

/-- `gcd(A107904(n), A348996(n))` -/
def P33358918221451143.Spec : Prop :=
  ∀ n, (P33358918221451143.a n : ℤ) = A348997 n

end A348997

/-! ## A348997.P13781648052140941377

`A348949(n)/A348734(A276086(n))`
-/

namespace A348997.P13781648052140941377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348949 n : ℚ) / (A348734 (A276086 n).toNat : ℚ)

end

end A348997.P13781648052140941377

namespace A348997

/-- `A348949(n)/A348734(A276086(n))` -/
def P13781648052140941377.Spec : Prop :=
  ∀ n, P13781648052140941377.a n = (A348997 n : ℚ)

end A348997

/-! ## A348997.P12952078894509361331

`A348996(n)/A348735(A276086(n))`
-/

namespace A348997.P12952078894509361331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348996 n : ℚ) / (A348735 (A276086 n).toNat : ℚ)

end

end A348997.P12952078894509361331

namespace A348997

/-- `A348996(n)/A348735(A276086(n))` -/
def P12952078894509361331.Spec : Prop :=
  ∀ n, P12952078894509361331.a n = (A348997 n : ℚ)

end A348997

/-!
# A348998: a(n) = A348928(A276086(n)), where A348928(n) = gcd(n, A003958(n)), and A003958 is multiplicative with a(p^e) = (p-1)^e, and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348998, the canonical program `A348998.P6663999690063335087` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348998 has offset 0).

The definition of A348998 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348928, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348998.P6663999690063335087

`A348928(A276086(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A348998

/-- `A348928(A276086(n))` -/
def P6663999690063335087.Spec : Prop :=
  ∀ n, P6663999690063335087.a n = A348998 n

theorem P6663999690063335087.correct : P6663999690063335087.Spec := by
  intro n
  simp only [A348998]

end A348998

/-! ## A348998.P15264605968518415092

`gcd(A003958(A276086(n)), A276076(n))`
-/

namespace A348998.P15264605968518415092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003958 (A276086 n).toNat) (A276076 n)

end

end A348998.P15264605968518415092

namespace A348998

/-- `gcd(A003958(A276086(n)), A276076(n))` -/
def P15264605968518415092.Spec : Prop :=
  ∀ n, (P15264605968518415092.a n : ℤ) = A348998 n

end A348998

/-! ## A348998.P9428540896632063717

`gcd(A003958(A346101(n)), A276086(n))`
-/

namespace A348998.P9428540896632063717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003958 (A346101 n).toNat) (A276086 n)

end

end A348998.P9428540896632063717

namespace A348998

/-- `gcd(A003958(A346101(n)), A276086(n))` -/
def P9428540896632063717.Spec : Prop :=
  ∀ n, (P9428540896632063717.a n : ℤ) = A348998 n

end A348998

/-! ## A348998.P8740973518229517986

`A126864(A276086(n))`
-/

namespace A348998.P8740973518229517986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126864 (A276086 n).toNat

end

end A348998.P8740973518229517986

namespace A348998

/-- `A126864(A276086(n))` -/
def P8740973518229517986.Spec : Prop :=
  ∀ n, P8740973518229517986.a n = A348998 n

end A348998

/-!
# A348999: a(n) = A348929(A276086(n)), where A348929(n) = gcd(n, A003959(n)), A003959 is multiplicative with a(p^e) = (p+1)^e, and A276086 gives the prime product form of primorial base expansion of n.

The programs for A348999, the canonical program `A348999.P2155400523060654918` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A348999 has offset 0).

The definition of A348999 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348929, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A348999.P11248897473908311200

`gcd(A276086(n), A348949(n))`
-/

namespace A348999.P11248897473908311200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 n) (A348949 n)

end

end A348999.P11248897473908311200

namespace A348999

/-- `gcd(A276086(n), A348949(n))` -/
def P11248897473908311200.Spec : Prop :=
  ∀ n, (P11248897473908311200.a n : ℤ) = A348999 n

end A348999

/-! ## A348999.P3471745354034538117

`gcd(A276086(n), A348950(n))`
-/

namespace A348999.P3471745354034538117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 n) (A348950 n)

end

end A348999.P3471745354034538117

namespace A348999

/-- `gcd(A276086(n), A348950(n))` -/
def P3471745354034538117.Spec : Prop :=
  ∀ n, (P3471745354034538117.a n : ℤ) = A348999 n

end A348999

/-! ## A348999.P2155400523060654918

`A348929(A276086(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A348999

/-- `A348929(A276086(n))` -/
def P2155400523060654918.Spec : Prop :=
  ∀ n, P2155400523060654918.a n = A348999 n

theorem P2155400523060654918.correct : P2155400523060654918.Spec := by
  intro n
  simp only [A348999]

end A348999

/-! ## A348999.P10280668770330613282

`gcd(A346101(n), A348949(A289234(n)))`
-/

namespace A348999.P10280668770330613282
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A346101 n) (A348949 (A289234 n).toNat)

end

end A348999.P10280668770330613282

namespace A348999

/-- `gcd(A346101(n), A348949(A289234(n)))` -/
def P10280668770330613282.Spec : Prop :=
  ∀ n, (P10280668770330613282.a n : ℤ) = A348999 n

end A348999

/-! ## A348999.P903364395875228355

`gcd(A003959(A276086(n)), A276076(n))`
-/

namespace A348999.P903364395875228355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003959 (A276086 n).toNat) (A276076 n)

end

end A348999.P903364395875228355

namespace A348999

/-- `gcd(A003959(A276086(n)), A276076(n))` -/
def P903364395875228355.Spec : Prop :=
  ∀ n, (P903364395875228355.a n : ℤ) = A348999 n

end A348999

