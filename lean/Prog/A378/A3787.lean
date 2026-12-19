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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A378702: Primes p such that 256*p^8 + 1 is prime.

The programs for A378702, there is no canonical definition to state claims against.
-/

/-! ## A378702.P2453629887425123436

`p?[n*A194003(2*n)]`
-/

namespace A378702.P2453629887425123436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A194003 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A378702.P2453629887425123436

/-! ## A378702.P7282623710999543957

`∩[A000040(n+1), A110654(A006314(n+3))]`
-/

namespace A378702.P7282623710999543957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A006314 (n + 3)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378702.P7282623710999543957

/-!
# A378703: Primes p such that 2^(nextprime(p) - p) + p is prime.

The programs for A378703, there is no canonical definition to state claims against.
-/

/-! ## A378703.P9166790356833073694

`A023212(eq[A056924(n+1), A208216(n)])`
-/

namespace A378703.P9166790356833073694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208216 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023212 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A378703.P9166790356833073694

/-!
# A378705: Inverse permutation to A378200.

The programs for A378705, the canonical program `A378705.P17190127622921293561` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378705 has offset 1).

The definition of A378705 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9730 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378705.P7893279120878901423

`fo[A378200(n+1)-1]+1`
-/

namespace A378705.P7893279120878901423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A378705.P7893279120878901423

namespace A378705

/-- `fo[A378200(n+1)-1]+1` -/
def P7893279120878901423.Spec : Prop :=
  ∀ n, (P7893279120878901423.a n : ℤ) = A378705 (n + 1)

end A378705

/-! ## A378705.P10730208006611180969

`A056023(A381663(1+n))`
-/

namespace A378705.P10730208006611180969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A381663 (1 + n)).toNat

end

end A378705.P10730208006611180969

namespace A378705

/-- `A056023(A381663(1+n))` -/
def P10730208006611180969.Spec : Prop :=
  ∀ n, P10730208006611180969.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P17190127622921293561

`A381664(A056023(1+n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378705

/-- `A381664(A056023(1+n))` -/
def P17190127622921293561.Spec : Prop :=
  ∀ n, P17190127622921293561.a n = A378705 (n + 1)

theorem P17190127622921293561.correct : P17190127622921293561.Spec := by
  intro n
  simp only [A378705, Nat.add_sub_cancel]

end A378705

/-! ## A378705.P9138560678211520686

`A378762(A378684(1+n))`
-/

namespace A378705.P9138560678211520686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378762 (A378684 (1 + n)).toNat

end

end A378705.P9138560678211520686

namespace A378705

/-- `A378762(A378684(1+n))` -/
def P9138560678211520686.Spec : Prop :=
  ∀ n, P9138560678211520686.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P12185224834755390617

`A379342(A378200(n+1))`
-/

namespace A378705.P12185224834755390617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A378200 (n + 1)).toNat

end

end A378705.P12185224834755390617

namespace A378705

/-- `A379342(A378200(n+1))` -/
def P12185224834755390617.Spec : Prop :=
  ∀ n, P12185224834755390617.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P1453427890783716035

`A383589(A379343(n+1))`
-/

namespace A378705.P1453427890783716035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A379343 (n + 1)).toNat

end

end A378705.P1453427890783716035

namespace A378705

/-- `A383589(A379343(n+1))` -/
def P1453427890783716035.Spec : Prop :=
  ∀ n, P1453427890783716035.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P13041107751766074930

`A379343(A383723(n+1))`
-/

namespace A378705.P13041107751766074930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A383723 (n + 1)).toNat

end

end A378705.P13041107751766074930

namespace A378705

/-- `A379343(A383723(n+1))` -/
def P13041107751766074930.Spec : Prop :=
  ∀ n, P13041107751766074930.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P13270067188088045314

`A381663(A383589(n+1))`
-/

namespace A378705.P13270067188088045314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381663 (A383589 (n + 1)).toNat

end

end A378705.P13270067188088045314

namespace A378705

/-- `A381663(A383589(n+1))` -/
def P13270067188088045314.Spec : Prop :=
  ∀ n, P13270067188088045314.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P16985622687281112533

`A383723(A381664(n+1))`
-/

namespace A378705.P16985622687281112533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A381664 (n + 1)).toNat

end

end A378705.P16985622687281112533

namespace A378705

/-- `A383723(A381664(n+1))` -/
def P16985622687281112533.Spec : Prop :=
  ∀ n, P16985622687281112533.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P17095880090822199669

`A380200(A056023(A380200(n+1)))`
-/

namespace A378705.P17095880090822199669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380200 (A056023 (A380200 (n + 1)).toNat).toNat

end

end A378705.P17095880090822199669

namespace A378705

/-- `A380200(A056023(A380200(n+1)))` -/
def P17095880090822199669.Spec : Prop :=
  ∀ n, P17095880090822199669.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P14169189170179115877

`A380245(A380245(A056023(n+1)))`
-/

namespace A378705.P14169189170179115877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (A380245 (A056023 (n + 1)).toNat).toNat

end

end A378705.P14169189170179115877

namespace A378705

/-- `A380245(A380245(A056023(n+1)))` -/
def P14169189170179115877.Spec : Prop :=
  ∀ n, P14169189170179115877.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P2024652206963678028

`A378200(A378200(A378762(n+1)))`
-/

namespace A378705.P2024652206963678028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (A378200 (A378762 (n + 1)).toNat).toNat

end

end A378705.P2024652206963678028

namespace A378705

/-- `A378200(A378200(A378762(n+1)))` -/
def P2024652206963678028.Spec : Prop :=
  ∀ n, P2024652206963678028.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P7763839131333066113

`A380815(A378762(A380245(n+1)))`
-/

namespace A378705.P7763839131333066113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380815 (A378762 (A380245 (n + 1)).toNat).toNat

end

end A378705.P7763839131333066113

namespace A378705

/-- `A380815(A378762(A380245(n+1)))` -/
def P7763839131333066113.Spec : Prop :=
  ∀ n, P7763839131333066113.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P17074970491421113546

`A380817(A378762(A381663(n+1)))`
-/

namespace A378705.P17074970491421113546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A378762 (A381663 (n + 1)).toNat).toNat

end

end A378705.P17074970491421113546

namespace A378705

/-- `A380817(A378762(A381663(n+1)))` -/
def P17074970491421113546.Spec : Prop :=
  ∀ n, P17074970491421113546.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P16561681879503837184

`A381968(A378200(A381968(n+1)))`
-/

namespace A378705.P16561681879503837184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A378200 (A381968 (n + 1)).toNat).toNat

end

end A378705.P16561681879503837184

namespace A378705

/-- `A381968(A378200(A381968(n+1)))` -/
def P16561681879503837184.Spec : Prop :=
  ∀ n, P16561681879503837184.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P14500801283743105055

`A382680(A378200(A382680(n+1)))`
-/

namespace A378705.P14500801283743105055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382680 (A378200 (A382680 (n + 1)).toNat).toNat

end

end A378705.P14500801283743105055

namespace A378705

/-- `A382680(A378200(A382680(n+1)))` -/
def P14500801283743105055.Spec : Prop :=
  ∀ n, P14500801283743105055.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P8221039769049430239

`A378684(A381968(A383590(n+1)))`
-/

namespace A378705.P8221039769049430239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A381968 (A383590 (n + 1)).toNat).toNat

end

end A378705.P8221039769049430239

namespace A378705

/-- `A378684(A381968(A383590(n+1)))` -/
def P8221039769049430239.Spec : Prop :=
  ∀ n, P8221039769049430239.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P13678698987804722113

`A383590(A379342(A382679(n+1)))`
-/

namespace A378705.P13678698987804722113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A379342 (A382679 (n + 1)).toNat).toNat

end

end A378705.P13678698987804722113

namespace A378705

/-- `A383590(A379342(A382679(n+1)))` -/
def P13678698987804722113.Spec : Prop :=
  ∀ n, P13678698987804722113.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P4133058241560671765

`A383722(A378200(A383722(n+1)))`
-/

namespace A378705.P4133058241560671765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A378200 (A383722 (n + 1)).toNat).toNat

end

end A378705.P4133058241560671765

namespace A378705

/-- `A383722(A378200(A383722(n+1)))` -/
def P4133058241560671765.Spec : Prop :=
  ∀ n, P4133058241560671765.a n = A378705 (n + 1)

end A378705

/-! ## A378705.P2421167500959027599

`A382679(A380245(A383724(n+1)))`
-/

namespace A378705.P2421167500959027599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (A380245 (A383724 (n + 1)).toNat).toNat

end

end A378705.P2421167500959027599

namespace A378705

/-- `A382679(A380245(A383724(n+1)))` -/
def P2421167500959027599.Spec : Prop :=
  ∀ n, P2421167500959027599.a n = A378705 (n + 1)

end A378705

/-!
# A378707: Array read by ascending antidiagonals: A(n,k) is the total number of inner points of n-Fibonacci polyominoes with k columns, where k > 0.

The programs for A378707, there is no canonical definition to state claims against.
-/

/-! ## A378707.P4223763444423958757

`A351465(A063007(n))`
-/

namespace A378707.P4223763444423958757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351465 (A063007 n).toNat

end

end A378707.P4223763444423958757

/-! ## A378707.P18408594144174878214

`A179076(A303987(n))`
-/

namespace A378707.P18408594144174878214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179076 (A303987 n).toNat

end

end A378707.P18408594144174878214

/-! ## A378707.P7030493754800837506

`A339187(A209695(n+1))`
-/

namespace A378707.P7030493754800837506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339187 (A209695 (n + 1)).toNat

end

end A378707.P7030493754800837506

/-! ## A378707.P3066644283362039155

`A325678(A271034(n+1))`
-/

namespace A378707.P3066644283362039155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (A271034 (n + 1)).toNat

end

end A378707.P3066644283362039155

/-! ## A378707.P6760544040313659331

`A013609(n)-A005361(A080937(n))`
-/

namespace A378707.P6760544040313659331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n - A005361 (A080937 n).toNat

end

end A378707.P6760544040313659331

/-!
# A378708: Circumference of the n-Lucas cube graph.

The programs for A378708, there is no canonical definition to state claims against.
-/

/-! ## A378708.P15875558127672194141

`A199536(A288219(n))`
-/

namespace A378708.P15875558127672194141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199536 (A288219 n).toNat

end

end A378708.P15875558127672194141

/-! ## A378708.P18187080080790080981

`A314254(A000045(n+2))-1`
-/

namespace A378708.P18187080080790080981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314254 (A000045 (n + 2)).toNat - 1

end

end A378708.P18187080080790080981

/-! ## A378708.P8359455518118573485

`A000032(n+4)-Δ[A374047(n+4)]`
-/

namespace A378708.P8359455518118573485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374047 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 4) - (f1 (n + 1) - f1 n)

end

end A378708.P8359455518118573485

/-! ## A378708.P1412322989488408508

`and(A000032(n+4)-1, A070051(2*n+3))`
-/

namespace A378708.P1412322989488408508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000032 (n + 4) - 1) (A070051 (2 * n + 3))

end

end A378708.P1412322989488408508

/-! ## A378708.P9042961964781462737

`A014217(n+4)-A355905(A010000(n))`
-/

namespace A378708.P9042961964781462737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 (n + 4) - A355905 (A010000 n).toNat

end

end A378708.P9042961964781462737

/-!
# A378709: Circumference of the n-Pell graph.

The programs for A378709, there is no canonical definition to state claims against.
-/

/-! ## A378709.P6101907734592412796

`ogf((4+4x+2x^3)/(1-2x-x^2))`
-/

namespace A378709.P6101907734592412796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 4, 0, 2] [1, -2, -1] n

end

end A378709.P6101907734592412796

/-!
# A378710: Positive numbers k such that -k is properly represented by the Pell Form x^2 - 15*y^2.

The programs for A378710, there is no canonical definition to state claims against.
-/

/-! ## A378710.P9103462985566626424

`∩[A237606(n+1), A087642(n+3)]`
-/

namespace A378710.P9103462985566626424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378710.P9103462985566626424

/-! ## A378710.P2317892848124820343

`∩[A237606(n+1), A360247(n+1)]`
-/

namespace A378710.P2317892848124820343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360247 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378710.P2317892848124820343

/-! ## A378710.P17398834256243254117

`∩[A237606(n+1), A326537(n+1)]`
-/

namespace A378710.P17398834256243254117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378710.P17398834256243254117

/-! ## A378710.P14670061173574872882

`∩[A237606(n+1), A340682(n+1)]`
-/

namespace A378710.P14670061173574872882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378710.P14670061173574872882

/-! ## A378710.P15292919463398123974

`∩[A237606(n+1), A301899(n+1)]`
-/

namespace A378710.P15292919463398123974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378710.P15292919463398123974

/-!
# A378716: Triangle read by rows: T(n,k) is the number of k-Fibonacci polyominoes with an area of n, with k > 1.

The programs for A378716, there is no canonical definition to state claims against.
-/

/-! ## A378716.P10663204976509649231

`A384005(A176667(n))`
-/

namespace A378716.P10663204976509649231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384005 (A176667 n).toNat

end

end A378716.P10663204976509649231

/-! ## A378716.P4664938681131056610

`floor(ratio[A383301(A007318(n)+1)+1])`
-/

namespace A378716.P4664938681131056610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383301 (A007318 n + 1).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A378716.P4664938681131056610

/-! ## A378716.P18192585294721222676

`A230614(A080992(n+1))+A168120(n)`
-/

namespace A378716.P18192585294721222676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230614 (A080992 (n + 1)).toNat + A168120 n

end

end A378716.P18192585294721222676

/-! ## A378716.P14699562332231181814

`A325678(C(A238343(n), A339160(n+1)))`
-/

namespace A378716.P14699562332231181814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (Nat.choose (A238343 n).toNat (A339160 (n + 1)).toNat)

end

end A378716.P14699562332231181814

/-! ## A378716.P5965239299391877710

`A333224(C(A152175(n+2), A141021(n)))`
-/

namespace A378716.P5965239299391877710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 (Nat.choose (A152175 (n + 2)).toNat (A141021 n).toNat)

end

end A378716.P5965239299391877710

/-!
# A378717: Products of 4 distinct prime numbers (or tetraprimes) that are deficient.

The programs for A378717, the canonical program `A378717.P13119559545981971589` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378717 has offset 1).

The definition of A378717 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2539 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378717.P13119559545981971589

`filter[A046386(1+n), A294934(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A378717

/-- `filter[A046386(1+n), A294934(#)]` -/
def P13119559545981971589.Spec : Prop :=
  ∀ n, P13119559545981971589.a n = A378717 (n + 1)

theorem P13119559545981971589.correct : P13119559545981971589.Spec := by
  intro n
  simp only [A378717, Nat.add_sub_cancel]

end A378717

/-! ## A378717.P3588657036860741742

`filter[A046386(1+n), A294935(#)]`
-/

namespace A378717.P3588657036860741742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046386 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294935 (f1 j).toNat = 1) n)

end

end A378717.P3588657036860741742

namespace A378717

/-- `filter[A046386(1+n), A294935(#)]` -/
def P3588657036860741742.Spec : Prop :=
  ∀ n, P3588657036860741742.a n = A378717 (n + 1)

end A378717

/-! ## A378717.P14848624449056948039

`filter[A051773(n+1), A353629(#)]`
-/

namespace A378717.P14848624449056948039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353629 (f1 j).toNat = 1) n)

end

end A378717.P14848624449056948039

namespace A378717

/-- `filter[A051773(n+1), A353629(#)]` -/
def P14848624449056948039.Spec : Prop :=
  ∀ n, P14848624449056948039.a n = A378717 (n + 1)

end A378717

/-! ## A378717.P17203731829898554414

`filter[A051773(n+1), A383575(#)]`
-/

namespace A378717.P17203731829898554414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A383575 (f1 j).toNat = 1) n)

end

end A378717.P17203731829898554414

namespace A378717

/-- `filter[A051773(n+1), A383575(#)]` -/
def P17203731829898554414.Spec : Prop :=
  ∀ n, P17203731829898554414.a n = A378717 (n + 1)

end A378717

/-!
# A378718: a(n) is the smallest integer k such that [1,2,...,k] contains a set of n but no more disjoint consecutive subsequences, each having element sum k.

The programs for A378718, there is no canonical definition to state claims against.
-/

/-! ## A378718.P7145203621328455148

`A266531(A383401(n+1)+A001105(n))`
-/

namespace A378718.P7145203621328455148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266531 (A383401 (n + 1) + A001105 n).toNat

end

end A378718.P7145203621328455148

/-! ## A378718.P14838786121961607752

`A137655(A002110(n))*A390148(n+1)`
-/

namespace A378718.P14838786121961607752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137655 (A002110 n).toNat * A390148 (n + 1)

end

end A378718.P14838786121961607752

/-!
# A378720: a(n) is the numerator of the asymptotic density of numbers whose third smallest prime divisor is prime(n).

The programs for A378720, there is no canonical definition to state claims against.
-/

/-! ## A378720.P15611353968937781854

`A371686(n*a(n-1))` with `a(0)=0, a(1)=0`
-/

namespace A378720.P15611353968937781854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A371686 ((n : ℤ) * a (n - 1)).toNat

end

end A378720.P15611353968937781854

/-! ## A378720.P14159429809851136860

`A091705(a(n-1))` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=4`
-/

namespace A378720.P14159429809851136860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 1, 4] fun n a =>
  A091705 (a (n - 1)).toNat

end

end A378720.P14159429809851136860

/-!
# A378721: a(n) is the denominator of the asymptotic density of numbers whose third smallest prime divisor is prime(n).

The programs for A378721, there is no canonical definition to state claims against.
-/

/-! ## A378721.P15244171540674842942

`A328571(A233901(n+1)%A206432(2*n+1))`
-/

namespace A378721.P15244171540674842942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 (Int.tmod (A233901 (n + 1)) (A206432 (2 * n + 1))).toNat

end

end A378721.P15244171540674842942

/-!
# A378723: Triangle read by rows: row n gives denominators of n distinct unit fractions (or Egyptian fractions) summing to 1, where denominators are listed in increasing order and the denominators from largest to smallest are as small as possible.

The programs for A378723, there is no canonical definition to state claims against.
-/

/-! ## A378723.P5905155038425070859

`A216993(n+1)+A185246(A152980(n))`
-/

namespace A378723.P5905155038425070859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216993 (n + 1) + A185246 (A152980 n).toNat

end

end A378723.P5905155038425070859

/-!
# A378724: The number of root fires on a rooted undirected infinite ternary tree with a self-loop at the root, when the chip-firing process starts with 3n chips at the root.

The programs for A378724, the canonical program `A378724.P14155618765579295738` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378724 has offset 1).

The definition of A378724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378724.P14155618765579295738

`a(floor((n-1)/3))+n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378724

/-- `a(floor((n-1)/3))+n` -/
def P14155618765579295738.Spec : Prop :=
  ∀ n, (P14155618765579295738.a n : ℤ) = A378724 (n + 1)

theorem P14155618765579295738.correct : P14155618765579295738.Spec := by
  intro n
  simp only [A378724, Nat.add_sub_cancel]

end A378724

/-! ## A378724.P2855078956884965644

`n+a(ceil(n/3)-1)` with `a(0)=0`
-/

namespace A378724.P2855078956884965644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n + a (⌈(n : ℚ) / 3⌉ - 1).toNat

end

end A378724.P2855078956884965644

namespace A378724

/-- `n+a(ceil(n/3)-1)` -/
def P2855078956884965644.Spec : Prop :=
  ∀ n, (P2855078956884965644.a n : ℤ) = A378724 (n + 1)

end A378724

/-! ## A378724.P2945428749742333260

`n-ceil(-a(A002264(n-1)))` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A378724.P2945428749742333260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - (-a (A002264 (n - 1)).toNat)

end

end A378724.P2945428749742333260

namespace A378724

/-- `n-ceil(-a(A002264(n-1)))` -/
def P2945428749742333260.Spec : Prop :=
  ∀ n, P2945428749742333260.a n = A378724 (n + 1)

end A378724

/-! ## A378724.P11975038683513721525

`ceil(a(floor(A023443(n)/3))+n)` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A378724.P11975038683513721525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(A023443 n : ℚ) / 3⌋.toNat + n

end

end A378724.P11975038683513721525

namespace A378724

/-- `ceil(a(floor(A023443(n)/3))+n)` -/
def P11975038683513721525.Spec : Prop :=
  ∀ n, (P11975038683513721525.a n : ℤ) = A378724 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11975038683513721525.correct : P11975038683513721525.Spec := by
  intro n
  simp only [A378724, Nat.add_sub_cancel, A378724.P11975038683513721525.a, A378724.P14155618765579295738.a, A023443, A023443.P2966051066474347068.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378724

/-! ## A378724.P16772388367196542888

`∪[∑[A378725(n+1)], A002275(n)]`
-/

namespace A378724.P16772388367196542888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378725 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A378724.P16772388367196542888

namespace A378724

/-- `∪[∑[A378725(n+1)], A002275(n)]` -/
def P16772388367196542888.Spec : Prop :=
  ∀ n, (P16772388367196542888.a n : ℤ) = A378724 (n + 1)

end A378724

/-! ## A378724.P7413517057668976089

`∪[∑[A378725(n+1)], A218734(n)]`
-/

namespace A378724.P7413517057668976089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378725 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218734 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A378724.P7413517057668976089

namespace A378724

/-- `∪[∑[A378725(n+1)], A218734(n)]` -/
def P7413517057668976089.Spec : Prop :=
  ∀ n, (P7413517057668976089.a n : ℤ) = A378724 (n + 1)

end A378724

/-! ## A378724.P11985767941030211738

`∪[∑[A378725(n+1)], A400001(n)]`
-/

namespace A378724.P11985767941030211738
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378725 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400001 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A378724.P11985767941030211738

namespace A378724

/-- `∪[∑[A378725(n+1)], A400001(n)]` -/
def P11985767941030211738.Spec : Prop :=
  ∀ n, (P11985767941030211738.a n : ℤ) = A378724 (n + 1)

end A378724

/-!
# A378725: a(n) = A378724(n+1) - A378724(n).

The programs for A378725, the canonical program `A378725.P17767535879698643150` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378725 has offset 1).

The definition of A378725 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A378724, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378725.P17767535879698643150

`A378724(n+2)-A378724(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378725

/-- `A378724(n+2)-A378724(n+1)` -/
def P17767535879698643150.Spec : Prop :=
  ∀ n, P17767535879698643150.a n = A378725 (n + 1)

theorem P17767535879698643150.correct : P17767535879698643150.Spec := by
  intro n
  simp only [A378725, Nat.add_sub_cancel]

end A378725

/-! ## A378725.P14087577497862407106

`Δ[a(floor((n-1)/3))+n]` with `a(0)=0`
-/

namespace A378725.P14087577497862407106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊((n : ℤ) - 1 : ℚ) / 3⌋.toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A378725.P14087577497862407106

namespace A378725

/-- `Δ[a(floor((n-1)/3))+n]` -/
def P14087577497862407106.Spec : Prop :=
  ∀ n, P14087577497862407106.a n = A378725 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14087577497862407106.correct : P14087577497862407106.Spec := by
  intro n
  simp only [A378725, Nat.add_sub_cancel, A378725.P14087577497862407106.f1, A378725.P14087577497862407106.a, A378725.P17767535879698643150.a, A378724, A378724.P14155618765579295738.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378725

/-! ## A378725.P11821091011553818201

`Δ[n+a(ceil(n/3)-1)]` with `a(0)=1`
-/

namespace A378725.P11821091011553818201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n + f1 (⌈(n : ℚ) / 3⌉ - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A378725.P11821091011553818201

namespace A378725

/-- `Δ[n+a(ceil(n/3)-1)]` -/
def P11821091011553818201.Spec : Prop :=
  ∀ n, P11821091011553818201.a n = A378725 (n + 1)

end A378725

/-! ## A378725.P12842293778562181554

`Δ[A378724(1+n)]`
-/

namespace A378725.P12842293778562181554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378724 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378725.P12842293778562181554

namespace A378725

/-- `Δ[A378724(1+n)]` -/
def P12842293778562181554.Spec : Prop :=
  ∀ n, P12842293778562181554.a n = A378725 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12842293778562181554.correct : P12842293778562181554.Spec := by
  intro n
  simp only [A378725, Nat.add_sub_cancel, A378725.P12842293778562181554.f1, A378725.P12842293778562181554.a, A378725.P17767535879698643150.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A378725

/-! ## A378725.P6737060370265477181

`ceil(ratio[1/A054390(n)])`
-/

namespace A378725.P6737060370265477181
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A054390 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) / f1 n⌉

end

end A378725.P6737060370265477181

namespace A378725

/-- `ceil(ratio[1/A054390(n)])` -/
def P6737060370265477181.Spec : Prop :=
  ∀ n, P6737060370265477181.a n = A378725 (n + 1)

end A378725

/-! ## A378725.P12434260435130197946

`runs[fp[A378724(n+1)]]`
-/

namespace A378725.P12434260435130197946
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378724 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A378725.P12434260435130197946

namespace A378725

/-- `runs[fp[A378724(n+1)]]` -/
def P12434260435130197946.Spec : Prop :=
  ∀ n, (P12434260435130197946.a n : ℤ) = A378725 (n + 1)

end A378725

/-! ## A378725.P13903881909447930337

`val(A269867(2*n+3), 2)`
-/

namespace A378725.P13903881909447930337
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A269867 (2 * n + 3)).toNat 2

end

end A378725.P13903881909447930337

namespace A378725

/-- `val(A269867(2*n+3), 2)` -/
def P13903881909447930337.Spec : Prop :=
  ∀ n, (P13903881909447930337.a n : ℤ) = A378725 (n + 1)

end A378725

/-! ## A378725.P8275773584961195037

`A091090(A065361(n+1))`
-/

namespace A378725.P8275773584961195037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A065361 (n + 1)).toNat

end

end A378725.P8275773584961195037

namespace A378725

/-- `A091090(A065361(n+1))` -/
def P8275773584961195037.Spec : Prop :=
  ∀ n, P8275773584961195037.a n = A378725 (n + 1)

end A378725

/-! ## A378725.P7100558842012975290

`A254046(A046901(n+1))`
-/

namespace A378725.P7100558842012975290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254046 (A046901 (n + 1)).toNat

end

end A378725.P7100558842012975290

namespace A378725

/-- `A254046(A046901(n+1))` -/
def P7100558842012975290.Spec : Prop :=
  ∀ n, P7100558842012975290.a n = A378725 (n + 1)

end A378725

/-! ## A378725.P12129008711274605181

`A051064(A338247(n+1))`
-/

namespace A378725.P12129008711274605181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051064 (A338247 (n + 1)).toNat

end

end A378725.P12129008711274605181

namespace A378725

/-- `A051064(A338247(n+1))` -/
def P12129008711274605181.Spec : Prop :=
  ∀ n, P12129008711274605181.a n = A378725 (n + 1)

end A378725

/-! ## A378725.P10727783225021313275

`A277872(eq[A088440(n+1), A277872(n+1)])`
-/

namespace A378725.P10727783225021313275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088440 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277872 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A378725.P10727783225021313275

namespace A378725

/-- `A277872(eq[A088440(n+1), A277872(n+1)])` -/
def P10727783225021313275.Spec : Prop :=
  ∀ n, P10727783225021313275.a n = A378725 (n + 1)

end A378725

/-!
# A378726: The total number of fires on a rooted undirected infinite ternary tree with a self-loop at the root, when the chip-firing process starts with 3n chips at the root.

The programs for A378726, there is no canonical definition to state claims against.
-/

/-! ## A378726.P8976225927013167910

`∑[A378962(n+1)]-A378962(n+1)`
-/

namespace A378726.P8976225927013167910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A378962 (n + 1)

end

end A378726.P8976225927013167910

/-!
# A378727: The total number of fires in a rooted undirected infinite 4-ary tree with a self-loop at the root, when the chip-firing process starts with (4^n-1)/3 chips at the root.

The programs for A378727, the canonical program `A378727.P887667836572898787` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378727 has offset 0).

The definition of A378727 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378727.P887667836572898787

`ogf(x^2/(1-10x+33x^2-40x^3+16x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378727

/-- `ogf(x^2/(1-10x+33x^2-40x^3+16x^4))` -/
def P887667836572898787.Spec : Prop :=
  ∀ n, P887667836572898787.a n = A378727 n

theorem P887667836572898787.correct : P887667836572898787.Spec := by
  intro n
  simp only [A378727]

end A378727

/-! ## A378727.P16997797633226118200

`10*a(n-1)-33*a(n-2)+40*a(n-3)-16*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=10`
-/

namespace A378727.P16997797633226118200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 10] fun n a =>
  10 * a (n - 1) - 33 * a (n - 2) + 40 * a (n - 3) - 16 * a (n - 4)

end

end A378727.P16997797633226118200

namespace A378727

/-- `10*a(n-1)-33*a(n-2)+40*a(n-3)-16*a(n-4)` -/
def P16997797633226118200.Spec : Prop :=
  ∀ n, P16997797633226118200.a n = A378727 n

/-- Found by the tactic `generating_function`. -/
theorem P16997797633226118200.correct : P16997797633226118200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378727, Nat.add_sub_cancel, A378727.P16997797633226118200.a, A378727.P887667836572898787.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378727

/-! ## A378727.P3177637945932484276

`((3*n-5)*4^n+3*n+5)/27`
-/

namespace A378727.P3177637945932484276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 * n : ℤ) - 5) * (4 ^ n : ℤ) + (3 * n : ℤ) + 5 : ℚ) / 27

end

end A378727.P3177637945932484276

namespace A378727

/-- `((3*n-5)*4^n+3*n+5)/27` -/
def P3177637945932484276.Spec : Prop :=
  ∀ n, P3177637945932484276.a n = (A378727 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3177637945932484276.correct : P3177637945932484276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378727, Nat.add_sub_cancel, A378727.P3177637945932484276.a, A378727.P887667836572898787.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A378727

/-! ## A378727.P8544947964632642596

`∑{#}[n, A002450(#)*A002450(n-#)]`
-/

namespace A378727.P8544947964632642596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A002450 k * A002450 (n - k)

end

end A378727.P8544947964632642596

namespace A378727

/-- `∑{#}[n, A002450(#)*A002450(n-#)]` -/
def P8544947964632642596.Spec : Prop :=
  ∀ n, P8544947964632642596.a n = A378727 n

end A378727

/-! ## A378727.P17365119740029656838

`A393175(2*n)-A393177(2*n)`
-/

namespace A378727.P17365119740029656838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393175 (2 * n) - A393177 (2 * n)

end

end A378727.P17365119740029656838

namespace A378727

/-- `A393175(2*n)-A393177(2*n)` -/
def P17365119740029656838.Spec : Prop :=
  ∀ n, P17365119740029656838.a n = A378727 n

end A378727

/-!
# A378728: The total number of fires in a rooted undirected infinite 5-ary tree with a self-loop at the root, when the chip-firing process starts with (5^n-1)/4 chips at the root.

The programs for A378728, the canonical program `A378728.P5571620223108738075` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378728 has offset 1).

The definition of A378728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378728.P17894309034473457834

`ogf(x/(1-12x+46x^2-60x^3+25x^4))`
-/

namespace A378728.P17894309034473457834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -12, 46, -60, 25] n

end

end A378728.P17894309034473457834

namespace A378728

/-- `ogf(x/(1-12x+46x^2-60x^3+25x^4))` -/
def P17894309034473457834.Spec : Prop :=
  ∀ n, P17894309034473457834.a n = A378728 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17894309034473457834.correct : P17894309034473457834.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378728, Nat.add_sub_cancel, A378728.P17894309034473457834.a, A378728.P5571620223108738075.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378728

/-! ## A378728.P5571620223108738075

`12*a(n-1)-46*a(n-2)+60*a(n-3)-25*a(n-4)` with `a(0)=0, a(1)=1, a(2)=12, a(3)=98`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378728

/-- `12*a(n-1)-46*a(n-2)+60*a(n-3)-25*a(n-4)` -/
def P5571620223108738075.Spec : Prop :=
  ∀ n, P5571620223108738075.a n = A378728 (n + 1)

theorem P5571620223108738075.correct : P5571620223108738075.Spec := by
  intro n
  simp only [A378728, Nat.add_sub_cancel]

end A378728

/-! ## A378728.P9122057395399858263

`((2*(n+1)-3)*5^(n+1)+2*(n+1)+3)/32`
-/

namespace A378728.P9122057395399858263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * (n + 1) : ℤ) - 3) * (5 ^ (n + 1) : ℤ) + (2 * (n + 1) : ℤ) + 3 : ℚ) / 32

end

end A378728.P9122057395399858263

namespace A378728

/-- `((2*(n+1)-3)*5^(n+1)+2*(n+1)+3)/32` -/
def P9122057395399858263.Spec : Prop :=
  ∀ n, P9122057395399858263.a n = (A378728 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9122057395399858263.correct : P9122057395399858263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A378728, Nat.add_sub_cancel, A378728.P9122057395399858263.a, A378728.P5571620223108738075.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A378728, Nat.add_sub_cancel, A378728.P9122057395399858263.a, A378728.P5571620223108738075.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A378728

/-! ## A378728.P11286167521995677885

`10*a(n-1)-25*a(n-2)+n` with `a(0)=0, a(1)=1`
-/

namespace A378728.P11286167521995677885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  10 * a (n - 1) - 25 * a (n - 2) + (n : ℤ)

end

end A378728.P11286167521995677885

namespace A378728

/-- `10*a(n-1)-25*a(n-2)+n` -/
def P11286167521995677885.Spec : Prop :=
  ∀ n, P11286167521995677885.a n = A378728 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11286167521995677885.correct : P11286167521995677885.Spec := by
  sequence_tactic Tactics.keepers_merged [A378728] [A378728.P11286167521995677885.a, A378728.P5571620223108738075.a] []

end A378728

/-! ## A378728.P13872966526367031846

`∑[∑[A053464(n)]]`
-/

namespace A378728.P13872966526367031846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053464 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378728.P13872966526367031846

namespace A378728

/-- `∑[∑[A053464(n)]]` -/
def P13872966526367031846.Spec : Prop :=
  ∀ n, P13872966526367031846.a n = A378728 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13872966526367031846.correct : P13872966526367031846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378728] [A378728.P13872966526367031846.f2, A378728.P13872966526367031846.f1, A378728.P13872966526367031846.a, A378728.P5571620223108738075.a] [A053464, A053464.P2506679367513065598.a]

end A378728

/-! ## A378728.P14141726072351737230

`∑[A259669(∑[n])]`
-/

namespace A378728.P14141726072351737230
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259669 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378728.P14141726072351737230

namespace A378728

/-- `∑[A259669(∑[n])]` -/
def P14141726072351737230.Spec : Prop :=
  ∀ n, P14141726072351737230.a n = A378728 (n + 1)

end A378728

/-! ## A378728.P5855156267979260503

`∑[A014917(A028310(n))]-1`
-/

namespace A378728.P5855156267979260503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014917 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A378728.P5855156267979260503

namespace A378728

/-- `∑[A014917(A028310(n))]-1` -/
def P5855156267979260503.Spec : Prop :=
  ∀ n, P5855156267979260503.a n = A378728 (n + 1)

end A378728

/-! ## A378728.P849955669257754439

`∑{#}[n+1, A003463(#)*A003463(n-#+1)]`
-/

namespace A378728.P849955669257754439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A003463 k * A003463 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A378728.P849955669257754439

namespace A378728

/-- `∑{#}[n+1, A003463(#)*A003463(n-#+1)]` -/
def P849955669257754439.Spec : Prop :=
  ∀ n, P849955669257754439.a n = A378728 (n + 1)

end A378728

/-! ## A378728.P9579350494045171511

`∑[A014917(n+1)]-A014917(n+1)`
-/

namespace A378728.P9579350494045171511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014917 (n + 1)

end

end A378728.P9579350494045171511

namespace A378728

/-- `∑[A014917(n+1)]-A014917(n+1)` -/
def P9579350494045171511.Spec : Prop :=
  ∀ n, P9579350494045171511.a n = A378728 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9579350494045171511.correct : P9579350494045171511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378728] [A378728.P9579350494045171511.f1, A378728.P9579350494045171511.a, A378728.P5571620223108738075.a] [A014917, A014917.P14012178171995207792.a]

end A378728

/-!
# A378729: Characteristic function of the primitive practical numbers as a subsequence of the practical numbers.

The programs for A378729, there is no canonical definition to state claims against.
-/

/-! ## A378729.P389080078762643308

`A378454(A005153(1+n))`
-/

namespace A378729.P389080078762643308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378454 (A005153 (1 + n)).toNat

end

end A378729.P389080078762643308

/-! ## A378729.P17594975496180057518

`A063524(A377377(1+n))`
-/

namespace A378729.P17594975496180057518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A377377 (1 + n)).toNat

end

end A378729.P17594975496180057518

/-! ## A378729.P16461170776941135677

`A322860(or(1, A377377(n+1)))`
-/

namespace A378729.P16461170776941135677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322860 (Int.lor 1 (A377377 (n + 1))).toNat

end

end A378729.P16461170776941135677

/-! ## A378729.P5078400648262904419

`A010057(∏{p}[A377377(n+1), #])`
-/

namespace A378729.P5078400648262904419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377377 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A378729.P5078400648262904419

/-! ## A378729.P17921084538420167688

`A000007(A377377(n+1)-1)`
-/

namespace A378729.P17921084538420167688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A377377 (n + 1) - 1).toNat

end

end A378729.P17921084538420167688

/-! ## A378729.P3795667054068499193

`A161435(2*A377377(n+1)+4)`
-/

namespace A378729.P3795667054068499193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (2 * A377377 (n + 1) + 4).toNat

end

end A378729.P3795667054068499193

/-! ## A378729.P6046385696455036829

`char[fp[A378202(n+1)]]`
-/

namespace A378729.P6046385696455036829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378202 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378729.P6046385696455036829

/-! ## A378729.P15719885781420871507

`char[fp[A379325(n+1)]]`
-/

namespace A378729.P15719885781420871507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379325 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378729.P15719885781420871507

/-! ## A378729.P15076774532169037834

`A329678(3*A377377(n+1))`
-/

namespace A378729.P15076774532169037834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329678 (3 * A377377 (n + 1)).toNat

end

end A378729.P15076774532169037834

/-! ## A378729.P7612661243339624015

`A008683(A377377(n+1)²)`
-/

namespace A378729.P7612661243339624015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A377377 (n + 1) ^ 2).toNat

end

end A378729.P7612661243339624015

/-! ## A378729.P17502304325692432454

`A008966(A377377(n+1)²)`
-/

namespace A378729.P17502304325692432454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A377377 (n + 1) ^ 2).toNat

end

end A378729.P17502304325692432454

/-!
# A378730: G.f. A(x) satisfies A(x) = ( 1 + x / (1 - x*A(x)^(3/2)) )^2.

The programs for A378730, there is no canonical definition to state claims against.
-/

/-! ## A378730.P1154682016400666738

`∑{#}[A365119(n), #%2]`
-/

namespace A378730.P1154682016400666738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365119 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k % 2

end

end A378730.P1154682016400666738

/-! ## A378730.P7299391918522179396

`A048688(A150581(n))`
-/

namespace A378730.P7299391918522179396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048688 (A150581 n).toNat

end

end A378730.P7299391918522179396

/-!
# A378731: G.f. A(x) satisfies A(x) = ( 1 + x / (1 - x*A(x)^(4/3)) )^3.

The programs for A378731, there is no canonical definition to state claims against.
-/

/-! ## A378731.P16792055805198201148

`A274529(A084869(n))`
-/

namespace A378731.P16792055805198201148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274529 (A084869 n).toNat

end

end A378731.P16792055805198201148

/-! ## A378731.P18434658239801871414

`A228894(A380682(n))+A214075(A321698(n+2))`
-/

namespace A378731.P18434658239801871414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228894 (A380682 n).toNat + A214075 (A321698 (n + 2)).toNat

end

end A378731.P18434658239801871414

/-!
# A378732: G.f. A(x) satisfies A(x) = ( 1 + x / (1 - x*A(x)) )^4.

The programs for A378732, there is no canonical definition to state claims against.
-/

/-! ## A378732.P13118023028156031314

`∑{#}[n, A371612(#)*A371612(n-#)]`
-/

namespace A378732.P13118023028156031314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A371612 k * A371612 (n - k)

end

end A378732.P13118023028156031314

/-! ## A378732.P2255782478923852445

`A087866(A082761(n)+A001248(n+1))`
-/

namespace A378732.P2255782478923852445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087866 (A082761 n + A001248 (n + 1)).toNat

end

end A378732.P2255782478923852445

/-!
# A378733: G.f. A(x) satisfies A(x) = 1 + x / (1 - x*A(x)^2)^4.

The programs for A378733, there is no canonical definition to state claims against.
-/

/-! ## A378733.P14535477144475556321

`A062108(A001683(2*n+3)+1)`
-/

namespace A378733.P14535477144475556321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062108 (A001683 (2 * n + 3) + 1).toNat

end

end A378733.P14535477144475556321

/-! ## A378733.P9973191187958797835

`A025767(A349898(∑[2^∑{digits}[n, #]])-1)`
-/

namespace A378733.P9973191187958797835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025767 (A349898 (∑ j ∈ Finset.range (n + 1), f1 j) - 1).toNat

end

end A378733.P9973191187958797835

/-!
# A378734: Number of multisets E(n) generable by the following procedure: E(0) = { 0, 0, ... }; to get an E(n+1) from an E(n), first increment all elements then optionally choose an x and a y and replace them with 0 and x+y.

The programs for A378734, there is no canonical definition to state claims against.
-/

/-! ## A378734.P64214121975189431

`A115510(A137961(n))+A022290(n)`
-/

namespace A378734.P64214121975189431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (A137961 n).toNat + A022290 n

end

end A378734.P64214121975189431

/-! ## A378734.P6436471912382430957

`A137961(n)+A001221(A212071(n))`
-/

namespace A378734.P6436471912382430957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137961 n + A001221 (A212071 n).toNat

end

end A378734.P6436471912382430957

/-!
# A378735: Greatest non-abundant divisor of the n-th abundant number.

The programs for A378735, there is no canonical definition to state claims against.
-/

/-! ## A378735.P2535404610922746145

`A378665(A005101(n+1))`
-/

namespace A378735.P2535404610922746145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378665 (A005101 (n + 1)).toNat

end

end A378735.P2535404610922746145

/-! ## A378735.P11978042018411183704

`(eq[0, A294935(n+1)]+1)/A378660(A005101(n+1))`
-/

namespace A378735.P11978042018411183704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294935 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / (A378660 (A005101 (n + 1)).toNat : ℚ)

end

end A378735.P11978042018411183704

/-! ## A378735.P9346705575955275934

`(lt[A033879(n+1), 0]+1)/A378660(A005101(n+1))`
-/

namespace A378735.P9346705575955275934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℚ) / (A378660 (A005101 (n + 1)).toNat : ℚ)

end

end A378735.P9346705575955275934

/-! ## A378735.P746631205019296060

`A005101(n+1)/A378660(lt[2*n, A039653(n)])`
-/

namespace A378735.P746631205019296060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005101 (n + 1) : ℚ) / (A378660 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ)

end

end A378735.P746631205019296060

/-!
# A378736: Greatest divisor d of the n-th abundant number such that sigma(d) <= 2*d < A003961(d).

The programs for A378736, there is no canonical definition to state claims against.
-/

/-! ## A378736.P17903549368018871356

`A378664(A005101(n+1))`
-/

namespace A378736.P17903549368018871356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378664 (A005101 (n + 1)).toNat

end

end A378736.P17903549368018871356

/-!
# A378738: Primitively abundant numbers k for which A378665(k) > A378664(k).

The programs for A378738, there is no canonical definition to state claims against.
-/

/-! ## A378738.P14392286009913870344

`∩[A357696(n+1), A378737(n+1)]`
-/

namespace A378738.P14392286009913870344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378738.P14392286009913870344

/-! ## A378738.P5381243058762614493

`∩[A091191(n+1), A378737(n+1)]`
-/

namespace A378738.P5381243058762614493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378738.P5381243058762614493

/-! ## A378738.P4299086525728025782

`filter[A378737(n+1), A294930(#)]`
-/

namespace A378738.P4299086525728025782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A378738.P4299086525728025782

/-! ## A378738.P13335874416718411675

`∩[A107040(n+1), A378742(n+1)]`
-/

namespace A378738.P13335874416718411675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378738.P13335874416718411675

/-!
# A378739: A378664(k) computed for those primitively abundant numbers k for which A378664(k) is less than the largest proper divisor of k.

The programs for A378739, there is no canonical definition to state claims against.
-/

/-! ## A378739.P4021138003851429783

`A378664(A378738(n+1))`
-/

namespace A378739.P4021138003851429783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378664 (A378738 (n + 1)).toNat

end

end A378739.P4021138003851429783

/-! ## A378739.P5542734547775369005

`gcd(A206041(n+A269837(2+n)), A378738(n+1))`
-/

namespace A378739.P5542734547775369005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A206041 ((n : ℤ) + A269837 (2 + n)).toNat) (A378738 (n + 1))

end

end A378739.P5542734547775369005

/-! ## A378739.P3241774378626293082

`gcd(A206041(4*A135402(n+3)), A378738(n+1))`
-/

namespace A378739.P3241774378626293082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A206041 (4 * A135402 (n + 3)).toNat) (A378738 (n + 1))

end

end A378739.P3241774378626293082

/-! ## A378739.P3716794486176748139

`gcd(A206041(A262741(n+3)), A378738(n+1))`
-/

namespace A378739.P3716794486176748139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A206041 (A262741 (n + 3)).toNat) (A378738 (n + 1))

end

end A378739.P3716794486176748139

/-! ## A378739.P4109475368471137839

`gcd(A206041(A182307(n)+3), A378738(n+1))`
-/

namespace A378739.P4109475368471137839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A206041 (A182307 n + 3).toNat) (A378738 (n + 1))

end

end A378739.P4109475368471137839

/-!
# A378740: Distinct values of A378664(k) in the order of appearance, when k ranges over those primitively abundant numbers k for which A378664(k) is less than the largest proper divisor of k.

The programs for A378740, there is no canonical definition to state claims against.
-/

/-! ## A378740.P11158527149407816251

`A378664(A378741(n+1))`
-/

namespace A378740.P11158527149407816251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378664 (A378741 (n + 1)).toNat

end

end A378740.P11158527149407816251

/-! ## A378740.P3018653120865076095

`A378739(lt[A246282(n+1), A378739(n+1)]+1)`
-/

namespace A378740.P3018653120865076095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378739 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378739 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A378740.P3018653120865076095

/-! ## A378740.P17809509815582343663

`record[A378739(row(A396119(3*n+1))+2)]`
-/

namespace A378740.P17809509815582343663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378739 (SequenceMachineLib.triRow (A396119 (3 * n + 1)).toNat + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378740.P17809509815582343663

/-!
# A378744: The least k such that prime(1+n)^k > 2 * prime(n)^k.

The programs for A378744, the canonical program `A378744.P4748667220349122921` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378744 has offset 1).

The definition of A378744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378744.P4748667220349122921

`ceil(log(2)/log(A000040(n+2)/A000040(n+1)))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378744

/-- `ceil(log(2)/log(A000040(n+2)/A000040(n+1)))` -/
def P4748667220349122921.Spec : Prop :=
  ∀ n, P4748667220349122921.a n = A378744 (n + 1)

theorem P4748667220349122921.correct : P4748667220349122921.Spec := by
  intro n
  simp only [A378744, Nat.add_sub_cancel]

end A378744

/-! ## A378744.P3370226542170153587

`ceil(1/Δ[log2(A000040(1+n))])`
-/

namespace A378744.P3370226542170153587
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A000040 (1 + n) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / (f1 (n + 1) - f1 n)⌉

end

end A378744.P3370226542170153587

namespace A378744

/-- `ceil(1/Δ[log2(A000040(1+n))])` -/
def P3370226542170153587.Spec : Prop :=
  ∀ n, P3370226542170153587.a n = A378744 (n + 1)

end A378744

/-! ## A378744.P2224939966168161124

`1+A130742(n+1)`
-/

namespace A378744.P2224939966168161124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A130742 (n + 1)

end

end A378744.P2224939966168161124

namespace A378744

/-- `1+A130742(n+1)` -/
def P2224939966168161124.Spec : Prop :=
  ∀ n, P2224939966168161124.a n = A378744 (n + 1)

end A378744

/-! ## A378744.P11643973948410579374

`A020725(A130742(n+1))`
-/

namespace A378744.P11643973948410579374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A130742 (n + 1)).toNat

end

end A378744.P11643973948410579374

namespace A378744

/-- `A020725(A130742(n+1))` -/
def P11643973948410579374.Spec : Prop :=
  ∀ n, P11643973948410579374.a n = A378744 (n + 1)

end A378744

/-! ## A378744.P601167814643227500

`floor(A240114(n+1)/A001223(n+1))+1`
-/

namespace A378744.P601167814643227500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A240114 (n + 1) : ℚ) / (A001223 (n + 1) : ℚ)⌋ + 1

end

end A378744.P601167814643227500

namespace A378744

/-- `floor(A240114(n+1)/A001223(n+1))+1` -/
def P601167814643227500.Spec : Prop :=
  ∀ n, P601167814643227500.a n = A378744 (n + 1)

end A378744

/-!
# A378745: a(n) = prime(n)^A378744(n).

The programs for A378745, the canonical program `A378745.P4000645261650579531` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378745 has offset 1).

The definition of A378745 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378745.P4000645261650579531

`A000040(n+1)^A378744(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378745

/-- `A000040(n+1)^A378744(n+1)` -/
def P4000645261650579531.Spec : Prop :=
  ∀ n, P4000645261650579531.a n = (A378745 (n + 1) : ℚ)

end A378745

/-! ## A378745.P7423331880510648819

`Δ[A007504(n)]^A007978(A055067(n+1))`
-/

namespace A378745.P7423331880510648819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A007978 (A055067 (n + 1)).toNat : ℤ)

end

end A378745.P7423331880510648819

namespace A378745

/-- `Δ[A007504(n)]^A007978(A055067(n+1))` -/
def P7423331880510648819.Spec : Prop :=
  ∀ n, P7423331880510648819.a n = (A378745 (n + 1) : ℚ)

end A378745

/-! ## A378745.P9297190840451085120

`A000040(n+1)^A374155(A209622(n))`
-/

namespace A378745.P9297190840451085120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) ^ (A374155 (A209622 n).toNat : ℤ)

end

end A378745.P9297190840451085120

namespace A378745

/-- `A000040(n+1)^A374155(A209622(n))` -/
def P9297190840451085120.Spec : Prop :=
  ∀ n, P9297190840451085120.a n = (A378745 (n + 1) : ℚ)

end A378745

/-!
# A378746: a(n) = Product{i=n..primepi(2*prime(n))} prime(i).

The programs for A378746, there is no canonical definition to state claims against.
-/

/-! ## A378746.P9597807629501341631

`A073838(eq[1, ∑{e}[n, #]])`
-/

namespace A378746.P9597807629501341631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073838 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A378746.P9597807629501341631

/-! ## A378746.P3557578973170303595

`A002110(A020900(n+1))/A002110(n)`
-/

namespace A378746.P3557578973170303595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A020900 (n + 1)).toNat : ℚ) / (A002110 n : ℚ)

end

end A378746.P3557578973170303595

/-! ## A378746.P10361800185142673204

`A201146(A179262(n+1))`
-/

namespace A378746.P10361800185142673204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201146 (A179262 (n + 1)).toNat

end

end A378746.P10361800185142673204

/-!
# A378747: a(n) = A048673(n) - A001065(n).

The programs for A378747, the canonical program `A378747.P2612506612617413863` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378747 has offset 1).

The definition of A378747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378747.P2612506612617413863

`A048673(n+1)-A001065(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378747

/-- `A048673(n+1)-A001065(n+1)` -/
def P2612506612617413863.Spec : Prop :=
  ∀ n, P2612506612617413863.a n = A378747 (n + 1)

theorem P2612506612617413863.correct : P2612506612617413863.Spec := by
  intro n
  simp only [A378747, Nat.add_sub_cancel]

end A378747

/-! ## A378747.P9221439575559354270

`A048673(n+1)-(A000203(n+1)-(n+1))`
-/

namespace A378747.P9221439575559354270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048673 (n + 1) - (A000203 (n + 1) - (n + 1 : ℤ))

end

end A378747.P9221439575559354270

namespace A378747

/-- `A048673(n+1)-(A000203(n+1)-(n+1))` -/
def P9221439575559354270.Spec : Prop :=
  ∀ n, P9221439575559354270.a n = A378747 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9221439575559354270.correct : P9221439575559354270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378747] [A378747.P9221439575559354270.a, A378747.P2612506612617413863.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A048673, A048673.P12408119014961415605.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a]

end A378747

/-! ## A378747.P13869712740022224070

`n+1+(A003961(n+1)+1)/2-A000203(n+1)`
-/

namespace A378747.P13869712740022224070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) + (A003961 (n + 1) + 1 : ℚ) / 2 - (A000203 (n + 1) : ℚ)

end

end A378747.P13869712740022224070

namespace A378747

/-- `n+1+(A003961(n+1)+1)/2-A000203(n+1)` -/
def P13869712740022224070.Spec : Prop :=
  ∀ n, P13869712740022224070.a n = (A378747 (n + 1) : ℚ)

end A378747

/-! ## A378747.P8272901743965539350

`∑{d}[1+n, A378748(#)]`
-/

namespace A378747.P8272901743965539350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A378748 d

end

end A378747.P8272901743965539350

namespace A378747

/-- `∑{d}[1+n, A378748(#)]` -/
def P8272901743965539350.Spec : Prop :=
  ∀ n, P8272901743965539350.a n = A378747 (n + 1)

end A378747

/-! ## A378747.P13218561683164721539

`1-A378751(n+1)+n`
-/

namespace A378747.P13218561683164721539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A378751 (n + 1) + (n : ℤ)

end

end A378747.P13218561683164721539

namespace A378747

/-- `1-A378751(n+1)+n` -/
def P13218561683164721539.Spec : Prop :=
  ∀ n, P13218561683164721539.a n = A378747 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13218561683164721539.correct : P13218561683164721539.Spec := by
  intro n
  simp only [A378747, Nat.add_sub_cancel, A378747.P13218561683164721539.a, A378747.P2612506612617413863.a, A001065, A001065.P4097147489331274860.a, A048673, A048673.P12408119014961415605.a, A378751, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378747

/-! ## A378747.P14135253158168775488

`A349573(n+1)+A033879(n+1)`
-/

namespace A378747.P14135253158168775488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349573 (n + 1) + A033879 (n + 1)

end

end A378747.P14135253158168775488

namespace A378747

/-- `A349573(n+1)+A033879(n+1)` -/
def P14135253158168775488.Spec : Prop :=
  ∀ n, P14135253158168775488.a n = A378747 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14135253158168775488.correct : P14135253158168775488.Spec := by
  intro n
  simp only [A378747, Nat.add_sub_cancel, A378747.P14135253158168775488.a, A378747.P2612506612617413863.a, A001065, A001065.P4097147489331274860.a, A033879, A033879.P5965131822542929609.a, A048673, A048673.P12408119014961415605.a, A349573, A349573.P7179832196050588632.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378747

/-! ## A378747.P10176672740478502327

`A349573(n+1)-A033880(n+1)`
-/

namespace A378747.P10176672740478502327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349573 (n + 1) - A033880 (n + 1)

end

end A378747.P10176672740478502327

namespace A378747

/-- `A349573(n+1)-A033880(n+1)` -/
def P10176672740478502327.Spec : Prop :=
  ∀ n, P10176672740478502327.a n = A378747 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10176672740478502327.correct : P10176672740478502327.Spec := by
  intro n
  simp only [A378747, Nat.add_sub_cancel, A378747.P10176672740478502327.a, A378747.P2612506612617413863.a, A001065, A001065.P4097147489331274860.a, A033880, A033880.P6005875780263802708.a, A048673, A048673.P12408119014961415605.a, A349573, A349573.P7179832196050588632.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378747

/-!
# A378748: Möbius transform of A378747.

The programs for A378748, the canonical program `A378748.P8742583333347776614` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378748 has offset 1).

The definition of A378748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378748.P8742583333347776614

`A378521(n+1)-A051953(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A378748

/-- `A378521(n+1)-A051953(n+1)` -/
def P8742583333347776614.Spec : Prop :=
  ∀ n, P8742583333347776614.a n = A378748 (n + 1)

theorem P8742583333347776614.correct : P8742583333347776614.Spec := by
  intro n
  simp only [A378748, Nat.add_sub_cancel]

end A378748

/-! ## A378748.P296368044998679708

`∑{d}[n+1, A008683(#)*A378747((n+1)/#)]`
-/

namespace A378748.P296368044998679708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A378747 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378748.P296368044998679708

namespace A378748

/-- `∑{d}[n+1, A008683(#)*A378747((n+1)/#)]` -/
def P296368044998679708.Spec : Prop :=
  ∀ n, P296368044998679708.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P13656755985925988749

`A349136(A003961(n+1))-A051953(n+1)`
-/

namespace A378748.P13656755985925988749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349136 (A003961 (n + 1)).toNat - A051953 (n + 1)

end

end A378748.P13656755985925988749

namespace A378748

/-- `A349136(A003961(n+1))-A051953(n+1)` -/
def P13656755985925988749.Spec : Prop :=
  ∀ n, P13656755985925988749.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P7576305664846820605

`A026741(A003972(n+1))-A051953(n+1)`
-/

namespace A378748.P7576305664846820605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - A051953 (n + 1)

end

end A378748.P7576305664846820605

namespace A378748

/-- `A026741(A003972(n+1))-A051953(n+1)` -/
def P7576305664846820605.Spec : Prop :=
  ∀ n, P7576305664846820605.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P7057111148429141650

`A026741(A003972(n+1))-(1-Δ[A002088(n)]+n)`
-/

namespace A378748.P7057111148429141650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - (1 - (f1 (n + 1) - f1 n) + (n : ℤ))

end

end A378748.P7057111148429141650

namespace A378748

/-- `A026741(A003972(n+1))-(1-Δ[A002088(n)]+n)` -/
def P7057111148429141650.Spec : Prop :=
  ∀ n, P7057111148429141650.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P13539999733190875337

`A026741(A003972(n+1))-(1-A000010(n+1)+n)`
-/

namespace A378748.P13539999733190875337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - (1 - A000010 (n + 1) + (n : ℤ))

end

end A378748.P13539999733190875337

namespace A378748

/-- `A026741(A003972(n+1))-(1-A000010(n+1)+n)` -/
def P13539999733190875337.Spec : Prop :=
  ∀ n, P13539999733190875337.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P6404789935387176928

`A026741(A003972(n+1))-(2-A039649(n+1)+n)`
-/

namespace A378748.P6404789935387176928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - (2 - A039649 (n + 1) + (n : ℤ))

end

end A378748.P6404789935387176928

namespace A378748

/-- `A026741(A003972(n+1))-(2-A039649(n+1)+n)` -/
def P6404789935387176928.Spec : Prop :=
  ∀ n, P6404789935387176928.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P14436801648700794296

`A026741(A003972(n+1))-A345891(n+1)%(n+1)`
-/

namespace A378748.P14436801648700794296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - Int.tmod (A345891 (n + 1)) (n + 1 : ℤ)

end

end A378748.P14436801648700794296

namespace A378748

/-- `A026741(A003972(n+1))-A345891(n+1)%(n+1)` -/
def P14436801648700794296.Spec : Prop :=
  ∀ n, P14436801648700794296.a n = A378748 (n + 1)

end A378748

/-! ## A378748.P16389428972532276793

`A026741(A003972(n+1))-A046151(n+1)%(n+2)`
-/

namespace A378748.P16389428972532276793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A003972 (n + 1)).toNat - Int.tmod (A046151 (n + 1)) (n + 2 : ℤ)

end

end A378748.P16389428972532276793

namespace A378748

/-- `A026741(A003972(n+1))-A046151(n+1)%(n+2)` -/
def P16389428972532276793.Spec : Prop :=
  ∀ n, P16389428972532276793.a n = A378748 (n + 1)

end A378748

/-!
# A378751: a(n) = A000203(n) - A048673(n).

The programs for A378751, the canonical program `A378751.P13164053895739909960` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378751 has offset 1).

The definition of A378751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378751.P4679596686583500890

`n+1-A378747(n+1)`
-/

namespace A378751.P4679596686583500890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A378747 (n + 1)

end

end A378751.P4679596686583500890

namespace A378751

/-- `n+1-A378747(n+1)` -/
def P4679596686583500890.Spec : Prop :=
  ∀ n, P4679596686583500890.a n = A378751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4679596686583500890.correct : P4679596686583500890.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P4679596686583500890.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A048673, A048673.P12408119014961415605.a, A378747, A378747.P2612506612617413863.a, A001065, A001065.P4097147489331274860.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P6208926306177590996

`1/2*(A377984(n+1)-1)`
-/

namespace A378751.P6208926306177590996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A377984 (n + 1) - 1 : ℚ)

end

end A378751.P6208926306177590996

namespace A378751

/-- `1/2*(A377984(n+1)-1)` -/
def P6208926306177590996.Spec : Prop :=
  ∀ n, P6208926306177590996.a n = (A378751 (n + 1) : ℚ)

end A378751

/-! ## A378751.P13164053895739909960

`A000203(n+1)-A048673(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378751

/-- `A000203(n+1)-A048673(n+1)` -/
def P13164053895739909960.Spec : Prop :=
  ∀ n, P13164053895739909960.a n = A378751 (n + 1)

theorem P13164053895739909960.correct : P13164053895739909960.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel]

end A378751

/-! ## A378751.P13422508930380500583

`floor(A377984(n+1)/2)`
-/

namespace A378751.P13422508930380500583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A377984 (n + 1) : ℚ) / 2⌋

end

end A378751.P13422508930380500583

namespace A378751

/-- `floor(A377984(n+1)/2)` -/
def P13422508930380500583.Spec : Prop :=
  ∀ n, P13422508930380500583.a n = A378751 (n + 1)

end A378751

/-! ## A378751.P33778923506830807

`(A377984(1+n)-1)/2`
-/

namespace A378751.P33778923506830807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A377984 (1 + n) - 1 : ℚ) / 2

end

end A378751.P33778923506830807

namespace A378751

/-- `(A377984(1+n)-1)/2` -/
def P33778923506830807.Spec : Prop :=
  ∀ n, P33778923506830807.a n = (A378751 (n + 1) : ℚ)

end A378751

/-! ## A378751.P12739400729335368234

`1-A378747(n+1)+n`
-/

namespace A378751.P12739400729335368234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A378747 (n + 1) + (n : ℤ)

end

end A378751.P12739400729335368234

namespace A378751

/-- `1-A378747(n+1)+n` -/
def P12739400729335368234.Spec : Prop :=
  ∀ n, P12739400729335368234.a n = A378751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12739400729335368234.correct : P12739400729335368234.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P12739400729335368234.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A048673, A048673.P12408119014961415605.a, A378747, A378747.P2612506612617413863.a, A001065, A001065.P4097147489331274860.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P15582035564926187614

`∑{d}[1+n, #]-A048673(n+1)`
-/

namespace A378751.P15582035564926187614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A048673 (n + 1)

end

end A378751.P15582035564926187614

namespace A378751

/-- `∑{d}[1+n, #]-A048673(n+1)` -/
def P15582035564926187614.Spec : Prop :=
  ∀ n, P15582035564926187614.a n = A378751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15582035564926187614.correct : P15582035564926187614.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P15582035564926187614.f1, A378751.P15582035564926187614.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A048673, A048673.P12408119014961415605.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P14610006875450247003

`A001065(n+1)-A349573(n+1)`
-/

namespace A378751.P14610006875450247003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) - A349573 (n + 1)

end

end A378751.P14610006875450247003

namespace A378751

/-- `A001065(n+1)-A349573(n+1)` -/
def P14610006875450247003.Spec : Prop :=
  ∀ n, P14610006875450247003.a n = A378751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14610006875450247003.correct : P14610006875450247003.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P14610006875450247003.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A048673, A048673.P12408119014961415605.a, A349573, A349573.P7179832196050588632.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P1859382026098744641

`A108228(n+1)-A286385(n+1)`
-/

namespace A378751.P1859382026098744641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108228 (n + 1) - A286385 (n + 1)

end

end A378751.P1859382026098744641

namespace A378751

/-- `A108228(n+1)-A286385(n+1)` -/
def P1859382026098744641.Spec : Prop :=
  ∀ n, P1859382026098744641.a n = A378751 (n + 1)

end A378751

/-! ## A378751.P9316428824932391214

`A088580(n+1)-(A048673(n+1)+1)`
-/

namespace A378751.P9316428824932391214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A048673 (n + 1) + 1)

end

end A378751.P9316428824932391214

namespace A378751

/-- `A088580(n+1)-(A048673(n+1)+1)` -/
def P9316428824932391214.Spec : Prop :=
  ∀ n, P9316428824932391214.a n = A378751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9316428824932391214.correct : P9316428824932391214.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P9316428824932391214.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A048673, A048673.P12408119014961415605.a, A088580, A088580.P3089093194242277422.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P2214817525733307238

`A048673(n+1)-(A286385(n+1)+1)`
-/

namespace A378751.P2214817525733307238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048673 (n + 1) - (A286385 (n + 1) + 1)

end

end A378751.P2214817525733307238

namespace A378751

/-- `A048673(n+1)-(A286385(n+1)+1)` -/
def P2214817525733307238.Spec : Prop :=
  ∀ n, P2214817525733307238.a n = A378751 (n + 1)

end A378751

/-! ## A378751.P17669898555055766771

`(A002659(n+1)-A003961(n+1))/2`
-/

namespace A378751.P17669898555055766771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002659 (n + 1) - A003961 (n + 1) : ℚ) / 2

end

end A378751.P17669898555055766771

namespace A378751

/-- `(A002659(n+1)-A003961(n+1))/2` -/
def P17669898555055766771.Spec : Prop :=
  ∀ n, P17669898555055766771.a n = (A378751 (n + 1) : ℚ)

end A378751

/-! ## A378751.P404651847934527649

`A000203(n+1)-A243501(n+1)/2`
-/

namespace A378751.P404651847934527649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) - (A243501 (n + 1) : ℚ) / 2

end

end A378751.P404651847934527649

namespace A378751

/-- `A000203(n+1)-A243501(n+1)/2` -/
def P404651847934527649.Spec : Prop :=
  ∀ n, P404651847934527649.a n = (A378751 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P404651847934527649.correct : P404651847934527649.Spec := by
  intro n
  simp only [A378751, Nat.add_sub_cancel, A378751.P404651847934527649.a, A378751.P13164053895739909960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A048673, A048673.P12408119014961415605.a, A243501, A243501.P10707292738867961998.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378751

/-! ## A378751.P1741962440488905967

`A285704(A048673(n+1))`
-/

namespace A378751.P1741962440488905967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285704 (A048673 (n + 1)).toNat

end

end A378751.P1741962440488905967

namespace A378751

/-- `A285704(A048673(n+1))` -/
def P1741962440488905967.Spec : Prop :=
  ∀ n, P1741962440488905967.a n = A378751 (n + 1)

end A378751

/-!
# A378752: a(n) = 2*sigma(n) - sigma(A003961(n)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1).

The programs for A378752, the canonical program `A378752.P11355063342536478967` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378752 has offset 1).

The definition of A378752 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000203(n+1)-A000203(A003961(n+1))` (program `A378752.P11355063342536478967`, by `A378752.P11355063342536478967.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378752.P11019158071708526030

`2*A000203(n+1)-A003973(n+1)`
-/

namespace A378752.P11019158071708526030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000203 (n + 1) - A003973 (n + 1)

end

end A378752.P11019158071708526030

namespace A378752

/-- `2*A000203(n+1)-A003973(n+1)` -/
def P11019158071708526030.Spec : Prop :=
  ∀ n, P11019158071708526030.a n = A378752 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11019158071708526030.correct : P11019158071708526030.Spec := by
  sequence_tactic Tactics.offset_window_closers [A378752] [A378752.P11019158071708526030.a, A378752.P11355063342536478967.a] []

end A378752

/-! ## A378752.P11355063342536478967

`2*A000203(n+1)-A000203(A003961(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378752

/-- `2*A000203(n+1)-A000203(A003961(n+1))` -/
def P11355063342536478967.Spec : Prop :=
  ∀ n, P11355063342536478967.a n = A378752 (n + 1)

theorem P11355063342536478967.correct : P11355063342536478967.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel]

end A378752

/-! ## A378752.P2772257264892075041

`∑{d}[1+n, -A252748(#)]`
-/

namespace A378752.P2772257264892075041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-A252748 d)

end

end A378752.P2772257264892075041

namespace A378752

/-- `∑{d}[1+n, -A252748(#)]` -/
def P2772257264892075041.Spec : Prop :=
  ∀ n, P2772257264892075041.a n = A378752 (n + 1)

end A378752

/-! ## A378752.P6968934934364499706

`∑{d}[n+1, #]-A336852(n+1)`
-/

namespace A378752.P6968934934364499706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A336852 (n + 1)

end

end A378752.P6968934934364499706

namespace A378752

/-- `∑{d}[n+1, #]-A336852(n+1)` -/
def P6968934934364499706.Spec : Prop :=
  ∀ n, P6968934934364499706.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6968934934364499706.correct : P6968934934364499706.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P6968934934364499706.f1, A378752.P6968934934364499706.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P13964439449511099055

`2*∑{d}[1+n, #]-A003973(n+1)`
-/

namespace A378752.P13964439449511099055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ d ∈ Nat.divisors (f1 n), d) : ℕ) : ℤ) - A003973 (n + 1)

end

end A378752.P13964439449511099055

namespace A378752

/-- `2*∑{d}[1+n, #]-A003973(n+1)` -/
def P13964439449511099055.Spec : Prop :=
  ∀ n, P13964439449511099055.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13964439449511099055.correct : P13964439449511099055.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P13964439449511099055.f1, A378752.P13964439449511099055.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003973, A003973.P4846480468008244812.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P4434281920757569719

`Δ[A160664(n)]-A336852(n+1)`
-/

namespace A378752.P4434281920757569719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A336852 (n + 1)

end

end A378752.P4434281920757569719

namespace A378752

/-- `Δ[A160664(n)]-A336852(n+1)` -/
def P4434281920757569719.Spec : Prop :=
  ∀ n, P4434281920757569719.a n = A378752 (n + 1)

end A378752

/-! ## A378752.P2757579598919376491

`A074400(n+1)-A003973(n+1)`
-/

namespace A378752.P2757579598919376491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1) - A003973 (n + 1)

end

end A378752.P2757579598919376491

namespace A378752

/-- `A074400(n+1)-A003973(n+1)` -/
def P2757579598919376491.Spec : Prop :=
  ∀ n, P2757579598919376491.a n = A378752 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2757579598919376491.correct : P2757579598919376491.Spec := by
  sequence_tactic Tactics.offset_window_closers [A378752] [A378752.P2757579598919376491.a, A378752.P11355063342536478967.a] []

end A378752

/-! ## A378752.P10156808091513781454

`A000203(n+1)-A336852(n+1)`
-/

namespace A378752.P10156808091513781454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A336852 (n + 1)

end

end A378752.P10156808091513781454

namespace A378752

/-- `A000203(n+1)-A336852(n+1)` -/
def P10156808091513781454.Spec : Prop :=
  ∀ n, P10156808091513781454.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10156808091513781454.correct : P10156808091513781454.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P10156808091513781454.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P10932342887942364902

`A377984(n+1)-A336851(n+1)`
-/

namespace A378752.P10932342887942364902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377984 (n + 1) - A336851 (n + 1)

end

end A378752.P10932342887942364902

namespace A378752

/-- `A377984(n+1)-A336851(n+1)` -/
def P10932342887942364902.Spec : Prop :=
  ∀ n, P10932342887942364902.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10932342887942364902.correct : P10932342887942364902.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P10932342887942364902.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A336851, A336851.P12982912948484651023.a, A377984, A377984.P6847932780309628605.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P16833739877917513550

`A003973(n+1)-2*A336852(n+1)`
-/

namespace A378752.P16833739877917513550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003973 (n + 1) - 2 * A336852 (n + 1)

end

end A378752.P16833739877917513550

namespace A378752

/-- `A003973(n+1)-2*A336852(n+1)` -/
def P16833739877917513550.Spec : Prop :=
  ∀ n, P16833739877917513550.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16833739877917513550.correct : P16833739877917513550.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P16833739877917513550.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003973, A003973.P4846480468008244812.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P4996577704108499881

`A239050(n+1)/2-A003973(n+1)`
-/

namespace A378752.P4996577704108499881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239050 (n + 1) : ℚ) / 2 - (A003973 (n + 1) : ℚ)

end

end A378752.P4996577704108499881

namespace A378752

/-- `A239050(n+1)/2-A003973(n+1)` -/
def P4996577704108499881.Spec : Prop :=
  ∀ n, P4996577704108499881.a n = (A378752 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4996577704108499881.correct : P4996577704108499881.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P4996577704108499881.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003973, A003973.P4846480468008244812.a, A239050, A239050.P11778751463060976919.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P18287951277411880501

`A074400(n+1)/2-A336852(n+1)`
-/

namespace A378752.P18287951277411880501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / 2 - (A336852 (n + 1) : ℚ)

end

end A378752.P18287951277411880501

namespace A378752

/-- `A074400(n+1)/2-A336852(n+1)` -/
def P18287951277411880501.Spec : Prop :=
  ∀ n, P18287951277411880501.a n = (A378752 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18287951277411880501.correct : P18287951277411880501.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P18287951277411880501.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A074400, A074400.P16312391460013478761.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P15965611775321197590

`∑{d}[n+1, A296075(#)*A378754((n+1)/#)]`
-/

namespace A378752.P15965611775321197590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A296075 d * A378754 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378752.P15965611775321197590

namespace A378752

/-- `∑{d}[n+1, A296075(#)*A378754((n+1)/#)]` -/
def P15965611775321197590.Spec : Prop :=
  ∀ n, P15965611775321197590.a n = A378752 (n + 1)

end A378752

/-! ## A378752.P1023186306230042301

`A000203(n+1)-(A336851(n+1)+A286385(n+1))`
-/

namespace A378752.P1023186306230042301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A336851 (n + 1) + A286385 (n + 1))

end

end A378752.P1023186306230042301

namespace A378752

/-- `A000203(n+1)-(A336851(n+1)+A286385(n+1))` -/
def P1023186306230042301.Spec : Prop :=
  ∀ n, P1023186306230042301.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1023186306230042301.correct : P1023186306230042301.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P1023186306230042301.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A336851, A336851.P12982912948484651023.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-! ## A378752.P17644168953536402492

`A003961(n+1)-(A336852(n+1)+A286385(n+1))`
-/

namespace A378752.P17644168953536402492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1) - (A336852 (n + 1) + A286385 (n + 1))

end

end A378752.P17644168953536402492

namespace A378752

/-- `A003961(n+1)-(A336852(n+1)+A286385(n+1))` -/
def P17644168953536402492.Spec : Prop :=
  ∀ n, P17644168953536402492.a n = A378752 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17644168953536402492.correct : P17644168953536402492.Spec := by
  intro n
  simp only [A378752, Nat.add_sub_cancel, A378752.P17644168953536402492.a, A378752.P11355063342536478967.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A286385, A286385.P7583078268767377745.a, A336852, A336852.P16576241349635200560.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378752

/-!
# A378753: Dirichlet inverse of A378752, where A378752(n) = 2*sigma(n) - sigma(A003961(n)), and A003961 is fully multiplicative with a(prime(i)) = prime(i+1).

The programs for A378753, there is no canonical definition to state claims against.
-/

/-! ## A378753.P17597196116275762094

`∑{d}[n+1, A008683(#)*A346248((n+1)/#)]`
-/

namespace A378753.P17597196116275762094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A346248 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378753.P17597196116275762094

/-! ## A378753.P8476824802728993814

`∑{d}[n+1, A007427(#)*A376404((n+1)/#)]`
-/

namespace A378753.P8476824802728993814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A376404 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378753.P8476824802728993814

/-! ## A378753.P16137440785482704125

`∑{d}[n+1, A378432(#)*A378755((n+1)/#)]`
-/

namespace A378753.P16137440785482704125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A378432 d * A378755 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378753.P16137440785482704125

/-!
# A378754: Dirichlet convolution of -A252748 and A323910.

The programs for A378754, there is no canonical definition to state claims against.
-/

/-! ## A378754.P1153505228919576862

`∑{d}[n+1, A378432(#)*A378752((n+1)/#)]`
-/

namespace A378754.P1153505228919576862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A378432 d * A378752 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378754.P1153505228919576862

/-!
# A378755: Dirichlet convolution of A033879 and A346248.

The programs for A378755, there is no canonical definition to state claims against.
-/

/-! ## A378755.P10400314296526098125

`∑{d}[n+1, A033879(#)*A346248((n+1)/#)]`
-/

namespace A378755.P10400314296526098125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A033879 d * A346248 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378755.P10400314296526098125

/-! ## A378755.P8506631910018309966

`∑{d}[n+1, A083254(#)*A376404((n+1)/#)]`
-/

namespace A378755.P8506631910018309966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A083254 d * A376404 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378755.P8506631910018309966

/-! ## A378755.P4242245993084478379

`∑{d}[n+1, A296075(#)*A378753((n+1)/#)]`
-/

namespace A378755.P4242245993084478379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A296075 d * A378753 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378755.P4242245993084478379

/-! ## A378755.P5395966580731597603

`A337549(n+1)+A035211(A105725(n+1))`
-/

namespace A378755.P5395966580731597603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337549 (n + 1) + A035211 (A105725 (n + 1)).toNat

end

end A378755.P5395966580731597603

/-!
# A378756: Dirichlet convolution of A046692 and A005187, where A046692 is the Dirichlet inverse of sigma.

The programs for A378756, the canonical program `A378756.P12684276613703756942` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378756 has offset 1).

The definition of A378756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378756.P12684276613703756942

`∑{d}[n+1, A046692(#)*A005187((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378756

/-- `∑{d}[n+1, A046692(#)*A005187((n+1)/#)]` -/
def P12684276613703756942.Spec : Prop :=
  ∀ n, P12684276613703756942.a n = A378756 (n + 1)

theorem P12684276613703756942.correct : P12684276613703756942.Spec := by
  intro n
  simp only [A378756, Nat.add_sub_cancel]

end A378756

/-! ## A378756.P8685349970917417550

`∑{d}[n+1, A055615(#)*A297111((n+1)/#)]`
-/

namespace A378756.P8685349970917417550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A297111 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378756.P8685349970917417550

namespace A378756

/-- `∑{d}[n+1, A055615(#)*A297111((n+1)/#)]` -/
def P8685349970917417550.Spec : Prop :=
  ∀ n, P8685349970917417550.a n = A378756 (n + 1)

end A378756

/-! ## A378756.P3782125795504775945

`A168532(A056220(3*(n+1)))-A378757(n+1)`
-/

namespace A378756.P3782125795504775945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168532 (A056220 (3 * (n + 1))).toNat - A378757 (n + 1)

end

end A378756.P3782125795504775945

namespace A378756

/-- `A168532(A056220(3*(n+1)))-A378757(n+1)` -/
def P3782125795504775945.Spec : Prop :=
  ∀ n, P3782125795504775945.a n = A378756 (n + 1)

end A378756

/-! ## A378756.P10787843473269043383

`A130706(A011971(2*n+1))-A378757(n+1)`
-/

namespace A378756.P10787843473269043383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (A011971 (2 * n + 1)).toNat - A378757 (n + 1)

end

end A378756.P10787843473269043383

namespace A378756

/-- `A130706(A011971(2*n+1))-A378757(n+1)` -/
def P10787843473269043383.Spec : Prop :=
  ∀ n, P10787843473269043383.a n = A378756 (n + 1)

end A378756

/-! ## A378756.P4124518629316891979

`A151670(A050509(n))-A378757(n+1)`
-/

namespace A378756.P4124518629316891979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151670 (A050509 n).toNat - A378757 (n + 1)

end

end A378756.P4124518629316891979

namespace A378756

/-- `A151670(A050509(n))-A378757(n+1)` -/
def P4124518629316891979.Spec : Prop :=
  ∀ n, P4124518629316891979.a n = A378756 (n + 1)

end A378756

/-!
# A378757: Dirichlet convolution of sigma and the Dirichlet inverse of A005187 (A346237).

The programs for A378757, there is no canonical definition to state claims against.
-/

/-! ## A378757.P7452993987787410036

`∑{d}[n+1, A000203(#)*A346237((n+1)/#)]`
-/

namespace A378757.P7452993987787410036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A346237 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378757.P7452993987787410036

/-! ## A378757.P5169996728499106308

`∑{d}[n+1, #*A378991((n+1)/#)]`
-/

namespace A378757.P5169996728499106308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A378991 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378757.P5169996728499106308

/-! ## A378757.P589768238622698640

`A168532(A056220(3*(n+1)))-A378756(n+1)`
-/

namespace A378757.P589768238622698640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168532 (A056220 (3 * (n + 1))).toNat - A378756 (n + 1)

end

end A378757.P589768238622698640

/-! ## A378757.P12549016968014921730

`A000122(A274110(n+1))-A378756(n+1)`
-/

namespace A378757.P12549016968014921730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A274110 (n + 1)).toNat - A378756 (n + 1)

end

end A378757.P12549016968014921730

/-! ## A378757.P17703086822967950523

`A132747(A378775(n+1))-A378756(n+1)`
-/

namespace A378757.P17703086822967950523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (A378775 (n + 1)).toNat - A378756 (n + 1)

end

end A378757.P17703086822967950523

/-!
# A378760: Smallest sum b_1 + .. + b_k among the sequences of positive integers b_1, b_2, ..., b_k such that 1 + b_1*(1 + b_2*(...(1 + b_k) ... )) = n.

The programs for A378760, there is no canonical definition to state claims against.
-/

/-! ## A378760.P554332190105680234

`A083896(n+1)+A075167(A328964(n))`
-/

namespace A378760.P554332190105680234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (n + 1) + A075167 (A328964 n).toNat

end

end A378760.P554332190105680234

/-! ## A378760.P8057273384778342272

`A084558(A006995(n+1)*A237125(n))`
-/

namespace A378760.P8057273384778342272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084558 (A006995 (n + 1) * A237125 n).toNat

end

end A378760.P8057273384778342272

/-! ## A378760.P866141225542973940

`A131234(n+1)-A003849(A304321(n+1))`
-/

namespace A378760.P866141225542973940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131234 (n + 1) - A003849 (A304321 (n + 1)).toNat

end

end A378760.P866141225542973940

/-!
# A378762: a(n) = A378200(A378200(A378200(n))).

The programs for A378762, the canonical program `A378762.P3404448250858099609` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378762 has offset 1).

The definition of A378762 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A378200, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378762.P3404448250858099609

`A378200(A378200(A378200(n+1)))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A378762

/-- `A378200(A378200(A378200(n+1)))` -/
def P3404448250858099609.Spec : Prop :=
  ∀ n, P3404448250858099609.a n = A378762 (n + 1)

theorem P3404448250858099609.correct : P3404448250858099609.Spec := by
  intro n
  simp only [A378762, Nat.add_sub_cancel]

end A378762

/-! ## A378762.P8217167705620940780

`A380817(A056023(n+1))`
-/

namespace A378762.P8217167705620940780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A056023 (n + 1)).toNat

end

end A378762.P8217167705620940780

namespace A378762

/-- `A380817(A056023(n+1))` -/
def P8217167705620940780.Spec : Prop :=
  ∀ n, P8217167705620940780.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P843013821764142306

`A378684(A378200(1+n))`
-/

namespace A378762.P843013821764142306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A378200 (1 + n)).toNat

end

end A378762.P843013821764142306

namespace A378762

/-- `A378684(A378200(1+n))` -/
def P843013821764142306.Spec : Prop :=
  ∀ n, P843013821764142306.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P1389004713214221889

`A379342(A378705(n+1))`
-/

namespace A378762.P1389004713214221889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A378705 (n + 1)).toNat

end

end A378762.P1389004713214221889

namespace A378762

/-- `A379342(A378705(n+1))` -/
def P1389004713214221889.Spec : Prop :=
  ∀ n, P1389004713214221889.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P10239394817076470723

`A383723(A376214(n+1))`
-/

namespace A378762.P10239394817076470723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A376214 (n + 1)).toNat

end

end A378762.P10239394817076470723

namespace A378762

/-- `A383723(A376214(n+1))` -/
def P10239394817076470723.Spec : Prop :=
  ∀ n, P10239394817076470723.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P7287731751343069817

`A383589(A381662(n+1))`
-/

namespace A378762.P7287731751343069817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A381662 (n + 1)).toNat

end

end A378762.P7287731751343069817

namespace A378762

/-- `A383589(A381662(n+1))` -/
def P7287731751343069817.Spec : Prop :=
  ∀ n, P7287731751343069817.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P5630642380491180106

`A383590(A381968(n+1))`
-/

namespace A378762.P5630642380491180106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A381968 (n + 1)).toNat

end

end A378762.P5630642380491180106

namespace A378762

/-- `A383590(A381968(n+1))` -/
def P5630642380491180106.Spec : Prop :=
  ∀ n, P5630642380491180106.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P3752271889551885714

`A383419(A382499(n+1))`
-/

namespace A378762.P3752271889551885714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A382499 (n + 1)).toNat

end

end A378762.P3752271889551885714

namespace A378762

/-- `A383419(A382499(n+1))` -/
def P3752271889551885714.Spec : Prop :=
  ∀ n, P3752271889551885714.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P6093237580173252501

`A383722(A382680(n+1))`
-/

namespace A378762.P6093237580173252501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A382680 (n + 1)).toNat

end

end A378762.P6093237580173252501

namespace A378762

/-- `A383722(A382680(n+1))` -/
def P6093237580173252501.Spec : Prop :=
  ∀ n, P6093237580173252501.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P6744697497165034337

`A383724(A382679(n+1))`
-/

namespace A378762.P6744697497165034337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (A382679 (n + 1)).toNat

end

end A378762.P6744697497165034337

namespace A378762

/-- `A383724(A382679(n+1))` -/
def P6744697497165034337.Spec : Prop :=
  ∀ n, P6744697497165034337.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P12851089371853878226

`A064789(A056011(A057027(n+1)))`
-/

namespace A378762.P12851089371853878226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064789 (A056011 (A057027 (n + 1)).toNat).toNat

end

end A378762.P12851089371853878226

namespace A378762

/-- `A064789(A056011(A057027(n+1)))` -/
def P12851089371853878226.Spec : Prop :=
  ∀ n, P12851089371853878226.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P16357318451730848874

`A056023(A380245(A378684(n+1)))`
-/

namespace A378762.P16357318451730848874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A380245 (A378684 (n + 1)).toNat).toNat

end

end A378762.P16357318451730848874

namespace A378762

/-- `A056023(A380245(A378684(n+1)))` -/
def P16357318451730848874.Spec : Prop :=
  ∀ n, P16357318451730848874.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P7559317605621515985

`A376214(A378200(A379343(n+1)))`
-/

namespace A378762.P7559317605621515985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A378200 (A379343 (n + 1)).toNat).toNat

end

end A378762.P7559317605621515985

namespace A378762

/-- `A376214(A378200(A379343(n+1)))` -/
def P7559317605621515985.Spec : Prop :=
  ∀ n, P7559317605621515985.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P17071252887779398715

`A381968(A376214(A383724(n+1)))`
-/

namespace A378762.P17071252887779398715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A376214 (A383724 (n + 1)).toNat).toNat

end

end A378762.P17071252887779398715

namespace A378762

/-- `A381968(A376214(A383724(n+1)))` -/
def P17071252887779398715.Spec : Prop :=
  ∀ n, P17071252887779398715.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P4821653858514072127

`A379343(A379342(A383589(n+1)))`
-/

namespace A378762.P4821653858514072127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A379342 (A383589 (n + 1)).toNat).toNat

end

end A378762.P4821653858514072127

namespace A378762

/-- `A379343(A379342(A383589(n+1)))` -/
def P4821653858514072127.Spec : Prop :=
  ∀ n, P4821653858514072127.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P5725523625209855009

`A382499(A376214(A383722(n+1)))`
-/

namespace A378762.P5725523625209855009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A376214 (A383722 (n + 1)).toNat).toNat

end

end A378762.P5725523625209855009

namespace A378762

/-- `A382499(A376214(A383722(n+1)))` -/
def P5725523625209855009.Spec : Prop :=
  ∀ n, P5725523625209855009.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P3280383147182321482

`A382679(A376214(A383590(n+1)))`
-/

namespace A378762.P3280383147182321482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (A376214 (A383590 (n + 1)).toNat).toNat

end

end A378762.P3280383147182321482

namespace A378762

/-- `A382679(A376214(A383590(n+1)))` -/
def P3280383147182321482.Spec : Prop :=
  ∀ n, P3280383147182321482.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P10406347331022756059

`A381663(A383589(A379342(n+1)))`
-/

namespace A378762.P10406347331022756059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381663 (A383589 (A379342 (n + 1)).toNat).toNat

end

end A378762.P10406347331022756059

namespace A378762

/-- `A381663(A383589(A379342(n+1)))` -/
def P10406347331022756059.Spec : Prop :=
  ∀ n, P10406347331022756059.a n = A378762 (n + 1)

end A378762

/-! ## A378762.P10247933297711986630

`A378705(n+1)+A376214(n+1)-A379343(n+1)`
-/

namespace A378762.P10247933297711986630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378705 (n + 1) + A376214 (n + 1) - A379343 (n + 1)

end

end A378762.P10247933297711986630

namespace A378762

/-- `A378705(n+1)+A376214(n+1)-A379343(n+1)` -/
def P10247933297711986630.Spec : Prop :=
  ∀ n, P10247933297711986630.a n = A378762 (n + 1)

end A378762

/-!
# A378763: Lower matching number for the n X n torus grid graph.

The programs for A378763, there is no canonical definition to state claims against.
-/

/-! ## A378763.P4645754331870303949

`∑[A333257(floor(A010060(n+3)+ϕ^n))+1]`
-/

namespace A378763.P4645754331870303949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333257 ⌊(A010060 (n + 3) : ℝ) + Real.goldenRatio ^ n⌋.toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378763.P4645754331870303949

/-! ## A378763.P12170804682334425135

`A010815(A217429(n+1))+A008810(n+3)`
-/

namespace A378763.P12170804682334425135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A217429 (n + 1)).toNat + A008810 (n + 3)

end

end A378763.P12170804682334425135

/-! ## A378763.P5700321086447970716

`A366386(A325617(n))+A211265(2*(n+2))`
-/

namespace A378763.P5700321086447970716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366386 (A325617 n).toNat + A211265 (2 * (n + 2))

end

end A378763.P5700321086447970716

/-! ## A378763.P9492531947623322193

`A083889(A119016(2*(n+2)))+A008810(n+3)`
-/

namespace A378763.P9492531947623322193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083889 (A119016 (2 * (n + 2))).toNat + A008810 (n + 3)

end

end A378763.P9492531947623322193

/-! ## A378763.P6054724312564818483

`A083544(A049806(2*n+3)+A008967(n+4))`
-/

namespace A378763.P6054724312564818483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083544 (A049806 (2 * n + 3) + A008967 (n + 4)).toNat

end

end A378763.P6054724312564818483

/-!
# A378764: Sum of the semiprimes which are less than or equal to n minus the sum of the primes which are less than or equal to n.

The programs for A378764, there is no canonical definition to state claims against.
-/

/-! ## A378764.P17183569461744973389

`A140234(n+1)-A034387(n+1)`
-/

namespace A378764.P17183569461744973389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140234 (n + 1) - A034387 (n + 1)

end

end A378764.P17183569461744973389

/-!
# A378765: (Exponent of the highest power of 2 that divides n!), reduced modulo 10.

The programs for A378765, the canonical program `A378765.P1529449060136688071` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378765 has offset 0).

The definition of A378765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378765.P1529449060136688071

`A011371(n)%10`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378765

/-- `A011371(n)%10` -/
def P1529449060136688071.Spec : Prop :=
  ∀ n, P1529449060136688071.a n = A378765 n

theorem P1529449060136688071.correct : P1529449060136688071.Spec := by
  intro n
  simp only [A378765]

end A378765

/-! ## A378765.P14503438472939743476

`(n-A000120(n))%10`
-/

namespace A378765.P14503438472939743476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - A000120 n) 10

end

end A378765.P14503438472939743476

namespace A378765

/-- `(n-A000120(n))%10` -/
def P14503438472939743476.Spec : Prop :=
  ∀ n, P14503438472939743476.a n = A378765 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14503438472939743476.correct : P14503438472939743476.Spec := by
  sequence_tactic Tactics.offset_window_closers [A378765] [A378765.P14503438472939743476.a, A378765.P1529449060136688071.a] []

end A378765

/-! ## A378765.P8114835005718677380

`∑[∑{e}[and(n, -n), #]]%10`
-/

namespace A378765.P8114835005718677380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 10

end

end A378765.P8114835005718677380

namespace A378765

/-- `∑[∑{e}[and(n, -n), #]]%10` -/
def P8114835005718677380.Spec : Prop :=
  ∀ n, (P8114835005718677380.a n : ℤ) = A378765 n

end A378765

/-! ## A378765.P15192029574522423943

`(a(n-1)+val(n, 2))%10` with `a(0)=0`
-/

namespace A378765.P15192029574522423943
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + SequenceMachineLib.valuation n 2) % 10

end

end A378765.P15192029574522423943

namespace A378765

/-- `(a(n-1)+val(n, 2))%10` -/
def P15192029574522423943.Spec : Prop :=
  ∀ n, (P15192029574522423943.a n : ℤ) = A378765 n

end A378765

/-! ## A378765.P16204859089960237579

`(floor(n/2)+a(floor(n/2)))%10` with `a(0)=0`
-/

namespace A378765.P16204859089960237579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (⌊(n : ℚ) / 2⌋ + a ⌊(n : ℚ) / 2⌋.toNat) 10

end

end A378765.P16204859089960237579

namespace A378765

/-- `(floor(n/2)+a(floor(n/2)))%10` -/
def P16204859089960237579.Spec : Prop :=
  ∀ n, P16204859089960237579.a n = A378765 n

end A378765

/-! ## A378765.P4219876389827821263

`(n-∑[∑{e}[xor(n, -n), 2-#]])%10`
-/

namespace A378765.P4219876389827821263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, (2 - (Nat.factorization (f2 n).natAbs p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A378765.P4219876389827821263

namespace A378765

/-- `(n-∑[∑{e}[xor(n, -n), 2-#]])%10` -/
def P4219876389827821263.Spec : Prop :=
  ∀ n, P4219876389827821263.a n = A378765 n

end A378765

/-! ## A378765.P3167035632382332558

`A227361(or(1, n))%10`
-/

namespace A378765.P3167035632382332558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A227361 (Nat.lor 1 n)) 10

end

end A378765.P3167035632382332558

namespace A378765

/-- `A227361(or(1, n))%10` -/
def P3167035632382332558.Spec : Prop :=
  ∀ n, P3167035632382332558.a n = A378765 n

end A378765

/-! ## A378765.P13667294821100931432

`(A005187(n)-n)%10`
-/

namespace A378765.P13667294821100931432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005187 n - (n : ℤ)) 10

end

end A378765.P13667294821100931432

namespace A378765

/-- `(A005187(n)-n)%10` -/
def P13667294821100931432.Spec : Prop :=
  ∀ n, P13667294821100931432.a n = A378765 n

/-- Found by the tactic `unfold_references`. -/
theorem P13667294821100931432.correct : P13667294821100931432.Spec := by
  intro n
  simp only [A378765, Nat.add_sub_cancel, A378765.P13667294821100931432.a, A378765.P1529449060136688071.a, A005187, A005187.P3874015513960485494.a, A011371, A011371.P12398255777927387864.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378765

/-! ## A378765.P13523133756002721676

`A005187(floor(n/2))%10`
-/

namespace A378765.P13523133756002721676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005187 ⌊(n : ℚ) / 2⌋.toNat) 10

end

end A378765.P13523133756002721676

namespace A378765

/-- `A005187(floor(n/2))%10` -/
def P13523133756002721676.Spec : Prop :=
  ∀ n, P13523133756002721676.a n = A378765 n

end A378765

/-! ## A378765.P15227257538267836028

`A010879(n-(∑[1-∑{e}[or(n, -n), #]]-1))`
-/

namespace A378765.P15227257538267836028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 ((n : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j - 1)).toNat

end

end A378765.P15227257538267836028

namespace A378765

/-- `A010879(n-(∑[1-∑{e}[or(n, -n), #]]-1))` -/
def P15227257538267836028.Spec : Prop :=
  ∀ n, P15227257538267836028.a n = A378765 n

end A378765

/-!
# A378767: Numbers k that are not prime powers which are divisible by a cube greater than 1.

The programs for A378767, the canonical program `A378767.P8703849694120063449` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378767 has offset 1).

The definition of A378767 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9962 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378767.P8703849694120063449

`filter[A046099(1+n), A355447(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378767

/-- `filter[A046099(1+n), A355447(#)]` -/
def P8703849694120063449.Spec : Prop :=
  ∀ n, P8703849694120063449.a n = A378767 (n + 1)

theorem P8703849694120063449.correct : P8703849694120063449.Spec := by
  intro n
  simp only [A378767, Nat.add_sub_cancel]

end A378767

/-! ## A378767.P7060154522136656964

`∩[A046099(n+1), A378878(n+1)]`
-/

namespace A378767.P7060154522136656964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P7060154522136656964

namespace A378767

/-- `∩[A046099(n+1), A378878(n+1)]` -/
def P7060154522136656964.Spec : Prop :=
  ∀ n, (P7060154522136656964.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P9690126879274010086

`∩[A046099(n+1), A393201(n+1)]`
-/

namespace A378767.P9690126879274010086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P9690126879274010086

namespace A378767

/-- `∩[A046099(n+1), A393201(n+1)]` -/
def P9690126879274010086.Spec : Prop :=
  ∀ n, (P9690126879274010086.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P1287507913506189405

`∩[A046099(n+1), A379336(n+1)]`
-/

namespace A378767.P1287507913506189405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P1287507913506189405

namespace A378767

/-- `∩[A046099(n+1), A379336(n+1)]` -/
def P1287507913506189405.Spec : Prop :=
  ∀ n, (P1287507913506189405.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P17447328954565303169

`∩[A046099(n+1), A376271(n+1)]`
-/

namespace A378767.P17447328954565303169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376271 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P17447328954565303169

namespace A378767

/-- `∩[A046099(n+1), A376271(n+1)]` -/
def P17447328954565303169.Spec : Prop :=
  ∀ n, (P17447328954565303169.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P18295800112490104568

`∩[A046099(n+1), A126706(n+1)]`
-/

namespace A378767.P18295800112490104568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P18295800112490104568

namespace A378767

/-- `∩[A046099(n+1), A126706(n+1)]` -/
def P18295800112490104568.Spec : Prop :=
  ∀ n, (P18295800112490104568.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P13749700142090959619

`∩[A046099(n+1), A376384(n+1)]`
-/

namespace A378767.P13749700142090959619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P13749700142090959619

namespace A378767

/-- `∩[A046099(n+1), A376384(n+1)]` -/
def P13749700142090959619.Spec : Prop :=
  ∀ n, (P13749700142090959619.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P16868702426742686721

`∩[A046099(n+1), A389812(n+1)]`
-/

namespace A378767.P16868702426742686721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P16868702426742686721

namespace A378767

/-- `∩[A046099(n+1), A389812(n+1)]` -/
def P16868702426742686721.Spec : Prop :=
  ∀ n, (P16868702426742686721.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P15799932735739234389

`∩[A046099(n+1), A158871(n+1)]`
-/

namespace A378767.P15799932735739234389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P15799932735739234389

namespace A378767

/-- `∩[A046099(n+1), A158871(n+1)]` -/
def P15799932735739234389.Spec : Prop :=
  ∀ n, (P15799932735739234389.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P9903212039892150741

`∩[A024619(n+1), A046099(n+1)]`
-/

namespace A378767.P9903212039892150741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P9903212039892150741

namespace A378767

/-- `∩[A024619(n+1), A046099(n+1)]` -/
def P9903212039892150741.Spec : Prop :=
  ∀ n, (P9903212039892150741.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P4720773831473558817

`filter[A361102(n+2), A212793(#)+1]`
-/

namespace A378767.P4720773831473558817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat + 1 = 1) n)

end

end A378767.P4720773831473558817

namespace A378767

/-- `filter[A361102(n+2), A212793(#)+1]` -/
def P4720773831473558817.Spec : Prop :=
  ∀ n, P4720773831473558817.a n = A378767 (n + 1)

end A378767

/-! ## A378767.P4631463174295647929

`∩[A046099(n+1), A361102(n+1)]`
-/

namespace A378767.P4631463174295647929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P4631463174295647929

namespace A378767

/-- `∩[A046099(n+1), A361102(n+1)]` -/
def P4631463174295647929.Spec : Prop :=
  ∀ n, (P4631463174295647929.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P998835208870133217

`∩[A046099(n+1), A387335(n+1)]`
-/

namespace A378767.P998835208870133217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P998835208870133217

namespace A378767

/-- `∩[A046099(n+1), A387335(n+1)]` -/
def P998835208870133217.Spec : Prop :=
  ∀ n, (P998835208870133217.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P17500850414211786395

`∩[A046099(n+1), A085971(n+1)]`
-/

namespace A378767.P17500850414211786395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085971 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P17500850414211786395

namespace A378767

/-- `∩[A046099(n+1), A085971(n+1)]` -/
def P17500850414211786395.Spec : Prop :=
  ∀ n, (P17500850414211786395.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P1613124385987618996

`record[A048671(A046099(n+3))]`
-/

namespace A378767.P1613124385987618996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048671 (A046099 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378767.P1613124385987618996

namespace A378767

/-- `record[A048671(A046099(n+3))]` -/
def P1613124385987618996.Spec : Prop :=
  ∀ n, P1613124385987618996.a n = A378767 (n + 1)

end A378767

/-! ## A378767.P17238123993213238369

`filter[A046099(n+1), A143731(#)]`
-/

namespace A378767.P17238123993213238369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A378767.P17238123993213238369

namespace A378767

/-- `filter[A046099(n+1), A143731(#)]` -/
def P17238123993213238369.Spec : Prop :=
  ∀ n, P17238123993213238369.a n = A378767 (n + 1)

end A378767

/-! ## A378767.P5903156203161623665

`∩[A046099(n+1), A102467(n+1)]`
-/

namespace A378767.P5903156203161623665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P5903156203161623665

namespace A378767

/-- `∩[A046099(n+1), A102467(n+1)]` -/
def P5903156203161623665.Spec : Prop :=
  ∀ n, (P5903156203161623665.a n : ℤ) = A378767 (n + 1)

end A378767

/-! ## A378767.P5757878569843207791

`∩[A046099(n+1), A324455(n+1)]`
-/

namespace A378767.P5757878569843207791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324455 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378767.P5757878569843207791

namespace A378767

/-- `∩[A046099(n+1), A324455(n+1)]` -/
def P5757878569843207791.Spec : Prop :=
  ∀ n, (P5757878569843207791.a n : ℤ) = A378767 (n + 1)

end A378767

/-!
# A378768: Squares of powerful numbers that are not prime powers.

The programs for A378768, there is no canonical definition to state claims against.
-/

/-! ## A378768.P14933364160150953993

`A286708(n+1)²`
-/

namespace A378768.P14933364160150953993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1) ^ 2

end

end A378768.P14933364160150953993

/-! ## A378768.P12879696915288912533

`∑[A358173(A028310(n))]²`
-/

namespace A378768.P12879696915288912533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358173 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A378768.P12879696915288912533

/-! ## A378768.P7844900469922356789

`record[A286708(A344180(n))²]`
-/

namespace A378768.P7844900469922356789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A344180 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378768.P7844900469922356789

/-! ## A378768.P14740610131790631714

`A286708(A000027(1+n))^2`
-/

namespace A378768.P14740610131790631714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A000027 (1 + n)).toNat ^ 2

end

end A378768.P14740610131790631714

/-! ## A378768.P14688964208442345831

`(A365786(n+1)*A365787(n+1))²`
-/

namespace A378768.P14688964208442345831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A365786 (n + 1) * A365787 (n + 1)) ^ 2

end

end A378768.P14688964208442345831

/-! ## A378768.P18438292210376602471

`∪[A177492(n+1), A372404(n+1)]²`
-/

namespace A378768.P18438292210376602471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P18438292210376602471

/-! ## A378768.P11357896109365539708

`∪[A303606(n+1), A359280(n+1)]²`
-/

namespace A378768.P11357896109365539708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P11357896109365539708

/-! ## A378768.P14549182053765059510

`∪[A303606(n+1), A372404(n+1)]²`
-/

namespace A378768.P14549182053765059510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P14549182053765059510

/-! ## A378768.P18265361966710765083

`∪[A363216(n+1), A363217(n+1)]²`
-/

namespace A378768.P18265361966710765083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P18265361966710765083

/-! ## A378768.P14784324295254012585

`∪[A363169(n+1), A369417(n+1)]²`
-/

namespace A378768.P14784324295254012585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P14784324295254012585

/-! ## A378768.P5475596434536550561

`∪[A363216(n+1), A369417(n+1)]²`
-/

namespace A378768.P5475596434536550561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P5475596434536550561

/-! ## A378768.P5179279982929392685

`∪[A363169(n+1), A369636(n+1)]²`
-/

namespace A378768.P5179279982929392685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P5179279982929392685

/-! ## A378768.P6291890792293229741

`∪[A363216(n+1), A369636(n+1)]²`
-/

namespace A378768.P6291890792293229741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P6291890792293229741

/-! ## A378768.P5340166280332219522

`∪[A364930(n+1), A369636(n+1)]²`
-/

namespace A378768.P5340166280332219522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364930 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378768.P5340166280332219522

/-! ## A378768.P8173088200940129424

`A286708(n+1)*A365786(n+1)*A365787(n+1)`
-/

namespace A378768.P8173088200940129424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1) * A365786 (n + 1) * A365787 (n + 1)

end

end A378768.P8173088200940129424

/-! ## A378768.P612677239402197683

`(A286708(n+2)-A358173(n+1))*A286708(n+1)`
-/

namespace A378768.P612677239402197683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A286708 (n + 2) - A358173 (n + 1)) * A286708 (n + 1)

end

end A378768.P612677239402197683

/-! ## A378768.P1736981131472724885

`record[A286708(A366805(n))²]`
-/

namespace A378768.P1736981131472724885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A366805 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378768.P1736981131472724885

/-! ## A378768.P10258068065769501097

`record[A286708(A158416(n))²]`
-/

namespace A378768.P10258068065769501097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A158416 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378768.P10258068065769501097

/-! ## A378768.P8111598981357262533

`A286708(A028242(2*n))^2`
-/

namespace A378768.P8111598981357262533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A028242 (2 * n)).toNat ^ 2

end

end A378768.P8111598981357262533

/-! ## A378768.P12592227302203541336

`record[A286708(A126759(n))²]`
-/

namespace A378768.P12592227302203541336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (A126759 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378768.P12592227302203541336

/-!
# A378769: Intersection of A375055 and A376936.

The programs for A378769, there is no canonical definition to state claims against.
-/

/-! ## A378769.P11822882826170149987

`∩[A376936(1+n), A395197(n+1)]`
-/

namespace A378769.P11822882826170149987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378769.P11822882826170149987

/-! ## A378769.P5379664066262987256

`∩[A376936(n+1), A390950(n+1)]`
-/

namespace A378769.P5379664066262987256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378769.P5379664066262987256

/-! ## A378769.P14404182284276020755

`∩[A318720(n+1), A376936(n+1)]`
-/

namespace A378769.P14404182284276020755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378769.P14404182284276020755

/-! ## A378769.P14008177592912775671

`∩[A390950(n+1), A391968(n+1)]`
-/

namespace A378769.P14008177592912775671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391968 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378769.P14008177592912775671

/-! ## A378769.P113427617383061153

`∩[A391968(n+1), A395197(n+1)]`
-/

namespace A378769.P113427617383061153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378769.P113427617383061153

/-!
# A378772: Number of weakly decreasing sequences of positive integers [p1, p2, ..., p_k] satisfying n = (1 + p1*(1 + p2*(... (1 + p_k) ...))).

The programs for A378772, there is no canonical definition to state claims against.
-/

/-! ## A378772.P16488439685295467606

`A038548(xor(n², A277928(n)))`
-/

namespace A378772.P16488439685295467606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (Int.xor (n ^ 2 : ℤ) (A277928 n)).toNat

end

end A378772.P16488439685295467606

/-!
# A378774: Prime numbers with monotonically increasing digits, increasing by only 0 or 1.

The programs for A378774, there is no canonical definition to state claims against.
-/

/-! ## A378774.P2539144572181196159

`∩[A028864(n+1), A378949(n+1)]`
-/

namespace A378774.P2539144572181196159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378949 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P2539144572181196159

/-! ## A378774.P11487033792320677738

`∩[A028864(n+1), A068148(n+1)]`
-/

namespace A378774.P11487033792320677738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P11487033792320677738

/-! ## A378774.P12075862652087058952

`∩[A068148(n+1), A378949(n+1)]`
-/

namespace A378774.P12075862652087058952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378949 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P12075862652087058952

/-! ## A378774.P11742588839546829082

`∩[A028864(n+1), A032981(n+1)]`
-/

namespace A378774.P11742588839546829082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032981 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P11742588839546829082

/-! ## A378774.P15023685327786258000

`∩[A032524(n+1), A068148(n+1)]`
-/

namespace A378774.P15023685327786258000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P15023685327786258000

/-! ## A378774.P11300886602929668010

`∩[A028864(n+1), A376425(n+1)]`
-/

namespace A378774.P11300886602929668010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378774.P11300886602929668010

/-!
# A378775: Prime numbers with monotonically decreasing digits, differing by at most 1.

The programs for A378775, there is no canonical definition to state claims against.
-/

/-! ## A378775.P10356836179964853441

`∩[A028867(n+1), A032981(n+1)]`
-/

namespace A378775.P10356836179964853441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028867 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032981 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378775.P10356836179964853441

/-! ## A378775.P12099012453825236698

`∩[A028867(n+1), A068148(n+1)]`
-/

namespace A378775.P12099012453825236698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028867 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378775.P12099012453825236698

/-! ## A378775.P15319825699490219013

`∩[A028867(n+1), A376425(n+1)]`
-/

namespace A378775.P15319825699490219013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028867 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378775.P15319825699490219013

/-! ## A378775.P10600924788542579858

`∩[A068148(n+1), A190220(n+1)]`
-/

namespace A378775.P10600924788542579858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378775.P10600924788542579858

/-! ## A378775.P421317850469910784

`∩[A028912(n), A068148(n+1)]`
-/

namespace A378775.P421317850469910784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378775.P421317850469910784

/-!
# A378776: Lexicographically earliest sequence of positive integers such that each multiset enclosed by a pair of equal terms, including the endpoints, is distinct.

The programs for A378776, there is no canonical definition to state claims against.
-/

/-! ## A378776.P6485404678766633424

`A002033(A185284(2*n))*A366493(n+1)`
-/

namespace A378776.P6485404678766633424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A185284 (2 * n)).toNat * A366493 (n + 1)

end

end A378776.P6485404678766633424

/-! ## A378776.P6517855047567756509

`A366493(n+1)*A367931(A377434(3*n+1))`
-/

namespace A378776.P6517855047567756509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366493 (n + 1) * A367931 (A377434 (3 * n + 1)).toNat

end

end A378776.P6517855047567756509

/-!
# A378777: a(n) = n^2 * binomial(3*n, n).

The programs for A378777, the canonical program `A378777.P5948531447088173051` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378777 has offset 0).

The definition of A378777 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*C(3*n, n)` (program `A378777.P5948531447088173051`, by `A378777.P5948531447088173051.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378777.P17573353302366903639

`n²*A005809(n)`
-/

namespace A378777.P17573353302366903639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A005809 n

end

end A378777.P17573353302366903639

namespace A378777

/-- `n²*A005809(n)` -/
def P17573353302366903639.Spec : Prop :=
  ∀ n, P17573353302366903639.a n = A378777 n

/-- Found by the tactic `unfold_references`. -/
theorem P17573353302366903639.correct : P17573353302366903639.Spec := by
  intro n
  simp only [A378777, Nat.add_sub_cancel, A378777.P17573353302366903639.a, A378777.P5948531447088173051.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378777

/-! ## A378777.P5948531447088173051

`n²*C(3*n, n)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378777

/-- `n²*C(3*n, n)` -/
def P5948531447088173051.Spec : Prop :=
  ∀ n, (P5948531447088173051.a n : ℤ) = A378777 n

theorem P5948531447088173051.correct : P5948531447088173051.Spec := by
  intro n
  simp only [A378777]

end A378777

/-! ## A378777.P5874037570301281962

`n²*A119301(∑[n])`
-/

namespace A378777.P5874037570301281962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A119301 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A378777.P5874037570301281962

namespace A378777

/-- `n²*A119301(∑[n])` -/
def P5874037570301281962.Spec : Prop :=
  ∀ n, P5874037570301281962.a n = A378777 n

end A378777

/-! ## A378777.P13568791223004526344

`n²*A264772(∑[n])`
-/

namespace A378777.P13568791223004526344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A264772 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A378777.P13568791223004526344

namespace A378777

/-- `n²*A264772(∑[n])` -/
def P13568791223004526344.Spec : Prop :=
  ∀ n, P13568791223004526344.a n = A378777 n

end A378777

/-! ## A378777.P17017477921406957123

`n²*record[A119301(n)]`
-/

namespace A378777.P17017477921406957123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119301 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378777.P17017477921406957123

namespace A378777

/-- `n²*record[A119301(n)]` -/
def P17017477921406957123.Spec : Prop :=
  ∀ n, P17017477921406957123.a n = A378777 n

end A378777

/-! ## A378777.P10116401203146827479

`n²*record[A264772(n)]`
-/

namespace A378777.P10116401203146827479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264772 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378777.P10116401203146827479

namespace A378777

/-- `n²*record[A264772(n)]` -/
def P10116401203146827479.Spec : Prop :=
  ∀ n, P10116401203146827479.a n = A378777 n

end A378777

/-! ## A378777.P1385306013237707901

`n²*record[A344503(n)]`
-/

namespace A378777.P1385306013237707901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378777.P1385306013237707901

namespace A378777

/-- `n²*record[A344503(n)]` -/
def P1385306013237707901.Spec : Prop :=
  ∀ n, P1385306013237707901.a n = A378777 n

end A378777

/-! ## A378777.P3054347974220962015

`n²*A065942(2*n)`
-/

namespace A378777.P3054347974220962015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A065942 (2 * n)

end

end A378777.P3054347974220962015

namespace A378777

/-- `n²*A065942(2*n)` -/
def P3054347974220962015.Spec : Prop :=
  ∀ n, P3054347974220962015.a n = A378777 n

end A378777

/-! ## A378777.P17436499972618698547

`n²*A081204(2*n)`
-/

namespace A378777.P17436499972618698547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A081204 (2 * n)

end

end A378777.P17436499972618698547

namespace A378777

/-- `n²*A081204(2*n)` -/
def P17436499972618698547.Spec : Prop :=
  ∀ n, P17436499972618698547.a n = A378777 n

end A378777

/-! ## A378777.P3694685633547874405

`n²*A303259(2*n+1)`
-/

namespace A378777.P3694685633547874405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A303259 (2 * n + 1)

end

end A378777.P3694685633547874405

namespace A378777

/-- `n²*A303259(2*n+1)` -/
def P3694685633547874405.Spec : Prop :=
  ∀ n, P3694685633547874405.a n = A378777 n

end A378777

/-! ## A378777.P12213858447791643124

`n²*A051033(A008585(n))`
-/

namespace A378777.P12213858447791643124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A051033 (A008585 n).toNat

end

end A378777.P12213858447791643124

namespace A378777

/-- `n²*A051033(A008585(n))` -/
def P12213858447791643124.Spec : Prop :=
  ∀ n, P12213858447791643124.a n = A378777 n

end A378777

/-! ## A378777.P2055507742372254370

`n*A000217(n)*A007226(n)`
-/

namespace A378777.P2055507742372254370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000217 n * A007226 n)

end

end A378777.P2055507742372254370

namespace A378777

/-- `n*A000217(n)*A007226(n)` -/
def P2055507742372254370.Spec : Prop :=
  ∀ n, P2055507742372254370.a n = A378777 n

end A378777

/-! ## A378777.P2802277587324686937

`A001105(n)*A005809(n)/2`
-/

namespace A378777.P2802277587324686937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001105 n * A005809 n : ℚ) / 2

end

end A378777.P2802277587324686937

namespace A378777

/-- `A001105(n)*A005809(n)/2` -/
def P2802277587324686937.Spec : Prop :=
  ∀ n, P2802277587324686937.a n = (A378777 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2802277587324686937.correct : P2802277587324686937.Spec := by
  intro n
  simp only [A378777, Nat.add_sub_cancel, A378777.P2802277587324686937.a, A378777.P5948531447088173051.a, A001105, A001105.P6098599260439307493.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378777

/-! ## A378777.P5624418627030605744

`n²*A269956(∑[n])`
-/

namespace A378777.P5624418627030605744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A269956 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A378777.P5624418627030605744

namespace A378777

/-- `n²*A269956(∑[n])` -/
def P5624418627030605744.Spec : Prop :=
  ∀ n, P5624418627030605744.a n = A378777 n

end A378777

/-! ## A378777.P13217934316805170873

`∑{#}[2*n, #*C(3*n, 2*n+1)]`
-/

namespace A378777.P13217934316805170873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k * Nat.choose (3 * n) (2 * n + 1)

end

end A378777.P13217934316805170873

namespace A378777

/-- `∑{#}[2*n, #*C(3*n, 2*n+1)]` -/
def P13217934316805170873.Spec : Prop :=
  ∀ n, (P13217934316805170873.a n : ℤ) = A378777 n

end A378777

/-! ## A378777.P4670116426007603436

`C(3*n, n)*n*n`
-/

namespace A378777.P4670116426007603436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) n * n * n

end

end A378777.P4670116426007603436

namespace A378777

/-- `C(3*n, n)*n*n` -/
def P4670116426007603436.Spec : Prop :=
  ∀ n, (P4670116426007603436.a n : ℤ) = A378777 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4670116426007603436.correct : P4670116426007603436.Spec := by
  intro n
  simp only [A378777, Nat.add_sub_cancel, A378777.P4670116426007603436.a, A378777.P5948531447088173051.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A378777

/-!
# A378778: a(n) = n^2 * 2^n * binomial(3*n, n).

The programs for A378778, the canonical program `A378778.P3394810026400038330` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378778 has offset 0).

The definition of A378778 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*2^n*C(3*n, n)` (program `A378778.P3394810026400038330`, by `A378778.P3394810026400038330.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378778.P3394810026400038330

`n²*2^n*C(3*n, n)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378778

/-- `n²*2^n*C(3*n, n)` -/
def P3394810026400038330.Spec : Prop :=
  ∀ n, (P3394810026400038330.a n : ℤ) = A378778 n

theorem P3394810026400038330.correct : P3394810026400038330.Spec := by
  intro n
  simp only [A378778]

end A378778

/-! ## A378778.P16795928024949359093

`n*A378780(n)`
-/

namespace A378778.P16795928024949359093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A378780 n

end

end A378778.P16795928024949359093

namespace A378778

/-- `n*A378780(n)` -/
def P16795928024949359093.Spec : Prop :=
  ∀ n, P16795928024949359093.a n = A378778 n

/-- Found by the tactic `unfold_references`. -/
theorem P16795928024949359093.correct : P16795928024949359093.Spec := by
  intro n
  simp only [A378778, Nat.add_sub_cancel, A378778.P16795928024949359093.a, A378778.P3394810026400038330.a, A378780, A378780.P2701749092905622344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378778

/-! ## A378778.P3667161725199278276

`n²*A228484(n)`
-/

namespace A378778.P3667161725199278276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A228484 n

end

end A378778.P3667161725199278276

namespace A378778

/-- `n²*A228484(n)` -/
def P3667161725199278276.Spec : Prop :=
  ∀ n, P3667161725199278276.a n = A378778 n

/-- Found by the tactic `unfold_references`. -/
theorem P3667161725199278276.correct : P3667161725199278276.Spec := by
  intro n
  simp only [A378778, Nat.add_sub_cancel, A378778.P3667161725199278276.a, A378778.P3394810026400038330.a, A228484, A228484.P202728195289297954.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378778

/-! ## A378778.P10135147287558092363

`A007758(n)*A005809(n)`
-/

namespace A378778.P10135147287558092363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007758 n * A005809 n

end

end A378778.P10135147287558092363

namespace A378778

/-- `A007758(n)*A005809(n)` -/
def P10135147287558092363.Spec : Prop :=
  ∀ n, P10135147287558092363.a n = A378778 n

/-- Found by the tactic `unfold_references`. -/
theorem P10135147287558092363.correct : P10135147287558092363.Spec := by
  intro n
  simp only [A378778, Nat.add_sub_cancel, A378778.P10135147287558092363.a, A378778.P3394810026400038330.a, A005809, A005809.P15087077436016713419.a, A007758, A007758.P17176775618145894956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378778

/-! ## A378778.P17906434115172006324

`C(3*n, n)*n²*2^n`
-/

namespace A378778.P17906434115172006324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) n * n ^ 2 * 2 ^ n

end

end A378778.P17906434115172006324

namespace A378778

/-- `C(3*n, n)*n²*2^n` -/
def P17906434115172006324.Spec : Prop :=
  ∀ n, (P17906434115172006324.a n : ℤ) = A378778 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17906434115172006324.correct : P17906434115172006324.Spec := by
  intro n
  simp only [A378778, Nat.add_sub_cancel, A378778.P17906434115172006324.a, A378778.P3394810026400038330.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A378778

/-! ## A378778.P11743209774282546168

`n*n*∑{#}[n, C(n, #)*C(3*n, n)]`
-/

namespace A378778.P11743209774282546168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (3 * n) n))

end

end A378778.P11743209774282546168

namespace A378778

/-- `n*n*∑{#}[n, C(n, #)*C(3*n, n)]` -/
def P11743209774282546168.Spec : Prop :=
  ∀ n, (P11743209774282546168.a n : ℤ) = A378778 n

end A378778

/-! ## A378778.P14537308866544551160

`2^n*A378777(n)`
-/

namespace A378778.P14537308866544551160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A378777 n

end

end A378778.P14537308866544551160

namespace A378778

/-- `2^n*A378777(n)` -/
def P14537308866544551160.Spec : Prop :=
  ∀ n, P14537308866544551160.a n = A378778 n

/-- Found by the tactic `unfold_references`. -/
theorem P14537308866544551160.correct : P14537308866544551160.Spec := by
  intro n
  simp only [A378778, Nat.add_sub_cancel, A378778.P14537308866544551160.a, A378778.P3394810026400038330.a, A378777, A378777.P5948531447088173051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378778

/-! ## A378778.P13685736968074159196

`n²*A128099(A033954(n))`
-/

namespace A378778.P13685736968074159196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A128099 (A033954 n).toNat

end

end A378778.P13685736968074159196

namespace A378778

/-- `n²*A128099(A033954(n))` -/
def P13685736968074159196.Spec : Prop :=
  ∀ n, P13685736968074159196.a n = A378778 n

end A378778

/-!
# A378779: a(n) = n^2 * 4^n * binomial(3*n, n).

The programs for A378779, the canonical program `A378779.P17655312302038564872` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378779 has offset 0).

The definition of A378779 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*4^n*C(3*n, n)` (program `A378779.P17655312302038564872`, by `A378779.P17655312302038564872.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378779.P17655312302038564872

`n²*4^n*C(3*n, n)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378779

/-- `n²*4^n*C(3*n, n)` -/
def P17655312302038564872.Spec : Prop :=
  ∀ n, (P17655312302038564872.a n : ℤ) = A378779 n

theorem P17655312302038564872.correct : P17655312302038564872.Spec := by
  intro n
  simp only [A378779]

end A378779

/-! ## A378779.P3225827329424791518

`n²*A006588(n)`
-/

namespace A378779.P3225827329424791518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A006588 n

end

end A378779.P3225827329424791518

namespace A378779

/-- `n²*A006588(n)` -/
def P3225827329424791518.Spec : Prop :=
  ∀ n, P3225827329424791518.a n = A378779 n

/-- Found by the tactic `unfold_references`. -/
theorem P3225827329424791518.correct : P3225827329424791518.Spec := by
  intro n
  simp only [A378779, Nat.add_sub_cancel, A378779.P3225827329424791518.a, A378779.P17655312302038564872.a, A006588, A006588.P10147441929737972849.a, A000302, A000302.P5166485833484575275.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378779

/-! ## A378779.P6599619030829207171

`A128782(n)*A005809(n)`
-/

namespace A378779.P6599619030829207171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128782 n * A005809 n

end

end A378779.P6599619030829207171

namespace A378779

/-- `A128782(n)*A005809(n)` -/
def P6599619030829207171.Spec : Prop :=
  ∀ n, P6599619030829207171.a n = A378779 n

/-- Found by the tactic `unfold_references`. -/
theorem P6599619030829207171.correct : P6599619030829207171.Spec := by
  intro n
  simp only [A378779, Nat.add_sub_cancel, A378779.P6599619030829207171.a, A378779.P17655312302038564872.a, A005809, A005809.P15087077436016713419.a, A128782, A128782.P8267303298175215525.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378779

/-! ## A378779.P4568444588917122571

`2^n*A378778(n)`
-/

namespace A378779.P4568444588917122571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A378778 n

end

end A378779.P4568444588917122571

namespace A378779

/-- `2^n*A378778(n)` -/
def P4568444588917122571.Spec : Prop :=
  ∀ n, P4568444588917122571.a n = A378779 n

end A378779

/-! ## A378779.P16914900962887030239

`n*2^n*A378780(n)`
-/

namespace A378779.P16914900962887030239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((2 ^ n : ℤ) * A378780 n)

end

end A378779.P16914900962887030239

namespace A378779

/-- `n*2^n*A378780(n)` -/
def P16914900962887030239.Spec : Prop :=
  ∀ n, P16914900962887030239.a n = A378779 n

end A378779

/-! ## A378779.P210636778654062953

`A036289(n)*A378780(n)`
-/

namespace A378779.P210636778654062953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n * A378780 n

end

end A378779.P210636778654062953

namespace A378779

/-- `A036289(n)*A378780(n)` -/
def P210636778654062953.Spec : Prop :=
  ∀ n, P210636778654062953.a n = A378779 n

end A378779

/-! ## A378779.P14625703861533447066

`A134401(n)*A378780(n)`
-/

namespace A378779.P14625703861533447066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134401 n * A378780 n

end

end A378779.P14625703861533447066

namespace A378779

/-- `A134401(n)*A378780(n)` -/
def P14625703861533447066.Spec : Prop :=
  ∀ n, P14625703861533447066.a n = A378779 n

end A378779

/-! ## A378779.P10664304479674839022

`A378780(n)/A005809(n)*A378780(n)`
-/

namespace A378779.P10664304479674839022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378780 n : ℚ) / (A005809 n : ℚ) * (A378780 n : ℚ)

end

end A378779.P10664304479674839022

namespace A378779

/-- `A378780(n)/A005809(n)*A378780(n)` -/
def P10664304479674839022.Spec : Prop :=
  ∀ n, P10664304479674839022.a n = (A378779 n : ℚ)

end A378779

/-!
# A378780: a(n) = n * 2^n * binomial(3*n, n).

The programs for A378780, the canonical program `A378780.P2701749092905622344` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378780 has offset 0).

The definition of A378780 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*2^n*C(3*n, n)` (program `A378780.P2701749092905622344`, by `A378780.P2701749092905622344.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378780.P2701749092905622344

`n*2^n*C(3*n, n)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378780

/-- `n*2^n*C(3*n, n)` -/
def P2701749092905622344.Spec : Prop :=
  ∀ n, (P2701749092905622344.a n : ℤ) = A378780 n

theorem P2701749092905622344.correct : P2701749092905622344.Spec := by
  intro n
  simp only [A378780]

end A378780

/-! ## A378780.P13564199033729833604

`n*A228484(n)`
-/

namespace A378780.P13564199033729833604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A228484 n

end

end A378780.P13564199033729833604

namespace A378780

/-- `n*A228484(n)` -/
def P13564199033729833604.Spec : Prop :=
  ∀ n, P13564199033729833604.a n = A378780 n

/-- Found by the tactic `unfold_references`. -/
theorem P13564199033729833604.correct : P13564199033729833604.Spec := by
  intro n
  simp only [A378780, Nat.add_sub_cancel, A378780.P13564199033729833604.a, A378780.P2701749092905622344.a, A228484, A228484.P202728195289297954.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378780

/-! ## A378780.P16167765398329929653

`A036289(n)*A005809(n)`
-/

namespace A378780.P16167765398329929653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n * A005809 n

end

end A378780.P16167765398329929653

namespace A378780

/-- `A036289(n)*A005809(n)` -/
def P16167765398329929653.Spec : Prop :=
  ∀ n, P16167765398329929653.a n = A378780 n

/-- Found by the tactic `unfold_references`. -/
theorem P16167765398329929653.correct : P16167765398329929653.Spec := by
  intro n
  simp only [A378780, Nat.add_sub_cancel, A378780.P16167765398329929653.a, A378780.P2701749092905622344.a, A005809, A005809.P15087077436016713419.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378780

/-! ## A378780.P723023071907401510

`2^n*C(3*n, n)*n`
-/

namespace A378780.P723023071907401510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose (3 * n) n * n

end

end A378780.P723023071907401510

namespace A378780

/-- `2^n*C(3*n, n)*n` -/
def P723023071907401510.Spec : Prop :=
  ∀ n, (P723023071907401510.a n : ℤ) = A378780 n

/-- Found by the tactic `unfold_ring`. -/
theorem P723023071907401510.correct : P723023071907401510.Spec := by
  intro n
  simp only [A378780, Nat.add_sub_cancel, A378780.P723023071907401510.a, A378780.P2701749092905622344.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A378780

/-! ## A378780.P12383751616251678847

`n*∑{#}[n, C(n, #)*C(3*n, n)]`
-/

namespace A378780.P12383751616251678847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (3 * n) n)

end

end A378780.P12383751616251678847

namespace A378780

/-- `n*∑{#}[n, C(n, #)*C(3*n, n)]` -/
def P12383751616251678847.Spec : Prop :=
  ∀ n, (P12383751616251678847.a n : ℤ) = A378780 n

end A378780

/-! ## A378780.P4808255358578106269

`2^n*n*A005809(n)`
-/

namespace A378780.P4808255358578106269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n * n : ℤ) * A005809 n

end

end A378780.P4808255358578106269

namespace A378780

/-- `2^n*n*A005809(n)` -/
def P4808255358578106269.Spec : Prop :=
  ∀ n, P4808255358578106269.a n = A378780 n

/-- Found by the tactic `unfold_references`. -/
theorem P4808255358578106269.correct : P4808255358578106269.Spec := by
  intro n
  simp only [A378780, Nat.add_sub_cancel, A378780.P4808255358578106269.a, A378780.P2701749092905622344.a, A005809, A005809.P15087077436016713419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378780

/-! ## A378780.P11014735986214847132

`n*2^n*A269956(∑[n])`
-/

namespace A378780.P11014735986214847132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((2 ^ n : ℤ) * A269956 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A378780.P11014735986214847132

namespace A378780

/-- `n*2^n*A269956(∑[n])` -/
def P11014735986214847132.Spec : Prop :=
  ∀ n, P11014735986214847132.a n = A378780 n

end A378780

/-! ## A378780.P8972473633626906284

`n*(2*n+1)*A153231(n)`
-/

namespace A378780.P8972473633626906284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((2 * n + 1 : ℤ) * A153231 n)

end

end A378780.P8972473633626906284

namespace A378780

/-- `n*(2*n+1)*A153231(n)` -/
def P8972473633626906284.Spec : Prop :=
  ∀ n, P8972473633626906284.a n = A378780 n

end A378780

/-! ## A378780.P16203728357437283692

`n*lcm(A005809(n), A153231(n))`
-/

namespace A378780.P16203728357437283692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Int.lcm (A005809 n) (A153231 n)

end

end A378780.P16203728357437283692

namespace A378780

/-- `n*lcm(A005809(n), A153231(n))` -/
def P16203728357437283692.Spec : Prop :=
  ∀ n, (P16203728357437283692.a n : ℤ) = A378780 n

end A378780

/-!
# A378781: a(n) = n^3 * 2^n * binomial(3*n, n) / 3.

The programs for A378781, the canonical program `A378781.P6898465891069053923` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378781 has offset 0).

The definition of A378781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378781.P6655349048977981034

`n^3*2^n*C(3*n, n)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A378781.P6655349048977981034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 * 2 ^ n * Nat.choose (3 * n) n : ℚ) / 3

end

end A378781.P6655349048977981034

namespace A378781

/-- `n^3*2^n*C(3*n, n)/3` -/
def P6655349048977981034.Spec : Prop :=
  ∀ n, P6655349048977981034.a n = (A378781 n : ℚ)

end A378781

/-! ## A378781.P6898465891069053923

`n*A378778(n)/3`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378781

/-- `n*A378778(n)/3` -/
def P6898465891069053923.Spec : Prop :=
  ∀ n, P6898465891069053923.a n = (A378781 n : ℚ)

end A378781

/-! ## A378781.P18005817867173943490

`n²*A378780(n)/3`
-/

namespace A378781.P18005817867173943490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A378780 n : ℚ) / 3

end

end A378781.P18005817867173943490

namespace A378781

/-- `n²*A378780(n)/3` -/
def P18005817867173943490.Spec : Prop :=
  ∀ n, P18005817867173943490.a n = (A378781 n : ℚ)

end A378781

/-! ## A378781.P8107358364809212776

`A128789(n)*A005809(n)/3`
-/

namespace A378781.P8107358364809212776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128789 n * A005809 n : ℚ) / 3

end

end A378781.P8107358364809212776

namespace A378781

/-- `A128789(n)*A005809(n)/3` -/
def P8107358364809212776.Spec : Prop :=
  ∀ n, P8107358364809212776.a n = (A378781 n : ℚ)

end A378781

/-!
# A378784: a(1)=1, a(2)=2, then the terms from a(2^k + 1) to a(2^(k+1)) are the first 2^k terms in reverse order, increased by a(2^k).

The programs for A378784, the canonical program `A378784.P5059854642230422677` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378784 has offset 1).

The definition of A378784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378784.P5059854642230422677

`A164677(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378784

/-- `A164677(n)+a(n-1)` -/
def P5059854642230422677.Spec : Prop :=
  ∀ n, P5059854642230422677.a n = A378784 (n + 1)

theorem P5059854642230422677.correct : P5059854642230422677.Spec := by
  intro n
  simp only [A378784, Nat.add_sub_cancel]

end A378784

/-! ## A378784.P1360175323625479993

`A029931(xor(n, floor(n/2)))+1`
-/

namespace A378784.P1360175323625479993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat + 1

end

end A378784.P1360175323625479993

namespace A378784

/-- `A029931(xor(n, floor(n/2)))+1` -/
def P1360175323625479993.Spec : Prop :=
  ∀ n, P1360175323625479993.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P6547566994484922310

`A005811(n)+a(floor(n/2))` with `a(0)=1`
-/

namespace A378784.P6547566994484922310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005811 n + a ⌊(n : ℚ) / 2⌋.toNat

end

end A378784.P6547566994484922310

namespace A378784

/-- `A005811(n)+a(floor(n/2))` -/
def P6547566994484922310.Spec : Prop :=
  ∀ n, P6547566994484922310.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P17641038030722722105

`A029931(A003188(n))+1`
-/

namespace A378784.P17641038030722722105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A003188 n).toNat + 1

end

end A378784.P17641038030722722105

namespace A378784

/-- `A029931(A003188(n))+1` -/
def P17641038030722722105.Spec : Prop :=
  ∀ n, P17641038030722722105.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P13513792348184258559

`A359042(A341915(n))+1`
-/

namespace A378784.P13513792348184258559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359042 (A341915 n).toNat + 1

end

end A378784.P13513792348184258559

namespace A378784

/-- `A359042(A341915(n))+1` -/
def P13513792348184258559.Spec : Prop :=
  ∀ n, P13513792348184258559.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P4558327459965381774

`A073642(A048724(n))+1`
-/

namespace A378784.P4558327459965381774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (A048724 n).toNat + 1

end

end A378784.P4558327459965381774

namespace A378784

/-- `A073642(A048724(n))+1` -/
def P4558327459965381774.Spec : Prop :=
  ∀ n, P4558327459965381774.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P14334390515047019387

`A227192(A004760(n+2))`
-/

namespace A378784.P14334390515047019387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227192 (A004760 (n + 2)).toNat

end

end A378784.P14334390515047019387

namespace A378784

/-- `A227192(A004760(n+2))` -/
def P14334390515047019387.Spec : Prop :=
  ∀ n, P14334390515047019387.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P16010250421944214206

`A073642(A065621(n+1))+1`
-/

namespace A378784.P16010250421944214206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (A065621 (n + 1)).toNat + 1

end

end A378784.P16010250421944214206

namespace A378784

/-- `A073642(A065621(n+1))+1` -/
def P16010250421944214206.Spec : Prop :=
  ∀ n, P16010250421944214206.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P572447083124529180

`A266475(A243353(n))+1`
-/

namespace A378784.P572447083124529180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266475 (A243353 n).toNat + 1

end

end A378784.P572447083124529180

namespace A378784

/-- `A266475(A243353(n))+1` -/
def P572447083124529180.Spec : Prop :=
  ∀ n, P572447083124529180.a n = A378784 (n + 1)

end A378784

/-! ## A378784.P1840736931502114296

`A066328(A302033(n))+1`
-/

namespace A378784.P1840736931502114296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A302033 n).toNat + 1

end

end A378784.P1840736931502114296

namespace A378784

/-- `A066328(A302033(n))+1` -/
def P1840736931502114296.Spec : Prop :=
  ∀ n, P1840736931502114296.a n = A378784 (n + 1)

end A378784

/-!
# A378786: G.f. A(x) satisfies A(x) = 1 + x * (1+x)^2 * A(x)^4.

The programs for A378786, the canonical program `A378786.P5184730850239847370` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378786 has offset 0).

The definition of A378786 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378786.P5184730850239847370

`∑{#}[n, C(2*#, n-#)*A002293(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378786

/-- `∑{#}[n, C(2*#, n-#)*A002293(#)]` -/
def P5184730850239847370.Spec : Prop :=
  ∀ n, P5184730850239847370.a n = A378786 n

theorem P5184730850239847370.correct : P5184730850239847370.Spec := by
  intro n
  simp only [A378786]

end A378786

/-! ## A378786.P11121633326648009169

`∑{#}[n, C(4*#+1, #)*C(2*#, n-#)/(4*#+1)]`
-/

namespace A378786.P11121633326648009169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (4 * k + 1) k * Nat.choose (2 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ) / (4 * k + 1 : ℚ)

end

end A378786.P11121633326648009169

namespace A378786

/-- `∑{#}[n, C(4*#+1, #)*C(2*#, n-#)/(4*#+1)]` -/
def P11121633326648009169.Spec : Prop :=
  ∀ n, P11121633326648009169.a n = (A378786 n : ℚ)

end A378786

/-! ## A378786.P17651751090089770910

`A381785(n)-a(n-1)` with `a(0)=1`
-/

namespace A378786.P17651751090089770910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A381785 n - a (n - 1)

end

end A378786.P17651751090089770910

namespace A378786

/-- `A381785(n)-a(n-1)` -/
def P17651751090089770910.Spec : Prop :=
  ∀ n, P17651751090089770910.a n = A378786 n

end A378786

/-!
# A378787: G.f. A(x) satisfies A(x) = ( 1 + x * (1 + x*A(x)^2)^3 )^2.

The programs for A378787, the canonical program `A378787.P12099371461530331457` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378787 has offset 0).

The definition of A378787 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378787.P12099371461530331457

`∑{#}[n, C(4*(n-#)+2, #)*C(3*#, n-#)/(2*(n-#)+1)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378787

/-- `∑{#}[n, C(4*(n-#)+2, #)*C(3*#, n-#)/(2*(n-#)+1)]` -/
def P12099371461530331457.Spec : Prop :=
  ∀ n, P12099371461530331457.a n = (A378787 n : ℚ)

end A378787

/-! ## A378787.P3508493339883720070

`∑{#}[n, A137957(#)*A137957(n-#)]`
-/

namespace A378787.P3508493339883720070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A137957 k * A137957 (n - k)

end

end A378787.P3508493339883720070

namespace A378787

/-- `∑{#}[n, A137957(#)*A137957(n-#)]` -/
def P3508493339883720070.Spec : Prop :=
  ∀ n, P3508493339883720070.a n = A378787 n

end A378787

/-!
# A378788: Lower matching number of the (n,n)-stacked book graph.

The programs for A378788, the canonical program `A378788.P16792531481812554023` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378788 has offset 1).

The definition of A378788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378788.P16792531481812554023

`ogf((1+x+2x^2+2x^4)/(1-x-2x^3+2x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378788

/-- `ogf((1+x+2x^2+2x^4)/(1-x-2x^3+2x^4+x^6-x^7))` -/
def P16792531481812554023.Spec : Prop :=
  ∀ n, P16792531481812554023.a n = A378788 (n + 1)

theorem P16792531481812554023.correct : P16792531481812554023.Spec := by
  intro n
  simp only [A378788, Nat.add_sub_cancel]

end A378788

/-! ## A378788.P136423319398048220

`A212984(n)+A087508(n)`
-/

namespace A378788.P136423319398048220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212984 n + A087508 n

end

end A378788.P136423319398048220

namespace A378788

/-- `A212984(n)+A087508(n)` -/
def P136423319398048220.Spec : Prop :=
  ∀ n, P136423319398048220.a n = A378788 (n + 1)

end A378788

/-! ## A378788.P15862671358062057024

`A007980(n)-A002264(n*A079978(n))`
-/

namespace A378788.P15862671358062057024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007980 n - A002264 ((n : ℤ) * A079978 n).toNat

end

end A378788.P15862671358062057024

namespace A378788

/-- `A007980(n)-A002264(n*A079978(n))` -/
def P15862671358062057024.Spec : Prop :=
  ∀ n, P15862671358062057024.a n = A378788 (n + 1)

end A378788

/-! ## A378788.P11920279897180489231

`A008806(A047271(n+1))`
-/

namespace A378788.P11920279897180489231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008806 (A047271 (n + 1)).toNat

end

end A378788.P11920279897180489231

namespace A378788

/-- `A008806(A047271(n+1))` -/
def P11920279897180489231.Spec : Prop :=
  ∀ n, P11920279897180489231.a n = A378788 (n + 1)

end A378788

/-! ## A378788.P17943588790033313713

`A211540(A235451(2*n))+n+1`
-/

namespace A378788.P17943588790033313713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211540 (A235451 (2 * n)).toNat + (n + 1 : ℤ)

end

end A378788.P17943588790033313713

namespace A378788

/-- `A211540(A235451(2*n))+n+1` -/
def P17943588790033313713.Spec : Prop :=
  ∀ n, P17943588790033313713.a n = A378788 (n + 1)

end A378788

/-! ## A378788.P10315624419715406039

`A094909(A047268(n+2))`
-/

namespace A378788.P10315624419715406039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094909 (A047268 (n + 2)).toNat

end

end A378788.P10315624419715406039

namespace A378788

/-- `A094909(A047268(n+2))` -/
def P10315624419715406039.Spec : Prop :=
  ∀ n, P10315624419715406039.a n = A378788 (n + 1)

end A378788

/-!
# A378789: Numbers k such that tau(k) == 1 (mod(2*(tau(k+prime(k)-1)))), where tau(k) = A000005(k).

The programs for A378789, there is no canonical definition to state claims against.
-/

/-! ## A378789.P3184913104820553172

`A010462(A285413(n+1))²`
-/

namespace A378789.P3184913104820553172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010462 (A285413 (n + 1)).toNat ^ 2

end

end A378789.P3184913104820553172

/-! ## A378789.P12524301944854790722

`filter[A318690(n+1), A369004(#)]`
-/

namespace A378789.P12524301944854790722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369004 (f1 j).toNat = 1) n)

end

end A378789.P12524301944854790722

/-!
# A378790: Lower matching number of the n X n king graph.

The programs for A378790, the canonical program `A378790.P5769147238918900530` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378790 has offset 1).

The definition of A378790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378790.P5769147238918900530

`ogf((2x+x^2+x^3+x^4+x^5)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378790

/-- `ogf((2x+x^2+x^3+x^4+x^5)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P5769147238918900530.Spec : Prop :=
  ∀ n, P5769147238918900530.a n = A378790 (n + 1)

theorem P5769147238918900530.correct : P5769147238918900530.Spec := by
  intro n
  simp only [A378790, Nat.add_sub_cancel]

end A378790

/-! ## A378790.P9706632787802346536

`∑[lcm(2, n)/2]+ceil(n/4)`
-/

namespace A378790.P9706632787802346536
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (⌈(n : ℚ) / 4⌉ : ℚ)

end

end A378790.P9706632787802346536

namespace A378790

/-- `∑[lcm(2, n)/2]+ceil(n/4)` -/
def P9706632787802346536.Spec : Prop :=
  ∀ n, P9706632787802346536.a n = (A378790 (n + 1) : ℚ)

end A378790

/-! ## A378790.P6929538515878400099

`round(comp[row(2*n²)+n]²/6)`
-/

namespace A378790.P6929538515878400099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * n ^ 2) + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ 2 : ℚ) / 6)

end

end A378790.P6929538515878400099

namespace A378790

/-- `round(comp[row(2*n²)+n]²/6)` -/
def P6929538515878400099.Spec : Prop :=
  ∀ n, P6929538515878400099.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P10412864279429934213

`round(A032438(1+n)/2)`
-/

namespace A378790.P10412864279429934213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A032438 (1 + n) : ℚ) / 2)

end

end A378790.P10412864279429934213

namespace A378790

/-- `round(A032438(1+n)/2)` -/
def P10412864279429934213.Spec : Prop :=
  ∀ n, P10412864279429934213.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P3870980063117214810

`ceil(A302393(1+n)/3)`
-/

namespace A378790.P3870980063117214810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A302393 (1 + n) : ℚ) / 3⌉

end

end A378790.P3870980063117214810

namespace A378790

/-- `ceil(A302393(1+n)/3)` -/
def P3870980063117214810.Spec : Prop :=
  ∀ n, P3870980063117214810.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P4991534475338948005

`ceil(A001318(n)+n/4)`
-/

namespace A378790.P4991534475338948005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001318 n : ℚ) + (n : ℚ) / 4⌉

end

end A378790.P4991534475338948005

namespace A378790

/-- `ceil(A001318(n)+n/4)` -/
def P4991534475338948005.Spec : Prop :=
  ∀ n, P4991534475338948005.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P16500034349112022141

`round(Δ[A002620(n)*(n+1)]/2)`
-/

namespace A378790.P16500034349112022141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) - f1 n : ℚ) / 2)

end

end A378790.P16500034349112022141

namespace A378790

/-- `round(Δ[A002620(n)*(n+1)]/2)` -/
def P16500034349112022141.Spec : Prop :=
  ∀ n, P16500034349112022141.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P11140485646752232800

`A110655(n)+A001318(n)`
-/

namespace A378790.P11140485646752232800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 n + A001318 n

end

end A378790.P11140485646752232800

namespace A378790

/-- `A110655(n)+A001318(n)` -/
def P11140485646752232800.Spec : Prop :=
  ∀ n, P11140485646752232800.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P17210983101433861667

`A396814(n)+A004525(n)`
-/

namespace A378790.P17210983101433861667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396814 n + A004525 n

end

end A378790.P17210983101433861667

namespace A378790

/-- `A396814(n)+A004525(n)` -/
def P17210983101433861667.Spec : Prop :=
  ∀ n, P17210983101433861667.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P13794001707647305803

`A396812(n)+A026741(n)`
-/

namespace A378790.P13794001707647305803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396812 n + A026741 n

end

end A378790.P13794001707647305803

namespace A378790

/-- `A396812(n)+A026741(n)` -/
def P13794001707647305803.Spec : Prop :=
  ∀ n, P13794001707647305803.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P8114788085620039746

`A397990(n)-A396811(n)`
-/

namespace A378790.P8114788085620039746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397990 n - A396811 n

end

end A378790.P8114788085620039746

namespace A378790

/-- `A397990(n)-A396811(n)` -/
def P8114788085620039746.Spec : Prop :=
  ∀ n, P8114788085620039746.a n = A378790 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8114788085620039746.correct : P8114788085620039746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378790, Nat.add_sub_cancel, A378790.P8114788085620039746.a, A378790.P5769147238918900530.a, A396811, A396811.P3599046288112504341.a, A397990, A397990.P7415381113754661748.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 2, 1, 1, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A378790

/-! ## A378790.P13927180095081262012

`A024219(n+1)-A144065(n)`
-/

namespace A378790.P13927180095081262012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024219 (n + 1) - A144065 n

end

end A378790.P13927180095081262012

namespace A378790

/-- `A024219(n+1)-A144065(n)` -/
def P13927180095081262012.Spec : Prop :=
  ∀ n, P13927180095081262012.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P5517963803456107416

`A274830(n+1)-A038707(n)`
-/

namespace A378790.P5517963803456107416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274830 (n + 1) - A038707 n

end

end A378790.P5517963803456107416

namespace A378790

/-- `A274830(n+1)-A038707(n)` -/
def P5517963803456107416.Spec : Prop :=
  ∀ n, P5517963803456107416.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P18263736041081849088

`A111710(n+1)-A391537(n+1)`
-/

namespace A378790.P18263736041081849088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111710 (n + 1) - A391537 (n + 1)

end

end A378790.P18263736041081849088

namespace A378790

/-- `A111710(n+1)-A391537(n+1)` -/
def P18263736041081849088.Spec : Prop :=
  ∀ n, P18263736041081849088.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P14865357971059125511

`A110654(A110654(n))+A001318(n)`
-/

namespace A378790.P14865357971059125511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A110654 n).toNat + A001318 n

end

end A378790.P14865357971059125511

namespace A378790

/-- `A110654(A110654(n))+A001318(n)` -/
def P14865357971059125511.Spec : Prop :=
  ∀ n, P14865357971059125511.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P4886343187850656923

`A110654(A110654(n))+∑[A026741(n)]`
-/

namespace A378790.P4886343187850656923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A110654 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378790.P4886343187850656923

namespace A378790

/-- `A110654(A110654(n))+∑[A026741(n)]` -/
def P4886343187850656923.Spec : Prop :=
  ∀ n, P4886343187850656923.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P12135729159836008443

`A054925(n+1)+A000217(n)-A211539(n)`
-/

namespace A378790.P12135729159836008443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 (n + 1) + (A000217 n - A211539 n)

end

end A378790.P12135729159836008443

namespace A378790

/-- `A054925(n+1)+A000217(n)-A211539(n)` -/
def P12135729159836008443.Spec : Prop :=
  ∀ n, P12135729159836008443.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P16004626435788377523

`A282513(n)+A178804(n+1)-A008624(n)`
-/

namespace A378790.P16004626435788377523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282513 n + A178804 (n + 1) - A008624 n

end

end A378790.P16004626435788377523

namespace A378790

/-- `A282513(n)+A178804(n+1)-A008624(n)` -/
def P16004626435788377523.Spec : Prop :=
  ∀ n, P16004626435788377523.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P854430063068029580

`A002620(n+1)+A000982(A004526(n+1))`
-/

namespace A378790.P854430063068029580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 1) + A000982 (A004526 (n + 1)).toNat

end

end A378790.P854430063068029580

namespace A378790

/-- `A002620(n+1)+A000982(A004526(n+1))` -/
def P854430063068029580.Spec : Prop :=
  ∀ n, P854430063068029580.a n = A378790 (n + 1)

end A378790

/-! ## A378790.P17172880980776746512

`A282513(n+1)+A282513(n)-A001318(n+1)`
-/

namespace A378790.P17172880980776746512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282513 (n + 1) + (A282513 n - A001318 (n + 1))

end

end A378790.P17172880980776746512

namespace A378790

/-- `A282513(n+1)+A282513(n)-A001318(n+1)` -/
def P17172880980776746512.Spec : Prop :=
  ∀ n, P17172880980776746512.a n = A378790 (n + 1)

end A378790

/-!
# A378792: Numbers k such that tau(k) == 1 (mod(2*(tau(prime(k) - k + 1)))), where tau(k) = A000005(k).

The programs for A378792, there is no canonical definition to state claims against.
-/

/-! ## A378792.P6492527436219574170

`A001358(n+4)^A001221(10^n)`
-/

namespace A378792.P6492527436219574170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001358 (n + 4) : ℚ) ^ (A001221 (10 ^ n) : ℤ)

end

end A378792.P6492527436219574170

/-! ## A378792.P10632007817932889500

`(A001358(n+4)%A066811(n+1))²`
-/

namespace A378792.P10632007817932889500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001358 (n + 4)) (A066811 (n + 1)) ^ 2

end

end A378792.P10632007817932889500

/-!
# A378794: Numbers k such that tau(k) == 1 (mod(2*(tau(k^2 + k - 1)))), where tau(k) = A000005(k).

The programs for A378794, there is no canonical definition to state claims against.
-/

/-! ## A378794.P15256886302467819647

`(A359157(n+1)%A179513(n+5))²`
-/

namespace A378794.P15256886302467819647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A359157 (n + 1)) (A179513 (n + 5)) ^ 2

end

end A378794.P15256886302467819647

/-! ## A378794.P1901002808120318257

`A359157(n+1)^A000034(A000244(n))`
-/

namespace A378794.P1901002808120318257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A359157 (n + 1) : ℚ) ^ (A000034 (A000244 n).toNat : ℤ)

end

end A378794.P1901002808120318257

/-! ## A378794.P16408465199323039800

`A359157(n+1)^A153655(A214561(n))`
-/

namespace A378794.P16408465199323039800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A359157 (n + 1) : ℚ) ^ (A153655 (A214561 n).toNat : ℤ)

end

end A378794.P16408465199323039800

/-! ## A378794.P15603505104470817346

`(eq[A008836(n+1), A095048(A172350(n))]+1)²`
-/

namespace A378794.P15603505104470817346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095048 (A172350 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1) ^ 2

end

end A378794.P15603505104470817346

/-!
# A378795: Ulam numbers that are semiprimes.

The programs for A378795, there is no canonical definition to state claims against.
-/

/-! ## A378795.P9994262819551454629

`∩[A001358(n+1), A002858(n+1)]`
-/

namespace A378795.P9994262819551454629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378795.P9994262819551454629

/-! ## A378795.P6585040737170096628

`∩[A001358(n+1), Δ[A078663(n+1)]]`
-/

namespace A378795.P6585040737170096628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378795.P6585040737170096628

/-! ## A378795.P7576608789179374999

`filter[A002858(n+1), A064911(#)]`
-/

namespace A378795.P7576608789179374999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A378795.P7576608789179374999

/-! ## A378795.P16248980797702003183

`filter[A186621(n+1)+1, A004526(A285884(#))]`
-/

namespace A378795.P16248980797702003183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A004526 (A285884 (f1 j).toNat).toNat = 1) n)

end

end A378795.P16248980797702003183

/-! ## A378795.P4938433567121091421

`∩[A001358(n+1), A001281(A048951(n+1))]`
-/

namespace A378795.P4938433567121091421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A048951 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378795.P4938433567121091421

/-! ## A378795.P6774909041678693924

`∩[A001358(n+1), A110654(A048951(n+1)-1)]`
-/

namespace A378795.P6774909041678693924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A048951 (n + 1) - 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378795.P6774909041678693924

/-!
# A378796: Number of minimal edge cuts in the n-sun graph.

The programs for A378796, the canonical program `A378796.P2302645518933694793` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378796 has offset 1).

The definition of A378796 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378796.P11751287692360223241

`ogf((1+2x-7x^2)/(1-4x+2x^2+4x^3-3x^4))`
-/

namespace A378796.P11751287692360223241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -7] [1, -4, 2, 4, -3] n

end

end A378796.P11751287692360223241

namespace A378796

/-- `ogf((1+2x-7x^2)/(1-4x+2x^2+4x^3-3x^4))` -/
def P11751287692360223241.Spec : Prop :=
  ∀ n, P11751287692360223241.a n = A378796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11751287692360223241.correct : P11751287692360223241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378796] [A378796.P11751287692360223241.a, A378796.P2302645518933694793.a] [A046717, A046717.P6816879839242327483.a]

end A378796

/-! ## A378796.P2302645518933694793

`A046717(n+1)+n+1-1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378796

/-- `A046717(n+1)+n+1-1` -/
def P2302645518933694793.Spec : Prop :=
  ∀ n, P2302645518933694793.a n = A378796 (n + 1)

theorem P2302645518933694793.correct : P2302645518933694793.Spec := by
  intro n
  simp only [A378796, Nat.add_sub_cancel]

end A378796

/-! ## A378796.P2178144076606940370

`(3^(n+1)+(-1)^(n+1))/2+n+1-1`
-/

namespace A378796.P2178144076606940370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ (n + 1) : ℤ) + (-1) ^ (n + 1) : ℚ) / 2 + (n + 1 : ℚ) - 1

end

end A378796.P2178144076606940370

namespace A378796

/-- `(3^(n+1)+(-1)^(n+1))/2+n+1-1` -/
def P2178144076606940370.Spec : Prop :=
  ∀ n, P2178144076606940370.a n = (A378796 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2178144076606940370.correct : P2178144076606940370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378796] [A378796.P2178144076606940370.a, A378796.P2302645518933694793.a] [A046717, A046717.P6816879839242327483.a]

end A378796

/-! ## A378796.P15660931730877691091

`or(1, ∑[3^n])+n`
-/

namespace A378796.P15660931730877691091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + n

end

end A378796.P15660931730877691091

namespace A378796

/-- `or(1, ∑[3^n])+n` -/
def P15660931730877691091.Spec : Prop :=
  ∀ n, (P15660931730877691091.a n : ℤ) = A378796 (n + 1)

end A378796

/-! ## A378796.P14979831148869752066

`∑[xor(6, 3*a(n-1))]` with `a(0)=1`
-/

namespace A378796.P14979831148869752066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.xor 6 (3 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378796.P14979831148869752066

namespace A378796

/-- `∑[xor(6, 3*a(n-1))]` -/
def P14979831148869752066.Spec : Prop :=
  ∀ n, (P14979831148869752066.a n : ℤ) = A378796 (n + 1)

end A378796

/-! ## A378796.P3244735909837662260

`∑[2*and(1, n)+3^n]`
-/

namespace A378796.P3244735909837662260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land 1 n + 3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378796.P3244735909837662260

namespace A378796

/-- `∑[2*and(1, n)+3^n]` -/
def P3244735909837662260.Spec : Prop :=
  ∀ n, (P3244735909837662260.a n : ℤ) = A378796 (n + 1)

end A378796

/-! ## A378796.P14325808363833260366

`and(∑[3^n], -2)+n+1`
-/

namespace A378796.P14325808363833260366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-2) + (n + 1 : ℤ)

end

end A378796.P14325808363833260366

namespace A378796

/-- `and(∑[3^n], -2)+n+1` -/
def P14325808363833260366.Spec : Prop :=
  ∀ n, P14325808363833260366.a n = A378796 (n + 1)

end A378796

/-! ## A378796.P15954892519312151911

`∑[3^n]+∑[2-a(n-1)]` with `a(0)=0`
-/

namespace A378796.P15954892519312151911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  2 - f2 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A378796.P15954892519312151911

namespace A378796

/-- `∑[3^n]+∑[2-a(n-1)]` -/
def P15954892519312151911.Spec : Prop :=
  ∀ n, P15954892519312151911.a n = A378796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15954892519312151911.correct : P15954892519312151911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378796] [A378796.P15954892519312151911.f1, A378796.P15954892519312151911.f2, A378796.P15954892519312151911.a, A378796.P2302645518933694793.a] [A046717, A046717.P6816879839242327483.a]

end A378796

/-! ## A378796.P13015702614536447115

`∑[A105723(n)+1]`
-/

namespace A378796.P13015702614536447115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105723 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378796.P13015702614536447115

namespace A378796

/-- `∑[A105723(n)+1]` -/
def P13015702614536447115.Spec : Prop :=
  ∀ n, P13015702614536447115.a n = A378796 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13015702614536447115.correct : P13015702614536447115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378796] [A378796.P13015702614536447115.f1, A378796.P13015702614536447115.a, A378796.P2302645518933694793.a] [A046717, A046717.P6816879839242327483.a, A105723, A105723.P18140863241470504792.a]

end A378796

/-! ## A378796.P4013936952950609249

`xor(1, A120471(n)+n)`
-/

namespace A378796.P4013936952950609249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A120471 n + (n : ℤ))

end

end A378796.P4013936952950609249

namespace A378796

/-- `xor(1, A120471(n)+n)` -/
def P4013936952950609249.Spec : Prop :=
  ∀ n, P4013936952950609249.a n = A378796 (n + 1)

end A378796

