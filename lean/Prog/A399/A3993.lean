import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C010
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A399300: a(n) is the least even number whose n-th smallest Goldbach prime equals A398545(n).

The programs for A399300, there is no canonical definition to state claims against.
-/

/-! ## A399300.P13145709497426154398

`A294492(A090983(n+1))`
-/

namespace A399300.P13145709497426154398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294492 (A090983 (n + 1)).toNat

end

end A399300.P13145709497426154398

/-!
# A399301: Primes not in A398545.

The programs for A399301, there is no canonical definition to state claims against.
-/

/-! ## A399301.P8655488574202018435

`A302245(A126204(n))`
-/

namespace A399301.P8655488574202018435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302245 (A126204 n).toNat

end

end A399301.P8655488574202018435

/-! ## A399301.P8854132271510663735

`A329559(A061954(n+1)+A007674(n+1))`
-/

namespace A399301.P8854132271510663735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329559 (A061954 (n + 1) + A007674 (n + 1)).toNat

end

end A399301.P8854132271510663735

/-!
# A399303: Number of partitions of the 4-dimensional vector (n, n, n, n) into strictly distinct parts with nonnegative components, excluding elementary basis vectors (1,0,0,0), (0,1,0,0), (0,0,1,0), and (0,0,0,1).

The programs for A399303, there is no canonical definition to state claims against.
-/

/-! ## A399303.P11517019058541855800

`A397804(eq[4, row(n)+1-col(n)])`
-/

namespace A399303.P11517019058541855800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397804 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A399303.P11517019058541855800

/-!
# A399304: Number of transitive relations on n unlabeled points with no isolated point.

The programs for A399304, there is no canonical definition to state claims against.
-/

/-! ## A399304.P13475811472511969205

`A175526(A330019(n))-3`
-/

namespace A399304.P13475811472511969205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175526 (A330019 n).toNat - 3

end

end A399304.P13475811472511969205

/-!
# A399305: Integers whose minimal Lucas representation (A130310) ends in a 0 which if removed results in a valid minimal Lucas representation of another integer.

The programs for A399305, the canonical program `A399305.P13457833435346331970` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399305 has offset 1).

The definition of A399305 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8540 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A399305.P8072190178137971232

`comp[A399306(1+n)-1]+1`
-/

namespace A399305.P8072190178137971232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399306 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A399305.P8072190178137971232

namespace A399305

/-- `comp[A399306(1+n)-1]+1` -/
def P8072190178137971232.Spec : Prop :=
  ∀ n, (P8072190178137971232.a n : ℤ) = A399305 (n + 1)

end A399305

/-! ## A399305.P16706615864902509329

`∑[A007318(Δ[A190720(1+n)])]`
-/

namespace A399305.P16706615864902509329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190720 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399305.P16706615864902509329

namespace A399305

/-- `∑[A007318(Δ[A190720(1+n)])]` -/
def P16706615864902509329.Spec : Prop :=
  ∀ n, P16706615864902509329.a n = A399305 (n + 1)

end A399305

/-! ## A399305.P8823018057558860212

`∑[A278961(Δ[A190720(n+1)])]`
-/

namespace A399305.P8823018057558860212
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190720 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278961 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399305.P8823018057558860212

namespace A399305

/-- `∑[A278961(Δ[A190720(n+1)])]` -/
def P8823018057558860212.Spec : Prop :=
  ∀ n, P8823018057558860212.a n = A399305 (n + 1)

end A399305

/-! ## A399305.P4752915992747029748

`∑[A399721(Δ[A399306(n+1)])]`
-/

namespace A399305.P4752915992747029748
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399306 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399721 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399305.P4752915992747029748

namespace A399305

/-- `∑[A399721(Δ[A399306(n+1)])]` -/
def P4752915992747029748.Spec : Prop :=
  ∀ n, P4752915992747029748.a n = A399305 (n + 1)

end A399305

/-! ## A399305.P12256117866473560473

`∑[A143327(Δ[A190720(n+1)]+1)]`
-/

namespace A399305.P12256117866473560473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190720 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143327 (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399305.P12256117866473560473

namespace A399305

/-- `∑[A143327(Δ[A190720(n+1)]+1)]` -/
def P12256117866473560473.Spec : Prop :=
  ∀ n, P12256117866473560473.a n = A399305 (n + 1)

end A399305

/-! ## A399305.P13457833435346331970

`A063732(A187945(2+n))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A399305

/-- `A063732(A187945(2+n))` -/
def P13457833435346331970.Spec : Prop :=
  ∀ n, P13457833435346331970.a n = A399305 (n + 1)

theorem P13457833435346331970.correct : P13457833435346331970.Spec := by
  intro n
  simp only [A399305, Nat.add_sub_cancel]

end A399305

/-! ## A399305.P16063005052233345849

`lt[A399721(n+1), A278055(n+3)]+1`
-/

namespace A399305.P16063005052233345849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278055 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A399305.P16063005052233345849

namespace A399305

/-- `lt[A399721(n+1), A278055(n+3)]+1` -/
def P16063005052233345849.Spec : Prop :=
  ∀ n, (P16063005052233345849.a n : ℤ) = A399305 (n + 1)

end A399305

/-! ## A399305.P8535003462775193178

`A399721(A399306(n+2)-2)`
-/

namespace A399305.P8535003462775193178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399721 (A399306 (n + 2) - 2).toNat

end

end A399305.P8535003462775193178

namespace A399305

/-- `A399721(A399306(n+2)-2)` -/
def P8535003462775193178.Spec : Prop :=
  ∀ n, P8535003462775193178.a n = A399305 (n + 1)

end A399305

/-!
# A399306: Integers whose minimal Lucas representation (A130310) does not end in a 0 which if removed results in a valid minimal Lucas representation of another integer.

The programs for A399306, the canonical program `A399306.P3054891255912208153` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399306 has offset 1).

The definition of A399306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6180 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A399306.P3054891255912208153

`comp[A399305(n+1)-1]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A399306

/-- `comp[A399305(n+1)-1]+1` -/
def P3054891255912208153.Spec : Prop :=
  ∀ n, (P3054891255912208153.a n : ℤ) = A399306 (n + 1)

theorem P3054891255912208153.correct : P3054891255912208153.Spec := by
  intro n
  simp only [A399306, Nat.add_sub_cancel]

end A399306

/-! ## A399306.P17912501604644633332

`A249115(A187951(1+n))`
-/

namespace A399306.P17912501604644633332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249115 (A187951 (1 + n)).toNat

end

end A399306.P17912501604644633332

namespace A399306

/-- `A249115(A187951(1+n))` -/
def P17912501604644633332.Spec : Prop :=
  ∀ n, P17912501604644633332.a n = A399306 (n + 1)

end A399306

/-! ## A399306.P10337318136689422745

`comp[A063732(A187945(1+n))]`
-/

namespace A399306.P10337318136689422745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063732 (A187945 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A399306.P10337318136689422745

namespace A399306

/-- `comp[A063732(A187945(1+n))]` -/
def P10337318136689422745.Spec : Prop :=
  ∀ n, (P10337318136689422745.a n : ℤ) = A399306 (n + 1)

end A399306

/-! ## A399306.P9142703101773797851

`lt[n+2, A399721(n+1)]+1`
-/

namespace A399306.P9142703101773797851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399721 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A399306.P9142703101773797851

namespace A399306

/-- `lt[n+2, A399721(n+1)]+1` -/
def P9142703101773797851.Spec : Prop :=
  ∀ n, (P9142703101773797851.a n : ℤ) = A399306 (n + 1)

end A399306

/-! ## A399306.P13708974652278215396

`2+lt[A116543(n), A116543(n+2)]`
-/

namespace A399306.P13708974652278215396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116543 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116543 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399306.P13708974652278215396

namespace A399306

/-- `2+lt[A116543(n), A116543(n+2)]` -/
def P13708974652278215396.Spec : Prop :=
  ∀ n, (P13708974652278215396.a n : ℤ) = A399306 (n + 1)

end A399306

/-! ## A399306.P2034645173901267807

`comp[A111202(n+1)-9]`
-/

namespace A399306.P2034645173901267807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111202 (n + 1) - 9

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A399306.P2034645173901267807

namespace A399306

/-- `comp[A111202(n+1)-9]` -/
def P2034645173901267807.Spec : Prop :=
  ∀ n, (P2034645173901267807.a n : ℤ) = A399306 (n + 1)

end A399306

/-!
# A399309: Deterministic version of the random Fibonacci sequence, with signs from A191232 and the seed as (0,1).

The programs for A399309, there is no canonical definition to state claims against.
-/

/-! ## A399309.P7225963907879646718

`A194513(A077372(n+1)+6)`
-/

namespace A399309.P7225963907879646718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194513 (A077372 (n + 1) + 6).toNat

end

end A399309.P7225963907879646718

/-!
# A399310: Number of distinct entries in a slice of Pascal's square pyramid (A086754).

The programs for A399310, there is no canonical definition to state claims against.
-/

/-! ## A399310.P12212899238731284321

`A008805(n)-A198317(A132191(n+1))`
-/

namespace A399310.P12212899238731284321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n - A198317 (A132191 (n + 1)).toNat

end

end A399310.P12212899238731284321

/-! ## A399310.P7667242900103849376

`A248805(A252663(n+1))+A008805(n)`
-/

namespace A399310.P7667242900103849376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248805 (A252663 (n + 1)).toNat + A008805 n

end

end A399310.P7667242900103849376

/-!
# A399312: Number of partitions of n where the smallest part is equal to the number of divisors of n, d(n) = A000005(n).

The programs for A399312, there is no canonical definition to state claims against.
-/

/-! ## A399312.P15866214037679818673

`A026794(A000005(1+n)+∑[n])`
-/

namespace A399312.P15866214037679818673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (A000005 (1 + n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A399312.P15866214037679818673

/-! ## A399312.P11979271912070456575

`A063995(A361148(n+4)+Δ[A002088(n)])`
-/

namespace A399312.P11979271912070456575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063995 (A361148 (n + 4) + (f1 (n + 1) - f1 n)).toNat

end

end A399312.P11979271912070456575

/-! ## A399312.P14498449235311269654

`A326441(A392218(n+1))`
-/

namespace A399312.P14498449235311269654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326441 (A392218 (n + 1)).toNat

end

end A399312.P14498449235311269654

/-!
# A399313: Numbers k = rad(k) * p(k) * q(k) such that A008479(k) = 5, where rad = A007947, p = least prime factor of k, q = second smallest distinct prime factor of k.

The programs for A399313, there is no canonical definition to state claims against.
-/

/-! ## A399313.P3411136977322676137

`∩[A375144(n+1), A399320(n+1)]`
-/

namespace A399313.P3411136977322676137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P3411136977322676137

/-! ## A399313.P11822966370623074172

`∩[A386797(n+1), A399320(n+1)]`
-/

namespace A399313.P11822966370623074172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386797 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P11822966370623074172

/-! ## A399313.P16296786678723127440

`∩[A398444(n+1), A399320(n+1)]`
-/

namespace A399313.P16296786678723127440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P16296786678723127440

/-! ## A399313.P11732921197895454172

`∩[A377817(n+1), A399320(n+1)]`
-/

namespace A399313.P11732921197895454172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377817 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P11732921197895454172

/-! ## A399313.P12219104478807238122

`∩[A072413(n+1), A399320(n+1)]`
-/

namespace A399313.P12219104478807238122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P12219104478807238122

/-! ## A399313.P14008763973503683251

`∩[A338539(n+1), A399320(n+1)]`
-/

namespace A399313.P14008763973503683251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P14008763973503683251

/-! ## A399313.P15275933861081499109

`∩[A036785(n+1), A399320(n+1)]`
-/

namespace A399313.P15275933861081499109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P15275933861081499109

/-! ## A399313.P4874193918565915630

`∩[A082295(n+1), A399320(n+1)]`
-/

namespace A399313.P4874193918565915630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082295 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P4874193918565915630

/-! ## A399313.P14881410682018434985

`filter[A399320(n+1), A355454(#)]`
-/

namespace A399313.P14881410682018434985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355454 (f1 j).toNat = 1) n)

end

end A399313.P14881410682018434985

/-! ## A399313.P569372247560379521

`filter[A399320(n+1), A353625(#)]`
-/

namespace A399313.P569372247560379521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n)

end

end A399313.P569372247560379521

/-! ## A399313.P13249608170777683509

`∩[A398264(n+1), A399320(n+1)]`
-/

namespace A399313.P13249608170777683509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A399313.P13249608170777683509

/-!
# A399316: Number of Gauss diagrams of meander curves with 2n+1 crossings.

The programs for A399316, there is no canonical definition to state claims against.
-/

/-! ## A399316.P7225437058072236723

`A034888(2*(1+n)!)`
-/

namespace A399316.P7225437058072236723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (2 * Nat.factorial (1 + n))

end

end A399316.P7225437058072236723

/-!
# A399318: Row products of the triangle A107711.

The programs for A399318, there is no canonical definition to state claims against.
-/

/-! ## A399318.P2975951315825067386

`A121426(A293046(n))`
-/

namespace A399318.P2975951315825067386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121426 (A293046 n).toNat

end

end A399318.P2975951315825067386

/-! ## A399318.P6807527483230150030

`A327148(A153958(n))`
-/

namespace A399318.P6807527483230150030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327148 (A153958 n).toNat

end

end A399318.P6807527483230150030

/-! ## A399318.P9280503139339399701

`A222120(A328357(n))`
-/

namespace A399318.P9280503139339399701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222120 (A328357 n).toNat

end

end A399318.P9280503139339399701

/-!
# A399320: Numbers k such that A008479(k) = 5.

The programs for A399320, there is no canonical definition to state claims against.
-/

/-! ## A399320.P13115169587342171830

`eq[5, A008479(n+1)]+1`
-/

namespace A399320.P13115169587342171830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A399320.P13115169587342171830

/-! ## A399320.P4172873942707391583

`eq[5, A008479(A028310(n))]`
-/

namespace A399320.P4172873942707391583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A399320.P4172873942707391583

/-! ## A399320.P6283699731896800851

`eq[5, A008479(A233583(n+1))]`
-/

namespace A399320.P6283699731896800851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A399320.P6283699731896800851

/-!
# A399324: a(n) = (1/(n + 2)) * Sum_{k=0..n} binomial(2*k, k) * binomial(n+2, k+1). Row sums of A106534.

The programs for A399324, the canonical program `A399324.P15725540353166825345` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399324 has offset 0).

The definition of A399324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399324.P15725540353166825345

`1/(n+2)*∑{#}[n, C(2*#, #)*C(n+2, #+1)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399324

/-- `1/(n+2)*∑{#}[n, C(2*#, #)*C(n+2, #+1)]` -/
def P15725540353166825345.Spec : Prop :=
  ∀ n, P15725540353166825345.a n = (A399324 n : ℚ)

end A399324

/-! ## A399324.P6689705012664119570

`∑[A026759(n)]`
-/

namespace A399324.P6689705012664119570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026759 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P6689705012664119570

namespace A399324

/-- `∑[A026759(n)]` -/
def P6689705012664119570.Spec : Prop :=
  ∀ n, P6689705012664119570.a n = A399324 n

end A399324

/-! ## A399324.P11579704625342183398

`∑[A026764(2*n)]`
-/

namespace A399324.P11579704625342183398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026764 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P11579704625342183398

namespace A399324

/-- `∑[A026764(2*n)]` -/
def P11579704625342183398.Spec : Prop :=
  ∀ n, P11579704625342183398.a n = A399324 n

end A399324

/-! ## A399324.P10606792757053233501

`∑[record[A026764(n)/(-1)^n]]`
-/

namespace A399324.P10606792757053233501
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026764 n : ℚ) / ((-1) ^ n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P10606792757053233501

namespace A399324

/-- `∑[record[A026764(n)/(-1)^n]]` -/
def P10606792757053233501.Spec : Prop :=
  ∀ n, P10606792757053233501.a n = (A399324 n : ℚ)

end A399324

/-! ## A399324.P10362282171642692377

`∑{#}[n, C(n+1, #)*A000108(#)]`
-/

namespace A399324.P10362282171642692377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A000108 k

end

end A399324.P10362282171642692377

namespace A399324

/-- `∑{#}[n, C(n+1, #)*A000108(#)]` -/
def P10362282171642692377.Spec : Prop :=
  ∀ n, P10362282171642692377.a n = A399324 n

end A399324

/-! ## A399324.P9889003142169069035

`A026759(abs(n-1)+1)+a(n-1)` with `a(0)=1`
-/

namespace A399324.P9889003142169069035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026759 (|(n : ℤ) - 1| + 1).toNat + a (n - 1)

end

end A399324.P9889003142169069035

namespace A399324

/-- `A026759(abs(n-1)+1)+a(n-1)` -/
def P9889003142169069035.Spec : Prop :=
  ∀ n, P9889003142169069035.a n = A399324 n

end A399324

/-! ## A399324.P2672246295606408921

`∑[record[A026764(A026741(n)+1)]]`
-/

namespace A399324.P2672246295606408921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026764 (A026741 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P2672246295606408921

namespace A399324

/-- `∑[record[A026764(A026741(n)+1)]]` -/
def P2672246295606408921.Spec : Prop :=
  ∀ n, P2672246295606408921.a n = A399324 n

end A399324

/-! ## A399324.P10241918123748135174

`∑[record[A026764(A106617(n)+1)]]`
-/

namespace A399324.P10241918123748135174
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026764 (A106617 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P10241918123748135174

namespace A399324

/-- `∑[record[A026764(A106617(n)+1)]]` -/
def P10241918123748135174.Spec : Prop :=
  ∀ n, P10241918123748135174.a n = A399324 n

end A399324

/-! ## A399324.P12608556185801889724

`∑[A278301(n)+A039919(n+1)]`
-/

namespace A399324.P12608556185801889724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278301 n + A039919 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P12608556185801889724

namespace A399324

/-- `∑[A278301(n)+A039919(n+1)]` -/
def P12608556185801889724.Spec : Prop :=
  ∀ n, P12608556185801889724.a n = A399324 n

end A399324

/-! ## A399324.P12676785636658283123

`∑[A002212(n+1)-A000245(n)]`
-/

namespace A399324.P12676785636658283123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 (n + 1) - A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399324.P12676785636658283123

namespace A399324

/-- `∑[A002212(n+1)-A000245(n)]` -/
def P12676785636658283123.Spec : Prop :=
  ∀ n, P12676785636658283123.a n = A399324 n

end A399324

/-! ## A399324.P8016679992572144933

`A007317(n+2)-A000108(n+1)`
-/

namespace A399324.P8016679992572144933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (n + 2) - A000108 (n + 1)

end

end A399324.P8016679992572144933

namespace A399324

/-- `A007317(n+2)-A000108(n+1)` -/
def P8016679992572144933.Spec : Prop :=
  ∀ n, P8016679992572144933.a n = A399324 n

end A399324

/-! ## A399324.P13358589542674981315

`A181768(n+2)-A000108(n+1)`
-/

namespace A399324.P13358589542674981315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 (n + 2) - A000108 (n + 1)

end

end A399324.P13358589542674981315

namespace A399324

/-- `A181768(n+2)-A000108(n+1)` -/
def P13358589542674981315.Spec : Prop :=
  ∀ n, P13358589542674981315.a n = A399324 n

end A399324

/-!
# A399334: The binomial matrix of the middle binomial coefficients, square array read by ascending antidiagonals.

The programs for A399334, there is no canonical definition to state claims against.
-/

/-! ## A399334.P10068643392981957675

`or(A309367(A119040(n+4)), A398990(n))`
-/

namespace A399334.P10068643392981957675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A309367 (A119040 (n + 4)).toNat) (A398990 n)

end

end A399334.P10068643392981957675

/-! ## A399334.P13050992300123892213

`or(A377868(A247550(n)), A398990(n))`
-/

namespace A399334.P13050992300123892213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A377868 (A247550 n).toNat) (A398990 n)

end

end A399334.P13050992300123892213

/-! ## A399334.P4272274164712555189

`A398990(n)+A165878(A304206(n+1))`
-/

namespace A399334.P4272274164712555189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398990 n + A165878 (A304206 (n + 1)).toNat

end

end A399334.P4272274164712555189

/-!
# A399339: The binomial matrix of the Polya tree numbers, square array read by ascending antidiagonals.

The programs for A399339, there is no canonical definition to state claims against.
-/

/-! ## A399339.P6660451473767538352

`A399332(n)-A083893(A268199(2*n))`
-/

namespace A399339.P6660451473767538352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399332 n - A083893 (A268199 (2 * n)).toNat

end

end A399339.P6660451473767538352

/-!
# A399340: a(n) = Product_{j=0..n-1} binomial(n + j, n).

The programs for A399340, there is no canonical definition to state claims against.
-/

/-! ## A399340.P1032497921864609008

`A306789(n)/A000984(n)`
-/

namespace A399340.P1032497921864609008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A306789 n : ℚ) / (A000984 n : ℚ)

end

end A399340.P1032497921864609008

/-! ## A399340.P5749780060203480490

`A306789(n)/A063886(A005843(n))`
-/

namespace A399340.P5749780060203480490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A306789 n : ℚ) / (A063886 (A005843 n).toNat : ℚ)

end

end A399340.P5749780060203480490

/-! ## A399340.P12517922969040794761

`A007685(n)/A001142(n)*A296590(n)/A000984(n)`
-/

namespace A399340.P12517922969040794761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007685 n : ℚ) / (A001142 n : ℚ) * (A296590 n : ℚ) / (A000984 n : ℚ)

end

end A399340.P12517922969040794761

/-!
# A399341: a(n) = (n^6 + 9*n^5 + 30*n^4 + 45*n^3 + 29*n^2 + 6*n) / 8. (Row 3 of array A399342.)

The programs for A399341, the canonical program `A399341.P5948604663381644649` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399341 has offset 0).

The definition of A399341 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399341.anchor (n : ℕ) : (A399341 n : ℚ) = (n ^ 6 + 9 * n ^ 5 + 30 * n ^ 4 + 45 * n ^ 3 + 29 * n ^ 2 + 6 * n : ℚ) / 8` in `Proof.A399.A399341`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A399341.P5948604663381644649

`(n^6+9*n^5+30*n^4+45*n^3+29*n²+6*n)/8`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399341

/-- `(n^6+9*n^5+30*n^4+45*n^3+29*n²+6*n)/8` -/
def P5948604663381644649.Spec : Prop :=
  ∀ n, P5948604663381644649.a n = (A399341 n : ℚ)

end A399341

/-! ## A399341.P17857393584384036229

`∑[∑[∑[lcm(15*n^3, n)]]]`
-/

namespace A399341.P17857393584384036229
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (15 * n ^ 3) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399341.P17857393584384036229

namespace A399341

/-- `∑[∑[∑[lcm(15*n^3, n)]]]` -/
def P17857393584384036229.Spec : Prop :=
  ∀ n, (P17857393584384036229.a n : ℤ) = A399341 n

end A399341

/-! ## A399341.P17697432926639642635

`((n+1)²+n)*C(∑[n+1], 2)`
-/

namespace A399341.P17697432926639642635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + n) * Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A399341.P17697432926639642635

namespace A399341

/-- `((n+1)²+n)*C(∑[n+1], 2)` -/
def P17697432926639642635.Spec : Prop :=
  ∀ n, (P17697432926639642635.a n : ℤ) = A399341 n

end A399341

/-! ## A399341.P13002863635853534663

`lcm((n+1)²+n, C(∑[n+1], 2))`
-/

namespace A399341.P13002863635853534663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((n + 1) ^ 2 + n) (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A399341.P13002863635853534663

namespace A399341

/-- `lcm((n+1)²+n, C(∑[n+1], 2))` -/
def P13002863635853534663.Spec : Prop :=
  ∀ n, (P13002863635853534663.a n : ℤ) = A399341 n

end A399341

/-! ## A399341.P7143897278060871863

`15*∑[A024166(n)]`
-/

namespace A399341.P7143897278060871863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399341.P7143897278060871863

namespace A399341

/-- `15*∑[A024166(n)]` -/
def P7143897278060871863.Spec : Prop :=
  ∀ n, P7143897278060871863.a n = A399341 n

end A399341

/-! ## A399341.P16732295914197775720

`∑[15*∑[A000217(n)²]]`
-/

namespace A399341.P16732295914197775720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399341.P16732295914197775720

namespace A399341

/-- `∑[15*∑[A000217(n)²]]` -/
def P16732295914197775720.Spec : Prop :=
  ∀ n, P16732295914197775720.a n = A399341 n

end A399341

/-! ## A399341.P4893377974395644625

`∑[∑[∑[3*A244725(n)]]]`
-/

namespace A399341.P4893377974395644625
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A244725 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399341.P4893377974395644625

namespace A399341

/-- `∑[∑[∑[3*A244725(n)]]]` -/
def P4893377974395644625.Spec : Prop :=
  ∀ n, P4893377974395644625.a n = A399341 n

end A399341

/-! ## A399341.P3165313598039243300

`∑[A027480(n)]*A028387(n)`
-/

namespace A399341.P3165313598039243300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027480 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A028387 n

end

end A399341.P3165313598039243300

namespace A399341

/-- `∑[A027480(n)]*A028387(n)` -/
def P3165313598039243300.Spec : Prop :=
  ∀ n, P3165313598039243300.a n = A399341 n

end A399341

/-! ## A399341.P4183343741497640305

`15*∑[∑{#}[n, #^3*(n+1-#)]]`
-/

namespace A399341.P4183343741497640305
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (k ^ 3 : ℤ) * ((n + 1 : ℤ) - (k : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399341.P4183343741497640305

namespace A399341

/-- `15*∑[∑{#}[n, #^3*(n+1-#)]]` -/
def P4183343741497640305.Spec : Prop :=
  ∀ n, P4183343741497640305.a n = A399341 n

end A399341

/-! ## A399341.P14164635024967227415

`A000217(A000096(n))*A028387(n)`
-/

namespace A399341.P14164635024967227415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000096 n).toNat * A028387 n

end

end A399341.P14164635024967227415

namespace A399341

/-- `A000217(A000096(n))*A028387(n)` -/
def P14164635024967227415.Spec : Prop :=
  ∀ n, P14164635024967227415.a n = A399341 n

end A399341

/-! ## A399341.P968654291984781684

`∑[∑[A064761(∑[n])]]`
-/

namespace A399341.P968654291984781684
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064761 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399341.P968654291984781684

namespace A399341

/-- `∑[∑[A064761(∑[n])]]` -/
def P968654291984781684.Spec : Prop :=
  ∀ n, P968654291984781684.a n = A399341 n

end A399341

/-! ## A399341.P12794515194276577308

`A059270(∑[n]+n)`
-/

namespace A399341.P12794515194276577308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A399341.P12794515194276577308

namespace A399341

/-- `A059270(∑[n]+n)` -/
def P12794515194276577308.Spec : Prop :=
  ∀ n, P12794515194276577308.a n = A399341 n

end A399341

/-! ## A399341.P3005656401317913104

`3*A000330(n*(n+3)/2)`
-/

namespace A399341.P3005656401317913104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000330 (SequenceMachineLib.roundAway ((n * (n + 3) : ℚ) / 2)).toNat

end

end A399341.P3005656401317913104

namespace A399341

/-- `3*A000330(n*(n+3)/2)` -/
def P3005656401317913104.Spec : Prop :=
  ∀ n, P3005656401317913104.a n = A399341 n

end A399341

/-! ## A399341.P7364065280031857924

`A028387(n)*A161680(A253145(n))`
-/

namespace A399341.P7364065280031857924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n * A161680 (A253145 n).toNat

end

end A399341.P7364065280031857924

namespace A399341

/-- `A028387(n)*A161680(A253145(n))` -/
def P7364065280031857924.Spec : Prop :=
  ∀ n, P7364065280031857924.a n = A399341 n

end A399341

/-!
# A399342: Array read by ascending antidiagonals: A(n, k) = (1/k) * Sum_{j=0..n} A(n-j, k-1) * A(j, 1) * binomial(n+k, j+1) * binomial(n, j) for k >= 2, A(0, k) = 1, A(n, 0) = 0^n, and A(n, 1) = Sum_{j=1..n} j! * A(n-j, j).

The programs for A399342, there is no canonical definition to state claims against.
-/

/-! ## A399342.P12839014684321292049

`A399444(n)/A233543(n)`
-/

namespace A399342.P12839014684321292049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399444 n : ℚ) / (A233543 n : ℚ)

end

end A399342.P12839014684321292049

/-!
# A399343: Expansion of Product_{k>=1} (theta_3(q^k)/theta_4(q^k))^k, where theta_3() and theta_4() are the Jacobi theta functions.

The programs for A399343, there is no canonical definition to state claims against.
-/

/-! ## A399343.P11361290633234161914

`A278083(A337034(n))`
-/

namespace A399343.P11361290633234161914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278083 (A337034 n).toNat

end

end A399343.P11361290633234161914

/-! ## A399343.P16300046540030637847

`A001031(n+1)*A325781(A094981(n))`
-/

namespace A399343.P16300046540030637847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001031 (n + 1) * A325781 (A094981 n).toNat

end

end A399343.P16300046540030637847

/-!
# A399344: a(n) = A238690(A397500(n)).

The programs for A399344, there is no canonical definition to state claims against.
-/

/-! ## A399344.P8821887938080771205

`A238690(A397500(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399344.P8821887938080771205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238690 (A397500 (n + 1)).toNat

end

end A399344.P8821887938080771205

/-!
# A399346: Placid Platypus function PP(n): Minimal number of states of all 2-symbol Turing machines that print exactly n ones then halt.

The programs for A399346, there is no canonical definition to state claims against.
-/

/-! ## A399346.P1137536125501943516

`∑[char[∑{d}[3*T(n-1,k), #]]]` with `a(0)=-5, a(1)=-1`
-/

namespace A399346.P1137536125501943516
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-5, -1] fun n f3 =>
  3 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n).natAbs, d

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399346.P1137536125501943516

/-! ## A399346.P9239519987256711018

`∑[char[1+3*T(n-1,k)]]` with `a(0)=6, a(1)=0, a(2)=0, a(3)=-1, a(4)=1`
-/

namespace A399346.P9239519987256711018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6, 0, 0, -1, 1] fun n f2 =>
  1 + 3 * SequenceMachineLib.triUp f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399346.P9239519987256711018

/-! ## A399346.P17724083696376161721

`∑[char[1+3*T(n-1,k-1)]]` with `a(0)=6, a(1)=1, a(2)=0, a(3)=-1, a(4)=-3`
-/

namespace A399346.P17724083696376161721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6, 1, 0, -1, -3] fun n f2 =>
  1 + 3 * SequenceMachineLib.triUpLeft f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399346.P17724083696376161721

/-! ## A399346.P3912069908042373675

`∑[char[3*a(n-1)+1]]` with `a(0)=6, a(1)=-4, a(2)=0`
-/

namespace A399346.P3912069908042373675
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6, -4, 0] fun n f2 =>
  3 * f2 (n - 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399346.P3912069908042373675

/-!
# A399347: a(n) is the smallest size of a pairwise coprime subset of {1, ..., n} to which no further element can be added.

The programs for A399347, there is no canonical definition to state claims against.
-/

/-! ## A399347.P13683563807932217501

`A003059(2*(n+1))-A327174(A344293(3*n+1)+1)`
-/

namespace A399347.P13683563807932217501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (2 * (n + 1)) - A327174 (A344293 (3 * n + 1) + 1).toNat

end

end A399347.P13683563807932217501

/-! ## A399347.P13973828985980653349

`A357186(A210702(n+2))`
-/

namespace A399347.P13973828985980653349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357186 (A210702 (n + 2)).toNat

end

end A399347.P13973828985980653349

/-! ## A399347.P9555707768726170206

`A096693(A365697(n+4))+A049108(n+1)`
-/

namespace A399347.P9555707768726170206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096693 (A365697 (n + 4)).toNat + A049108 (n + 1)

end

end A399347.P9555707768726170206

/-!
# A399349: Array read by antidiagonals: T(n,k) is the number of independent vertex sets in the n X k torus grid graph.

The programs for A399349, there is no canonical definition to state claims against.
-/

/-! ## A399349.P6173535151459685670

`A023899(A157221(n))`
-/

namespace A399349.P6173535151459685670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023899 (A157221 n).toNat

end

end A399349.P6173535151459685670

/-! ## A399349.P11337221771188484857

`A231015(A022187(n))`
-/

namespace A399349.P11337221771188484857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231015 (A022187 n).toNat

end

end A399349.P11337221771188484857

/-! ## A399349.P15998938733788522402

`A122340(A157181(n))`
-/

namespace A399349.P15998938733788522402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122340 (A157181 n).toNat

end

end A399349.P15998938733788522402

/-! ## A399349.P3377530589480436035

`A109375(A179837(n))`
-/

namespace A399349.P3377530589480436035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109375 (A179837 n).toNat

end

end A399349.P3377530589480436035

/-! ## A399349.P14723088383708753575

`A113881(A176641(n))`
-/

namespace A399349.P14723088383708753575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A176641 n).toNat

end

end A399349.P14723088383708753575

/-!
# A399351: Number of independent vertex sets in the n X n projective plane graph.

The programs for A399351, there is no canonical definition to state claims against.
-/

/-! ## A399351.P1570267191702640717

`A399350(∑[4*(n+1)])`
-/

namespace A399351.P1570267191702640717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399350 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399351.P1570267191702640717

/-!
# A399352: Number of independent vertex sets in the n X 2 projective plane graph.

The programs for A399352, the canonical program `A399352.P14429200933316941259` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399352 has offset 0).

The definition of A399352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399352.P14429200933316941259

`ogf((1+3x+x^4-x^5)/(1-5x^2-x^4+x^6))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399352

/-- `ogf((1+3x+x^4-x^5)/(1-5x^2-x^4+x^6))` -/
def P14429200933316941259.Spec : Prop :=
  ∀ n, P14429200933316941259.a n = A399352 n

theorem P14429200933316941259.correct : P14429200933316941259.Spec := by
  intro n
  simp only [A399352]

end A399352

/-! ## A399352.P11321254222209524093

`5*a(n-2)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=15, a(4)=27, a(5)=77`
-/

namespace A399352.P11321254222209524093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 15, 27, 77] fun n a =>
  5 * a (n - 2) + a (n - 4) - a (n - 6)

end

end A399352.P11321254222209524093

namespace A399352

/-- `5*a(n-2)+a(n-4)-a(n-6)` -/
def P11321254222209524093.Spec : Prop :=
  ∀ n, P11321254222209524093.a n = A399352 n

/-- Found by the tactic `generating_function`. -/
theorem P11321254222209524093.correct : P11321254222209524093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A399352, Nat.add_sub_cancel, A399352.P11321254222209524093.a, A399352.P14429200933316941259.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A399352

/-! ## A399352.P237161235090727065

`A399103(∑[n+3])`
-/

namespace A399352.P237161235090727065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399103 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399352.P237161235090727065

namespace A399352

/-- `A399103(∑[n+3])` -/
def P237161235090727065.Spec : Prop :=
  ∀ n, P237161235090727065.a n = A399352 n

end A399352

/-! ## A399352.P2477858374303285278

`A399350(∑[n+3])`
-/

namespace A399352.P2477858374303285278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399350 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399352.P2477858374303285278

namespace A399352

/-- `A399350(∑[n+3])` -/
def P2477858374303285278.Spec : Prop :=
  ∀ n, P2477858374303285278.a n = A399352 n

end A399352

/-!
# A399353: Number of independent vertex sets in the n X 3 projective plane graph.

The programs for A399353, the canonical program `A399353.P8469045247543343980` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399353 has offset 0).

The definition of A399353 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399353.P8469045247543343980

`ogf((2+3x-9x^2+6x^3-9x^4+2x^5+9x^6-4x^7+3x^8-x^9)/(1-12x^2+3x^4+25x^6+2x^8-x^10))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399353

/-- `ogf((2+3x-9x^2+6x^3-9x^4+2x^5+9x^6-4x^7+3x^8-x^9)/(1-12x^2+3x^4+25x^6+2x^8-x^10))` -/
def P8469045247543343980.Spec : Prop :=
  ∀ n, P8469045247543343980.a n = A399353 n

theorem P8469045247543343980.correct : P8469045247543343980.Spec := by
  intro n
  simp only [A399353]

end A399353

/-! ## A399353.P1216303782252893439

`A399350(A167614(n+2))`
-/

namespace A399353.P1216303782252893439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399350 (A167614 (n + 2)).toNat

end

end A399353.P1216303782252893439

namespace A399353

/-- `A399350(A167614(n+2))` -/
def P1216303782252893439.Spec : Prop :=
  ∀ n, P1216303782252893439.a n = A399353 n

end A399353

/-!
# A399354: Number of independent vertex sets in the 3 X n Moebius strip graph.

The programs for A399354, the canonical program `A399354.P5833896430700675044` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399354 has offset 0).

The definition of A399354 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399354.P5833896430700675044

`ogf((3-12x^2-12x^3-x^4)/(1-x-8x^2-6x^3+x^4+x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399354

/-- `ogf((3-12x^2-12x^3-x^4)/(1-x-8x^2-6x^3+x^4+x^5))` -/
def P5833896430700675044.Spec : Prop :=
  ∀ n, P5833896430700675044.a n = A399354 n

theorem P5833896430700675044.correct : P5833896430700675044.Spec := by
  intro n
  simp only [A399354]

end A399354

/-! ## A399354.P8214098995072199189

`a(n-1)+8*a(n-2)+6*a(n-3)-a(n-4)-a(n-5)` with `a(0)=3, a(1)=3, a(2)=15, a(3)=45, a(4)=179`
-/

namespace A399354.P8214098995072199189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 15, 45, 179] fun n a =>
  a (n - 1) + 8 * a (n - 2) + 6 * a (n - 3) - a (n - 4) - a (n - 5)

end

end A399354.P8214098995072199189

namespace A399354

/-- `a(n-1)+8*a(n-2)+6*a(n-3)-a(n-4)-a(n-5)` -/
def P8214098995072199189.Spec : Prop :=
  ∀ n, P8214098995072199189.a n = A399354 n

/-- Found by the tactic `generating_function`. -/
theorem P8214098995072199189.correct : P8214098995072199189.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A399354, Nat.add_sub_cancel, A399354.P8214098995072199189.a, A399354.P5833896430700675044.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A399354

/-! ## A399354.P16165420157550078593

`A399103(A167614(n+2))`
-/

namespace A399354.P16165420157550078593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399103 (A167614 (n + 2)).toNat

end

end A399354.P16165420157550078593

namespace A399354

/-- `A399103(A167614(n+2))` -/
def P16165420157550078593.Spec : Prop :=
  ∀ n, P16165420157550078593.a n = A399354 n

end A399354

/-!
# A399355: Number of independent vertex sets in the 4 X n Moebius strip graph.

The programs for A399355, the canonical program `A399355.P8661528366666240690` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399355 has offset 0).

The definition of A399355 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399355.P8661528366666240690

`ogf((2+5x-20x^2-49x^3-10x^4+23x^5-4x^6-3x^7)/(1-x-20x^2-27x^3+14x^4+25x^5-4x^6-5x^7+x^8))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399355

/-- `ogf((2+5x-20x^2-49x^3-10x^4+23x^5-4x^6-3x^7)/(1-x-20x^2-27x^3+14x^4+25x^5-4x^6-5x^7+x^8))` -/
def P8661528366666240690.Spec : Prop :=
  ∀ n, P8661528366666240690.a n = A399355 n

theorem P8661528366666240690.correct : P8661528366666240690.Spec := by
  intro n
  simp only [A399355]

end A399355

/-! ## A399355.P17278100337223824848

`A399103(eq[4, col(n)])`
-/

namespace A399355.P17278100337223824848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399103 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A399355.P17278100337223824848

namespace A399355

/-- `A399103(eq[4, col(n)])` -/
def P17278100337223824848.Spec : Prop :=
  ∀ n, P17278100337223824848.a n = A399355 n

end A399355

/-!
# A399356: Number of independent vertex sets in the n X 3 Moebius strip graph.

The programs for A399356, there is no canonical definition to state claims against.
-/

/-! ## A399356.P7923111433417306381

`A332107(A097551(n))`
-/

namespace A399356.P7923111433417306381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332107 (A097551 n).toNat

end

end A399356.P7923111433417306381

/-!
# A399357: Number of independent vertex sets in the 4 X n Klein bottle grid graph.

The programs for A399357, the canonical program `A399357.P4855077862202174180` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399357 has offset 0).

The definition of A399357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399357.P4855077862202174180

`ogf((1+4x-12x^2+8x^3-x^4)/(1-3x-12x^2+4x^3+3x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399357

/-- `ogf((1+4x-12x^2+8x^3-x^4)/(1-3x-12x^2+4x^3+3x^4-x^5))` -/
def P4855077862202174180.Spec : Prop :=
  ∀ n, P4855077862202174180.a n = A399357 n

theorem P4855077862202174180.correct : P4855077862202174180.Spec := by
  intro n
  simp only [A399357]

end A399357

/-! ## A399357.P7956109331399004727

`3*a(n-1)+12*a(n-2)-4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=1, a(1)=7, a(2)=21, a(3)=151, a(4)=673`
-/

namespace A399357.P7956109331399004727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 21, 151, 673] fun n a =>
  3 * a (n - 1) + 12 * a (n - 2) - 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)

end

end A399357.P7956109331399004727

namespace A399357

/-- `3*a(n-1)+12*a(n-2)-4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P7956109331399004727.Spec : Prop :=
  ∀ n, P7956109331399004727.a n = A399357 n

/-- Found by the tactic `generating_function`. -/
theorem P7956109331399004727.correct : P7956109331399004727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A399357, Nat.add_sub_cancel, A399357.P7956109331399004727.a, A399357.P4855077862202174180.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A399357

/-!
# A399359: a(n) = 108^n * [z^n] hypergeom([1/6, 1/3], [1], z)^4.

The programs for A399359, the canonical program `A399359.P3296580441456699831` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399359 has offset 0).

The definition of A399359 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399359.P3296580441456699831

`∑{#}[n, A184423(#)*A184423(n-#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A399359

/-- `∑{#}[n, A184423(#)*A184423(n-#)]` -/
def P3296580441456699831.Spec : Prop :=
  ∀ n, P3296580441456699831.a n = A399359 n

theorem P3296580441456699831.correct : P3296580441456699831.Spec := by
  intro n
  simp only [A399359]

end A399359

/-!
# A399361: The number of 3-connected cubic planar graphs on 2n-4 vertices that can be strongly embedded on the projective plane.

The programs for A399361, there is no canonical definition to state claims against.
-/

/-! ## A399361.P3303961857923785155

`A093494(A174958(n+1))`
-/

namespace A399361.P3303961857923785155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093494 (A174958 (n + 1)).toNat

end

end A399361.P3303961857923785155

/-! ## A399361.P2832708002512542958

`A231405(A062416(n+1))`
-/

namespace A399361.P2832708002512542958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231405 (A062416 (n + 1)).toNat

end

end A399361.P2832708002512542958

/-! ## A399361.P9153246687638827542

`A342498(A282892(4*n))`
-/

namespace A399361.P9153246687638827542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342498 (A282892 (4 * n)).toNat

end

end A399361.P9153246687638827542

/-!
# A399362: The number of 3-connected cubic planar graphs on 2n-4 vertices that can be strongly embedded on the torus.

The programs for A399362, there is no canonical definition to state claims against.
-/

/-! ## A399362.P17460546279701496467

`floor(A400133(A400185(n!))/7)`
-/

namespace A399362.P17460546279701496467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A400133 (A400185 (Nat.factorial n)).toNat : ℚ) / 7⌋

end

end A399362.P17460546279701496467

/-! ## A399362.P13251569509188920833

`A392051(A006882(n))`
-/

namespace A399362.P13251569509188920833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392051 (A006882 n).toNat

end

end A399362.P13251569509188920833

/-! ## A399362.P10311123038990768566

`A348323(A172524(n+1))`
-/

namespace A399362.P10311123038990768566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348323 (A172524 (n + 1)).toNat

end

end A399362.P10311123038990768566

/-!
# A399363: The number of 3-connected cubic planar graphs on 2n-4 vertices that can be strongly embedded on the Klein bottle.

The programs for A399363, there is no canonical definition to state claims against.
-/

/-! ## A399363.P18033268730607240107

`A000109(n+4)-A000007(A188572(n))`
-/

namespace A399363.P18033268730607240107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A000007 (A188572 n).toNat

end

end A399363.P18033268730607240107

/-! ## A399363.P17974878540556944087

`A000109(n+4)-A214295(A154638(n))`
-/

namespace A399363.P17974878540556944087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A214295 (A154638 n).toNat

end

end A399363.P17974878540556944087

/-! ## A399363.P142284812307403305

`A000109(n+4)%A019565(A008549(n))`
-/

namespace A399363.P142284812307403305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000109 (n + 4)) (A019565 (A008549 n).toNat)

end

end A399363.P142284812307403305

/-! ## A399363.P8257178617065994493

`A000109(n+4)-A173861(A014946(n+1))`
-/

namespace A399363.P8257178617065994493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 4) - A173861 (A014946 (n + 1)).toNat

end

end A399363.P8257178617065994493

/-!
# A399365: Number of rooted unlabeled cacti with blocks of sizes 5 and 6, having n blocks.

The programs for A399365, there is no canonical definition to state claims against.
-/

/-! ## A399365.P648635286549482561

`A194964(A108459(n))+A056830(n)`
-/

namespace A399365.P648635286549482561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194964 (A108459 n).toNat + A056830 n

end

end A399365.P648635286549482561

/-!
# A399366: Number of unlabeled cacti with blocks of sizes 5 and 6, having n blocks.

The programs for A399366, there is no canonical definition to state claims against.
-/

/-! ## A399366.P9566801080783414244

`A065187(A173735(n)+A095117(n))`
-/

namespace A399366.P9566801080783414244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065187 (A173735 n + A095117 n).toNat

end

end A399366.P9566801080783414244

/-!
# A399367: Greedy sequence of positive integers such that all pairwise sums and all pairwise products of distinct terms are distinct.

The programs for A399367, there is no canonical definition to state claims against.
-/

/-! ## A399367.P16774025323340310963

`A003003(A399578(n))`
-/

namespace A399367.P16774025323340310963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003003 (A399578 n).toNat

end

end A399367.P16774025323340310963

/-! ## A399367.P16695985713124866978

`∑[A187200(A358836(n))]`
-/

namespace A399367.P16695985713124866978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187200 (A358836 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399367.P16695985713124866978

/-! ## A399367.P8833699699174099049

`A057561(A035298(n+1))`
-/

namespace A399367.P8833699699174099049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057561 (A035298 (n + 1)).toNat

end

end A399367.P8833699699174099049

/-! ## A399367.P14125811600927205369

`∑[A336363(A125273(n))+1]`
-/

namespace A399367.P14125811600927205369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336363 (A125273 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399367.P14125811600927205369

/-!
# A399369: Numbers k such that p^p divides k for some prime p and there exists j < k such that A376418(j) = A376418(k).

The programs for A399369, there is no canonical definition to state claims against.
-/

/-! ## A399369.P14735771887241161526

`A336488(A196668(n+1))`
-/

namespace A399369.P14735771887241161526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336488 (A196668 (n + 1)).toNat

end

end A399369.P14735771887241161526

/-!
# A399372: a(n) is the smallest prime not dividing A003415(n) [the arithmetic derivative of n], with a(0) = a(1) = 1 by convention.

The programs for A399372, the canonical program `A399372.P3051137175821070441` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399372 has offset 0).

The definition of A399372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399372.P3051137175821070441

`A020639(A327859(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A399372

/-- `A020639(A327859(n))` -/
def P3051137175821070441.Spec : Prop :=
  ∀ n, P3051137175821070441.a n = A399372 n

theorem P3051137175821070441.correct : P3051137175821070441.Spec := by
  intro n
  simp only [A399372]

end A399372

/-! ## A399372.P10956567465361941212

`∏{p}[A399376(n), #]`
-/

namespace A399372.P10956567465361941212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399376 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A399372.P10956567465361941212

namespace A399372

/-- `∏{p}[A399376(n), #]` -/
def P10956567465361941212.Spec : Prop :=
  ∀ n, (P10956567465361941212.a n : ℤ) = A399372 n

end A399372

/-! ## A399372.P8830423896890276882

`A006530(A399376(n))`
-/

namespace A399372.P8830423896890276882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A399376 n).toNat

end

end A399372.P8830423896890276882

namespace A399372

/-- `A006530(A399376(n))` -/
def P8830423896890276882.Spec : Prop :=
  ∀ n, P8830423896890276882.a n = A399372 n

end A399372

/-! ## A399372.P2698653112200133599

`gcd(A034386(n), A399376(n))`
-/

namespace A399372.P2698653112200133599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034386 n) (A399376 n)

end

end A399372.P2698653112200133599

namespace A399372

/-- `gcd(A034386(n), A399376(n))` -/
def P2698653112200133599.Spec : Prop :=
  ∀ n, (P2698653112200133599.a n : ℤ) = A399372 n

end A399372

/-! ## A399372.P15940493939480626869

`A375400(A400151(n))`
-/

namespace A399372.P15940493939480626869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375400 (A400151 n).toNat

end

end A399372.P15940493939480626869

namespace A399372

/-- `A375400(A400151(n))` -/
def P15940493939480626869.Spec : Prop :=
  ∀ n, P15940493939480626869.a n = A399372 n

end A399372

/-!
# A399374: For n >= 2, the least significant nonzero digit in primorial base representation of n' (the arithmetic derivative of n), with a(0) = a(1) = 0 by convention.

The programs for A399374, the canonical program `A399374.P18201469211712352783` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399374 has offset 0).

The definition of A399374 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276088, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A399374.P18201469211712352783

`A276088(A003415(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A399374

/-- `A276088(A003415(n))` -/
def P18201469211712352783.Spec : Prop :=
  ∀ n, P18201469211712352783.a n = A399374 n

theorem P18201469211712352783.correct : P18201469211712352783.Spec := by
  intro n
  simp only [A399374]

end A399374

/-! ## A399374.P13404332996770621843

`A067029(A327859(n))`
-/

namespace A399374.P13404332996770621843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A327859 n).toNat

end

end A399374.P13404332996770621843

namespace A399374

/-- `A067029(A327859(n))` -/
def P13404332996770621843.Spec : Prop :=
  ∀ n, P13404332996770621843.a n = A399374 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13404332996770621843.correct : P13404332996770621843.Spec := by
  sequence_tactic Tactics.offset_window_closers [A399374] [A399374.P13404332996770621843.a, A399374.P18201469211712352783.a] []

end A399374

/-! ## A399374.P3611166176539103769

`∑{e}[A399376(n), #]`
-/

namespace A399374.P3611166176539103769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399376 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A399374.P3611166176539103769

namespace A399374

/-- `∑{e}[A399376(n), #]` -/
def P3611166176539103769.Spec : Prop :=
  ∀ n, (P3611166176539103769.a n : ℤ) = A399374 n

end A399374

/-! ## A399374.P13721418589384103405

`A001222(A399376(n))`
-/

namespace A399374.P13721418589384103405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A399376 n).toNat

end

end A399374.P13721418589384103405

namespace A399374

/-- `A001222(A399376(n))` -/
def P13721418589384103405.Spec : Prop :=
  ∀ n, P13721418589384103405.a n = A399374 n

end A399374

/-! ## A399374.P16639096062984479045

`∑{d}[A399376(n), A179184(#+1)]`
-/

namespace A399374.P16639096062984479045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399376 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A179184 (d + 1)

end

end A399374.P16639096062984479045

namespace A399374

/-- `∑{d}[A399376(n), A179184(#+1)]` -/
def P16639096062984479045.Spec : Prop :=
  ∀ n, P16639096062984479045.a n = A399374 n

end A399374

/-!
# A399376: a(n) = A028233(A327859(n)).

The programs for A399376, the canonical program `A399376.P16130114159790003951` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399376 has offset 0).

The definition of A399376 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399376.P7877327986157500427

`A399372(n)^A399374(n)`
-/

namespace A399376.P7877327986157500427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399372 n : ℚ) ^ (A399374 n : ℤ)

end

end A399376.P7877327986157500427

namespace A399376

/-- `A399372(n)^A399374(n)` -/
def P7877327986157500427.Spec : Prop :=
  ∀ n, P7877327986157500427.a n = (A399376 n : ℚ)

end A399376

/-! ## A399376.P16130114159790003951

`A028233(A327859(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A399376

/-- `A028233(A327859(n))` -/
def P16130114159790003951.Spec : Prop :=
  ∀ n, P16130114159790003951.a n = A399376 n

theorem P16130114159790003951.correct : P16130114159790003951.Spec := by
  intro n
  simp only [A399376]

end A399376

/-! ## A399376.P3931398474911311032

`A323130(A327859(n)%A004806(n+1))`
-/

namespace A399376.P3931398474911311032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323130 (Int.tmod (A327859 n) (A004806 (n + 1))).toNat

end

end A399376.P3931398474911311032

namespace A399376

/-- `A323130(A327859(n)%A004806(n+1))` -/
def P3931398474911311032.Spec : Prop :=
  ∀ n, P3931398474911311032.a n = A399376 n

end A399376

/-!
# A399377: a(n) is the least prime p such that p^valuation(A327859(n),p) does not divide n, or 1 if no such p exists.

The programs for A399377, the canonical program `A399377.P9660430220150976684` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399377 has offset 0).

The definition of A399377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A399377.P9660430220150976684

`A020639(A370117(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A399377

/-- `A020639(A370117(n))` -/
def P9660430220150976684.Spec : Prop :=
  ∀ n, P9660430220150976684.a n = A399377 n

theorem P9660430220150976684.correct : P9660430220150976684.Spec := by
  intro n
  simp only [A399377]

end A399377

/-! ## A399377.P230289861405316525

`gcd(A074726(A000837(n)), A370117(n))`
-/

namespace A399377.P230289861405316525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A074726 (A000837 n).toNat) (A370117 n)

end

end A399377.P230289861405316525

namespace A399377

/-- `gcd(A074726(A000837(n)), A370117(n))` -/
def P230289861405316525.Spec : Prop :=
  ∀ n, (P230289861405316525.a n : ℤ) = A399377 n

end A399377

/-!
# A399378: Numbers k that are multiples of A399376(k), where A399376(k) = {Smallest prime not dividing k'}^{the least significant nonzero digit in primorial base representation of k'}, and k' stands for A003415(k), the arithmetic derivative of k.

The programs for A399378, there is no canonical definition to state claims against.
-/

/-! ## A399378.P5221026354117915519

`lt[A290604(n), A138455(A364103(n+2)+1)]`
-/

namespace A399378.P5221026354117915519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290604 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138455 (A364103 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399378.P5221026354117915519

/-! ## A399378.P7967601890083160933

`lt[A372933(n+1), A290604(A364103(n+2))]`
-/

namespace A399378.P7967601890083160933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290604 (A364103 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399378.P7967601890083160933

/-! ## A399378.P2227256658790568882

`lt[A026623(n+1), A138455(A364103(n+2)+1)]`
-/

namespace A399378.P2227256658790568882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026623 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138455 (A364103 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399378.P2227256658790568882

/-! ## A399378.P8996226774279681070

`lt[A238662(n+4), A026623(A364103(n+2))]`
-/

namespace A399378.P8996226774279681070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238662 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026623 (A364103 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399378.P8996226774279681070

/-! ## A399378.P9663832101677283001

`lt[A372933(n+5), A138455(A364103(n+2)+1)]`
-/

namespace A399378.P9663832101677283001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372933 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138455 (A364103 (n + 2) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A399378.P9663832101677283001

/-!
# A399380: Numbers k such that all radix primes corresponding to the nonzero digits in the primorial base expansion of k are also prime factors of the arithmetic derivative of k.

The programs for A399380, there is no canonical definition to state claims against.
-/

/-! ## A399380.P6535520945518808691

`A060112(A000069(n+1)%A002863(3*n+5))`
-/

namespace A399380.P6535520945518808691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060112 (Int.tmod (A000069 (n + 1)) (A002863 (3 * n + 5))).toNat

end

end A399380.P6535520945518808691

/-!
# A399381: a(n) is the minimum positive integer k such that k*n-1 is squarefree.

The programs for A399381, there is no canonical definition to state claims against.
-/

/-! ## A399381.P6424708625352187432

`(A399682(1+n)+1)/(n+1)`
-/

namespace A399381.P6424708625352187432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399682 (1 + n) + 1 : ℚ) / (n + 1 : ℚ)

end

end A399381.P6424708625352187432

/-! ## A399381.P2218490116739711071

`A280009(A243958(n+2))`
-/

namespace A399381.P2218490116739711071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280009 (A243958 (n + 2)).toNat

end

end A399381.P2218490116739711071

/-! ## A399381.P8616012403807650393

`A067029(∑[A105562(n+1)²])`
-/

namespace A399381.P8616012403807650393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105562 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A399381.P8616012403807650393

/-! ## A399381.P2895049869978489877

`A360963(∑[A008578(∑[n+4])]+1)`
-/

namespace A399381.P2895049869978489877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360963 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A399381.P2895049869978489877

/-! ## A399381.P7704230944095699360

`A384854(A141337(n²+1)-(n+1))`
-/

namespace A399381.P7704230944095699360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384854 (A141337 (n ^ 2 + 1) - (n + 1 : ℤ)).toNat

end

end A399381.P7704230944095699360

/-!
# A399382: a(n) is the minimum positive integer k such that k*n+1 is squarefree.

The programs for A399382, there is no canonical definition to state claims against.
-/

/-! ## A399382.P17034391300127801318

`ceil(A076986(n+1)/(n+2))`
-/

namespace A399382.P17034391300127801318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A076986 (n + 1) : ℚ) / (n + 2 : ℚ)⌉

end

end A399382.P17034391300127801318

/-! ## A399382.P18300711183386450218

`(A076986(1+n)-1)/(n+1)`
-/

namespace A399382.P18300711183386450218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076986 (1 + n) - 1 : ℚ) / (n + 1 : ℚ)

end

end A399382.P18300711183386450218

/-! ## A399382.P10660570063913851182

`A198333(A348049(n+2))`
-/

namespace A399382.P10660570063913851182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198333 (A348049 (n + 2)).toNat

end

end A399382.P10660570063913851182

/-! ## A399382.P16484070010105378822

`A342749(A351449(n+2))`
-/

namespace A399382.P16484070010105378822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342749 (A351449 (n + 2)).toNat

end

end A399382.P16484070010105378822

/-! ## A399382.P15880741245922532579

`A136691(A183102(n+2))`
-/

namespace A399382.P15880741245922532579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136691 (A183102 (n + 2)).toNat

end

end A399382.P15880741245922532579

/-!
# A399383: Triangle read by rows: T(n,k) = Sum_{i=0..n-k} binomial(n,i)*|Stirling1(n-i,k)|*k^i, for n >= 0 and 0 <= k <= n.

The programs for A399383, there is no canonical definition to state claims against.
-/

/-! ## A399383.P14296465717708549563

`A345672(A194938(n+1))`
-/

namespace A399383.P14296465717708549563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345672 (A194938 (n + 1)).toNat

end

end A399383.P14296465717708549563

/-!
# A399384: a(n) = (2*n + 1)*(n!)^2.

The programs for A399384, the canonical program `A399384.P7302958641022206687` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A399384 has offset 0).

The definition of A399384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*n!²` (program `A399384.P7302958641022206687`, by `A399384.P7302958641022206687.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A399384.P7302958641022206687

`(2*n+1)*n!²`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A399384

/-- `(2*n+1)*n!²` -/
def P7302958641022206687.Spec : Prop :=
  ∀ n, (P7302958641022206687.a n : ℤ) = A399384 n

theorem P7302958641022206687.correct : P7302958641022206687.Spec := by
  intro n
  simp only [A399384]

end A399384

/-! ## A399384.P4731634080967994339

`A007680(n)*n!`
-/

namespace A399384.P4731634080967994339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007680 n * (Nat.factorial n : ℤ)

end

end A399384.P4731634080967994339

namespace A399384

/-- `A007680(n)*n!` -/
def P4731634080967994339.Spec : Prop :=
  ∀ n, P4731634080967994339.a n = A399384 n

/-- Found by the tactic `unfold_references`. -/
theorem P4731634080967994339.correct : P4731634080967994339.Spec := by
  intro n
  simp only [A399384, Nat.add_sub_cancel, A399384.P4731634080967994339.a, A399384.P7302958641022206687.a, A007680, A007680.P14662614683744922745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A399384

/-! ## A399384.P4687149696896314502

`n!²*Δ[n²]`
-/

namespace A399384.P4687149696896314502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n ^ 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A399384.P4687149696896314502

namespace A399384

/-- `n!²*Δ[n²]` -/
def P4687149696896314502.Spec : Prop :=
  ∀ n, P4687149696896314502.a n = A399384 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4687149696896314502.correct : P4687149696896314502.Spec := by
  intro n
  simp only [A399384, Nat.add_sub_cancel, A399384.P4687149696896314502.f1, A399384.P4687149696896314502.a, A399384.P7302958641022206687.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A399384

/-! ## A399384.P2189128298190401443

`(n+1)!²-Δ[n!]²`
-/

namespace A399384.P2189128298190401443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) ^ 2 : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A399384.P2189128298190401443

namespace A399384

/-- `(n+1)!²-Δ[n!]²` -/
def P2189128298190401443.Spec : Prop :=
  ∀ n, P2189128298190401443.a n = A399384 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P2189128298190401443.correct : P2189128298190401443.Spec := by
  intro n
  simp only [A399384, Nat.add_sub_cancel, A399384.P2189128298190401443.f1, A399384.P2189128298190401443.a, A399384.P7302958641022206687.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A399384

/-! ## A399384.P3131740437023477330

`record[xor(1, n)]*n!*n!`
-/

namespace A399384.P3131740437023477330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * Nat.factorial n * Nat.factorial n

end

end A399384.P3131740437023477330

namespace A399384

/-- `record[xor(1, n)]*n!*n!` -/
def P3131740437023477330.Spec : Prop :=
  ∀ n, (P3131740437023477330.a n : ℤ) = A399384 n

end A399384

/-!
# A399385: Number of 2n+1 X 2n+1 off-diagonally symmetric alternating sign matrices.

The programs for A399385, there is no canonical definition to state claims against.
-/

/-! ## A399385.P3196363212444844481

`A000302(n)*A086719(A288910(n))`
-/

namespace A399385.P3196363212444844481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n * A086719 (A288910 n).toNat

end

end A399385.P3196363212444844481

/-!
# A399387: Number of nonisomorphic undirected graphs with loops allowed on n vertices having trivial automorphism group.

The programs for A399387, there is no canonical definition to state claims against.
-/

/-! ## A399387.P357826750876149904

`A048103(A003090(n+1))*A100736(A053251(n))`
-/

namespace A399387.P357826750876149904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (A003090 (n + 1)).toNat * A100736 (A053251 n).toNat

end

end A399387.P357826750876149904

/-! ## A399387.P18294672994660460547

`A205717(∑[n^n])`
-/

namespace A399387.P18294672994660460547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205717 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A399387.P18294672994660460547

/-!
# A399388: Number of nonisomorphic asymmetric antisymmetric binary relations on an n-element set.

The programs for A399388, there is no canonical definition to state claims against.
-/

/-! ## A399388.P12219289819271422805

`A233188(a(n-1))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A399388.P12219289819271422805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  A233188 (a (n - 1)).toNat

end

end A399388.P12219289819271422805

/-!
# A399389: G.f. A(x) satisfies: A(x) = x * ( 1 + x + ( A(x)^2 + A(x^2) ) / 2 ).

The programs for A399389, there is no canonical definition to state claims against.
-/

/-! ## A399389.P12108256900341996108

`A135660(A238014(n+1))`
-/

namespace A399389.P12108256900341996108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135660 (A238014 (n + 1)).toNat

end

end A399389.P12108256900341996108

/-!
# A399390: G.f. A(x) satisfies: A(x) = x + (3/2) * ( A(x)^2 + A(x^2) ).

The programs for A399390, there is no canonical definition to state claims against.
-/

/-! ## A399390.P5997883554170747303

`Δ[A034973(A325850(n+1)+1)]`
-/

namespace A399390.P5997883554170747303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034973 (A325850 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A399390.P5997883554170747303

/-! ## A399390.P8964867902464121396

`A096752(n)-A010054(A002724(n))`
-/

namespace A399390.P8964867902464121396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096752 n - A010054 (A002724 n).toNat

end

end A399390.P8964867902464121396

/-!
# A399392: Number of free ouroboros polycubes with 2*n cells.

The programs for A399392, there is no canonical definition to state claims against.
-/

/-! ## A399392.P9013965733920311197

`A033865(A227937(n+1))`
-/

namespace A399392.P9013965733920311197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033865 (A227937 (n + 1)).toNat

end

end A399392.P9013965733920311197

/-!
# A399393: Number of one-sided ouroboros polycubes with 2*n cells.

The programs for A399393, there is no canonical definition to state claims against.
-/

/-! ## A399393.P16764877489925770792

`A171234(1+a(n-1))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A399393.P16764877489925770792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 3] fun n a =>
  A171234 (1 + a (n - 1)).toNat

end

end A399393.P16764877489925770792

/-! ## A399393.P7534835333820426341

`A106801(A063024(n))`
-/

namespace A399393.P7534835333820426341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106801 (A063024 n).toNat

end

end A399393.P7534835333820426341

/-!
# A399394: Number of fixed ouroboros polycubes with 2*n cells.

The programs for A399394, there is no canonical definition to state claims against.
-/

/-! ## A399394.P4106395406160477165

`Δ[A328643(a(n-1))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=8`
-/

namespace A399394.P4106395406160477165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 8] fun n f1 =>
  A328643 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A399394.P4106395406160477165

/-!
# A399397: Initial terms of rows of A382747 that contain no 0's, i.e., primitive elements of full rank in the greedy convolution of length 4.

The programs for A399397, there is no canonical definition to state claims against.
-/

/-! ## A399397.P4864018247078785814

`ceil(eq[3, A382749(n+1)]/3)`
-/

namespace A399397.P4864018247078785814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 3⌉

end

end A399397.P4864018247078785814

/-! ## A399397.P10379541976711610059

`eq[3, A382749(3*(n+1))]+1`
-/

namespace A399397.P10379541976711610059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382749 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A399397.P10379541976711610059

/-! ## A399397.P17027197486457003254

`record[floor(A382747(2*n+3)/3)]`
-/

namespace A399397.P17027197486457003254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A382747 (2 * n + 3) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A399397.P17027197486457003254

/-! ## A399397.P2740723564242030216

`(eq[4, A382749(A017377(n)+1)]+1)/2`
-/

namespace A399397.P2740723564242030216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382749 (A017377 n + 1).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / 2

end

end A399397.P2740723564242030216

