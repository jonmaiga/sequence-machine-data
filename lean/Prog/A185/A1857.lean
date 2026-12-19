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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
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
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A185700: The number of periods in a reshuffling operation for compositions of n.

The programs for A185700, there is no canonical definition to state claims against.
-/

/-! ## A185700.P1439486128790120823

`A051168(comp[∑[n]])`
-/

namespace A185700.P1439486128790120823
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A185700.P1439486128790120823

/-! ## A185700.P15849611282854107873

`A185158(abs(2-n)+5)`
-/

namespace A185700.P15849611282854107873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185158 (|2 - (n : ℤ)| + 5).toNat

end

end A185700.P15849611282854107873

/-! ## A185700.P9288819213834739434

`floor(A185158(n+3)+acot(n))`
-/

namespace A185700.P9288819213834739434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A185158 (n + 3) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A185700.P9288819213834739434

/-! ## A185700.P6106919206186441388

`A053727(n+1)/∑[char[∑[n]]]`
-/

namespace A185700.P6106919206186441388
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053727 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A185700.P6106919206186441388

/-! ## A185700.P15216407257103667699

`A050186(comp[∑[n]])/∑[char[∑[n]]]`
-/

namespace A185700.P15216407257103667699
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050186 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ)

end

end A185700.P15216407257103667699

/-! ## A185700.P13719691006517374934

`A179968(n+1)/A128227(n)`
-/

namespace A185700.P13719691006517374934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A128227 n : ℚ)

end

end A185700.P13719691006517374934

/-! ## A185700.P10640839306897766239

`A179968(n+1)/A193738(n)`
-/

namespace A185700.P10640839306897766239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A193738 n : ℚ)

end

end A185700.P10640839306897766239

/-! ## A185700.P8068225879381454283

`A179968(n+1)/A002260(n+1)`
-/

namespace A185700.P8068225879381454283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A185700.P8068225879381454283

/-! ## A185700.P3444276247275900179

`A179968(n+1)/A080508(n+1)`
-/

namespace A185700.P3444276247275900179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A080508 (n + 1) : ℚ)

end

end A185700.P3444276247275900179

/-! ## A185700.P9988814308311623524

`A179968(n+1)/A080511(n+1)`
-/

namespace A185700.P9988814308311623524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A080511 (n + 1) : ℚ)

end

end A185700.P9988814308311623524

/-! ## A185700.P9712810008649207498

`A179968(n+1)/A080818(n+1)`
-/

namespace A185700.P9712810008649207498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A080818 (n + 1) : ℚ)

end

end A185700.P9712810008649207498

/-! ## A185700.P17967859476852124371

`A179968(n+1)/A081517(n+1)`
-/

namespace A185700.P17967859476852124371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A081517 (n + 1) : ℚ)

end

end A185700.P17967859476852124371

/-! ## A185700.P12712005585177421154

`A179968(n+1)/A128077(n+1)`
-/

namespace A185700.P12712005585177421154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179968 (n + 1) : ℚ) / (A128077 (n + 1) : ℚ)

end

end A185700.P12712005585177421154

/-! ## A185700.P3626665500488654520

`1/A183110(n+1)*A053727(n+1)`
-/

namespace A185700.P3626665500488654520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A183110 (n + 1) : ℚ) * (A053727 (n + 1) : ℚ)

end

end A185700.P3626665500488654520

/-!
# A185705: Characteristic function of positive numbers that are primes ending in 1.

The programs for A185705, the canonical program `A185705.P1369373421699612504` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185705 has offset 1).

The definition of A185705 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185705.P11170870804521409470

`char[p?[5*n+1]-1]`
-/

namespace A185705.P11170870804521409470
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P11170870804521409470

namespace A185705

/-- `char[p?[5*n+1]-1]` -/
def P11170870804521409470.Spec : Prop :=
  ∀ n, (P11170870804521409470.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P15125178864118851924

`∑{p}[xor(n, char[5*n]), val(#, n+1)]`
-/

namespace A185705.P15125178864118851924
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p (n + 1)

end

end A185705.P15125178864118851924

namespace A185705

/-- `∑{p}[xor(n, char[5*n]), val(#, n+1)]` -/
def P15125178864118851924.Spec : Prop :=
  ∀ n, (P15125178864118851924.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P5340887060901428757

`C(C(2, ∑{e}[n+1, #]), 2)*char[5*n]`
-/

namespace A185705.P5340887060901428757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A185705.P5340887060901428757

namespace A185705

/-- `C(C(2, ∑{e}[n+1, #]), 2)*char[5*n]` -/
def P5340887060901428757.Spec : Prop :=
  ∀ n, (P5340887060901428757.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P3634164359447450188

`C(C(2, ∑{e}[(n+1)*(n%10+1), #]), 2)`
-/

namespace A185705.P3634164359447450188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n % 10 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2

end

end A185705.P3634164359447450188

namespace A185705

/-- `C(C(2, ∑{e}[(n+1)*(n%10+1), #]), 2)` -/
def P3634164359447450188.Spec : Prop :=
  ∀ n, (P3634164359447450188.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P16331494645189066336

`char[A030430(1+n)-1]`
-/

namespace A185705.P16331494645189066336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P16331494645189066336

namespace A185705

/-- `char[A030430(1+n)-1]` -/
def P16331494645189066336.Spec : Prop :=
  ∀ n, (P16331494645189066336.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P12363540009113019624

`char[A070849(n+1)-1]`
-/

namespace A185705.P12363540009113019624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070849 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P12363540009113019624

namespace A185705

/-- `char[A070849(n+1)-1]` -/
def P12363540009113019624.Spec : Prop :=
  ∀ n, (P12363540009113019624.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P289261965644174814

`char[A045453(n+2)-1]`
-/

namespace A185705.P289261965644174814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P289261965644174814

namespace A185705

/-- `char[A045453(n+2)-1]` -/
def P289261965644174814.Spec : Prop :=
  ∀ n, (P289261965644174814.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P6210548125883776443

`char[10*A024912(n+1)]`
-/

namespace A185705.P6210548125883776443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A024912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P6210548125883776443

namespace A185705

/-- `char[10*A024912(n+1)]` -/
def P6210548125883776443.Spec : Prop :=
  ∀ n, (P6210548125883776443.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P7726703891189754678

`char[5*n]*A010051(n+1)`
-/

namespace A185705.P7726703891189754678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A010051 (n + 1)

end

end A185705.P7726703891189754678

namespace A185705

/-- `char[5*n]*A010051(n+1)` -/
def P7726703891189754678.Spec : Prop :=
  ∀ n, P7726703891189754678.a n = A185705 (n + 1)

end A185705

/-! ## A185705.P3005765149984090405

`char[eq[lcm(10, n), A000010(n+1)]]`
-/

namespace A185705.P3005765149984090405
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 10 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A185705.P3005765149984090405

namespace A185705

/-- `char[eq[lcm(10, n), A000010(n+1)]]` -/
def P3005765149984090405.Spec : Prop :=
  ∀ n, (P3005765149984090405.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P14531893153434965524

`val(gcd(5, n), A000005(n+1)+3)`
-/

namespace A185705.P14531893153434965524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.gcd 5 n) (A000005 (n + 1) + 3).toNat

end

end A185705.P14531893153434965524

namespace A185705

/-- `val(gcd(5, n), A000005(n+1)+3)` -/
def P14531893153434965524.Spec : Prop :=
  ∀ n, (P14531893153434965524.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P11778413599232674595

`char[record[A006530(10*n+11)]-1]`
-/

namespace A185705.P11778413599232674595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (10 * n + 11)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P11778413599232674595

namespace A185705

/-- `char[record[A006530(10*n+11)]-1]` -/
def P11778413599232674595.Spec : Prop :=
  ∀ n, (P11778413599232674595.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P14516433380693583340

`C(n, lcm(5, n^A001222(n+1)))`
-/

namespace A185705.P14516433380693583340
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Int.lcm 5 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A001222 (n + 1) : ℤ))))

end

end A185705.P14516433380693583340

namespace A185705

/-- `C(n, lcm(5, n^A001222(n+1)))` -/
def P14516433380693583340.Spec : Prop :=
  ∀ n, (P14516433380693583340.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P11491290429758503972

`char[A000010(A030430(n+1))]`
-/

namespace A185705.P11491290429758503972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A030430 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P11491290429758503972

namespace A185705

/-- `char[A000010(A030430(n+1))]` -/
def P11491290429758503972.Spec : Prop :=
  ∀ n, (P11491290429758503972.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P3535628091834983670

`char[A008592(A024912(n+1))]`
-/

namespace A185705.P3535628091834983670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A024912 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P3535628091834983670

namespace A185705

/-- `char[A008592(A024912(n+1))]` -/
def P3535628091834983670.Spec : Prop :=
  ∀ n, (P3535628091834983670.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P13739113865205112706

`char[A000010(A045453(n+2))]`
-/

namespace A185705.P13739113865205112706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A045453 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P13739113865205112706

namespace A185705

/-- `char[A000010(A045453(n+2))]` -/
def P13739113865205112706.Spec : Prop :=
  ∀ n, (P13739113865205112706.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P1369373421699612504

`A010051(n+1)*A079998(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A185705

/-- `A010051(n+1)*A079998(n)` -/
def P1369373421699612504.Spec : Prop :=
  ∀ n, P1369373421699612504.a n = A185705 (n + 1)

theorem P1369373421699612504.correct : P1369373421699612504.Spec := by
  intro n
  simp only [A185705, Nat.add_sub_cancel]

end A185705

/-! ## A185705.P14703355722500892654

`A061007(n+1)%A010122(n)`
-/

namespace A185705.P14703355722500892654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061007 (n + 1)) (A010122 n)

end

end A185705.P14703355722500892654

namespace A185705

/-- `A061007(n+1)%A010122(n)` -/
def P14703355722500892654.Spec : Prop :=
  ∀ n, P14703355722500892654.a n = A185705 (n + 1)

end A185705

/-! ## A185705.P12096967334940497934

`char[A008592(A126785(n+1)+1)]`
-/

namespace A185705.P12096967334940497934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A126785 (n + 1) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185705.P12096967334940497934

namespace A185705

/-- `char[A008592(A126785(n+1)+1)]` -/
def P12096967334940497934.Spec : Prop :=
  ∀ n, (P12096967334940497934.a n : ℤ) = A185705 (n + 1)

end A185705

/-! ## A185705.P13055227604193694394

`C(A000010(n+1), A109046(n))%(n+1)`
-/

namespace A185705.P13055227604193694394
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (n + 1)).toNat (A109046 n).toNat % (n + 1)

end

end A185705.P13055227604193694394

namespace A185705

/-- `C(A000010(n+1), A109046(n))%(n+1)` -/
def P13055227604193694394.Spec : Prop :=
  ∀ n, (P13055227604193694394.a n : ℤ) = A185705 (n + 1)

end A185705

/-!
# A185706: Characteristic function of positive numbers that are primes ending in 3.

The programs for A185706, the canonical program `A185706.P14095744241948126582` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185706 has offset 1).

The definition of A185706 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185706.P7611093521225627350

`char[p?[5*n-2]-1]`
-/

namespace A185706.P7611093521225627350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185706.P7611093521225627350

namespace A185706

/-- `char[p?[5*n-2]-1]` -/
def P7611093521225627350.Spec : Prop :=
  ∀ n, (P7611093521225627350.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P8359485887983259764

`(∑{e}[1+n, #]!%2*C(n+2, 4))%5`
-/

namespace A185706.P8359485887983259764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2 * Nat.choose (n + 2) 4 % 5

end

end A185706.P8359485887983259764

namespace A185706

/-- `(∑{e}[1+n, #]!%2*C(n+2, 4))%5` -/
def P8359485887983259764.Spec : Prop :=
  ∀ n, (P8359485887983259764.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P2762662095334546505

`C(C(2, ∑{e}[n+1, #]), 2)*char[5*n+2]`
-/

namespace A185706.P2762662095334546505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A185706.P2762662095334546505

namespace A185706

/-- `C(C(2, ∑{e}[n+1, #]), 2)*char[5*n+2]` -/
def P2762662095334546505.Spec : Prop :=
  ∀ n, (P2762662095334546505.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P18079839545309594053

`Δ[fp[A030431(n+1)]]`
-/

namespace A185706.P18079839545309594053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A185706.P18079839545309594053

namespace A185706

/-- `Δ[fp[A030431(n+1)]]` -/
def P18079839545309594053.Spec : Prop :=
  ∀ n, P18079839545309594053.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P6404394269179589223

`char[A030431(1+n)-1]`
-/

namespace A185706.P6404394269179589223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185706.P6404394269179589223

namespace A185706

/-- `char[A030431(1+n)-1]` -/
def P6404394269179589223.Spec : Prop :=
  ∀ n, (P6404394269179589223.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P2984984570381129658

`C(∑[n]%5, A184389(n+1))`
-/

namespace A185706.P2984984570381129658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((∑ j ∈ Finset.range (n + 1), f1 j) % 5) (A184389 (n + 1)).toNat

end

end A185706.P2984984570381129658

namespace A185706

/-- `C(∑[n]%5, A184389(n+1))` -/
def P2984984570381129658.Spec : Prop :=
  ∀ n, (P2984984570381129658.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P16199936740391613176

`A079998(2+∑{p}[n+1, C(#, n)])`
-/

namespace A185706.P16199936740391613176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079998 (2 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n)

end

end A185706.P16199936740391613176

namespace A185706

/-- `A079998(2+∑{p}[n+1, C(#, n)])` -/
def P16199936740391613176.Spec : Prop :=
  ∀ n, P16199936740391613176.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P12139465847869447248

`Δ[round(n/5)]*A010051(n+1)`
-/

namespace A185706.P12139465847869447248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A010051 (n + 1)

end

end A185706.P12139465847869447248

namespace A185706

/-- `Δ[round(n/5)]*A010051(n+1)` -/
def P12139465847869447248.Spec : Prop :=
  ∀ n, P12139465847869447248.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P11097258200297395975

`A083913(∏{d}[∑{p}[1+n, C(#, n)], #])`
-/

namespace A185706.P11097258200297395975
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083913 (∏ d ∈ Nat.divisors (f1 n), d)

end

end A185706.P11097258200297395975

namespace A185706

/-- `A083913(∏{d}[∑{p}[1+n, C(#, n)], #])` -/
def P11097258200297395975.Spec : Prop :=
  ∀ n, P11097258200297395975.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P8253678454520900386

`C((2*n)%5, A000005(n+1)²)`
-/

namespace A185706.P8253678454520900386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n % 5) (A000005 (n + 1) ^ 2).toNat

end

end A185706.P8253678454520900386

namespace A185706

/-- `C((2*n)%5, A000005(n+1)²)` -/
def P8253678454520900386.Spec : Prop :=
  ∀ n, (P8253678454520900386.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P10417178231006303653

`C((n%5)%3, A046645(n+1)+1)`
-/

namespace A185706.P10417178231006303653
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % 5 % 3) (A046645 (n + 1) + 1).toNat

end

end A185706.P10417178231006303653

namespace A185706

/-- `C((n%5)%3, A046645(n+1)+1)` -/
def P10417178231006303653.Spec : Prop :=
  ∀ n, (P10417178231006303653.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P2372918721756752617

`val((n+3)*A020639(n+1), 5*(n+1))`
-/

namespace A185706.P2372918721756752617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 3 : ℤ) * A020639 (n + 1)).toNat (5 * (n + 1))

end

end A185706.P2372918721756752617

namespace A185706

/-- `val((n+3)*A020639(n+1), 5*(n+1))` -/
def P2372918721756752617.Spec : Prop :=
  ∀ n, (P2372918721756752617.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P17544076382631767199

`val((n+3)*A000203(n+1), 5*(n+2))`
-/

namespace A185706.P17544076382631767199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 3 : ℤ) * A000203 (n + 1)).toNat (5 * (n + 2))

end

end A185706.P17544076382631767199

namespace A185706

/-- `val((n+3)*A000203(n+1), 5*(n+2))` -/
def P17544076382631767199.Spec : Prop :=
  ∀ n, (P17544076382631767199.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P13455956844745250954

`val((2*n+1)*A006530(n+1), 5*(n+1))`
-/

namespace A185706.P13455956844745250954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((2 * n + 1 : ℤ) * A006530 (n + 1)).toNat (5 * (n + 1))

end

end A185706.P13455956844745250954

namespace A185706

/-- `val((2*n+1)*A006530(n+1), 5*(n+1))` -/
def P13455956844745250954.Spec : Prop :=
  ∀ n, (P13455956844745250954.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P10363104010024085186

`val((2*n+1)*A014963(n+1), 5*(n+1))`
-/

namespace A185706.P10363104010024085186
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((2 * n + 1 : ℤ) * A014963 (n + 1)).toNat (5 * (n + 1))

end

end A185706.P10363104010024085186

namespace A185706

/-- `val((2*n+1)*A014963(n+1), 5*(n+1))` -/
def P10363104010024085186.Spec : Prop :=
  ∀ n, (P10363104010024085186.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P14598106876166870537

`char[record[A006530(xor(1, 3*n)+2*(n+1))]-1]`
-/

namespace A185706.P14598106876166870537
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.xor 1 (3 * n) + 2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185706.P14598106876166870537

namespace A185706

/-- `char[record[A006530(xor(1, 3*n)+2*(n+1))]-1]` -/
def P14598106876166870537.Spec : Prop :=
  ∀ n, (P14598106876166870537.a n : ℤ) = A185706 (n + 1)

end A185706

/-! ## A185706.P14095744241948126582

`A001878(A118136(n))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A185706

/-- `A001878(A118136(n))` -/
def P14095744241948126582.Spec : Prop :=
  ∀ n, P14095744241948126582.a n = A185706 (n + 1)

theorem P14095744241948126582.correct : P14095744241948126582.Spec := by
  intro n
  simp only [A185706, Nat.add_sub_cancel]

end A185706

/-! ## A185706.P8553077821694528095

`A118136(n)%A130782(n)`
-/

namespace A185706.P8553077821694528095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118136 n) (A130782 n)

end

end A185706.P8553077821694528095

namespace A185706

/-- `A118136(n)%A130782(n)` -/
def P8553077821694528095.Spec : Prop :=
  ∀ n, P8553077821694528095.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P3076746133801656053

`A010051(n+1)*A083913(n+1)`
-/

namespace A185706.P3076746133801656053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A083913 (n + 1)

end

end A185706.P3076746133801656053

namespace A185706

/-- `A010051(n+1)*A083913(n+1)` -/
def P3076746133801656053.Spec : Prop :=
  ∀ n, P3076746133801656053.a n = A185706 (n + 1)

end A185706

/-! ## A185706.P9643341214278664679

`A061007(n+1)*A083913(n+1)`
-/

namespace A185706.P9643341214278664679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061007 (n + 1) * A083913 (n + 1)

end

end A185706.P9643341214278664679

namespace A185706

/-- `A061007(n+1)*A083913(n+1)` -/
def P9643341214278664679.Spec : Prop :=
  ∀ n, P9643341214278664679.a n = A185706 (n + 1)

end A185706

/-!
# A185708: Characteristic function of positive numbers that are primes ending in 7.

The programs for A185708, the canonical program `A185708.P3037980791462570158` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185708 has offset 1).

The definition of A185708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185708.P8212679720863408918

`char[p?[5*n+7]-1]`
-/

namespace A185708.P8212679720863408918
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P8212679720863408918

namespace A185708

/-- `char[p?[5*n+7]-1]` -/
def P8212679720863408918.Spec : Prop :=
  ∀ n, (P8212679720863408918.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P13012103365422595447

`char[record[∑{p}[10*n+7, #]]-1]`
-/

namespace A185708.P13012103365422595447
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P13012103365422595447

namespace A185708

/-- `char[record[∑{p}[10*n+7, #]]-1]` -/
def P13012103365422595447.Spec : Prop :=
  ∀ n, (P13012103365422595447.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P17099179385832706883

`∑{e}[1+n, #]!%2*char[10*n+6]`
-/

namespace A185708.P17099179385832706883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 6

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A185708.P17099179385832706883

namespace A185708

/-- `∑{e}[1+n, #]!%2*char[10*n+6]` -/
def P17099179385832706883.Spec : Prop :=
  ∀ n, (P17099179385832706883.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P10191216929355927579

`Δ[fp[A030432(n+1)]]`
-/

namespace A185708.P10191216929355927579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A185708.P10191216929355927579

namespace A185708

/-- `Δ[fp[A030432(n+1)]]` -/
def P10191216929355927579.Spec : Prop :=
  ∀ n, P10191216929355927579.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P14489239926981470870

`Δ[fp[A045380(n+2)]]`
-/

namespace A185708.P14489239926981470870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A185708.P14489239926981470870

namespace A185708

/-- `Δ[fp[A045380(n+2)]]` -/
def P14489239926981470870.Spec : Prop :=
  ∀ n, P14489239926981470870.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P12461850750480837338

`Δ[fp[A045357(n+3)]]`
-/

namespace A185708.P12461850750480837338
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045357 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A185708.P12461850750480837338

namespace A185708

/-- `Δ[fp[A045357(n+3)]]` -/
def P12461850750480837338.Spec : Prop :=
  ∀ n, P12461850750480837338.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P10483415388378096459

`char[A030432(1+n)-1]`
-/

namespace A185708.P10483415388378096459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P10483415388378096459

namespace A185708

/-- `char[A030432(1+n)-1]` -/
def P10483415388378096459.Spec : Prop :=
  ∀ n, (P10483415388378096459.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P17196260936330073328

`char[10*n+6]*A010051(n+1)`
-/

namespace A185708.P17196260936330073328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 6

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A010051 (n + 1)

end

end A185708.P17196260936330073328

namespace A185708

/-- `char[10*n+6]*A010051(n+1)` -/
def P17196260936330073328.Spec : Prop :=
  ∀ n, P17196260936330073328.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P7894275032353725181

`round(∑{d}[n+1, val(#%10+3, 10)]/A046523(n+1))`
-/

namespace A185708.P7894275032353725181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.valuation (d % 10 + 3) 10 : ℕ) : ℚ) / (A046523 (n + 1) : ℚ))

end

end A185708.P7894275032353725181

namespace A185708

/-- `round(∑{d}[n+1, val(#%10+3, 10)]/A046523(n+1))` -/
def P7894275032353725181.Spec : Prop :=
  ∀ n, P7894275032353725181.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P943076005264295352

`and(comp[or(n, n+3)], A010051((n+1)*3^(n%2)))`
-/

namespace A185708.P943076005264295352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (A010051 ((n + 1) * 3 ^ (n % 2)))

end

end A185708.P943076005264295352

namespace A185708

/-- `and(comp[or(n, n+3)], A010051((n+1)*3^(n%2)))` -/
def P943076005264295352.Spec : Prop :=
  ∀ n, P943076005264295352.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P3037980791462570158

`and(A008496(n), A010051(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A185708

/-- `and(A008496(n), A010051(n+1))` -/
def P3037980791462570158.Spec : Prop :=
  ∀ n, P3037980791462570158.a n = A185708 (n + 1)

theorem P3037980791462570158.correct : P3037980791462570158.Spec := by
  intro n
  simp only [A185708, Nat.add_sub_cancel]

end A185708

/-! ## A185708.P18185027375406808920

`and(Δ[A102679(n)], A061397(n+1))`
-/

namespace A185708.P18185027375406808920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102679 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) (A061397 (n + 1))

end

end A185708.P18185027375406808920

namespace A185708

/-- `and(Δ[A102679(n)], A061397(n+1))` -/
def P18185027375406808920.Spec : Prop :=
  ∀ n, P18185027375406808920.a n = A185708 (n + 1)

end A185708

/-! ## A185708.P13959522812712623978

`char[record[A006530(A016873(n+1))]-1]`
-/

namespace A185708.P13959522812712623978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A016873 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P13959522812712623978

namespace A185708

/-- `char[record[A006530(A016873(n+1))]-1]` -/
def P13959522812712623978.Spec : Prop :=
  ∀ n, (P13959522812712623978.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P16167171204989546510

`char[record[A020639(A016777(n+2)+2*n)]-1]`
-/

namespace A185708.P16167171204989546510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A016777 (n + 2) + (2 * n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P16167171204989546510

namespace A185708

/-- `char[record[A020639(A016777(n+2)+2*n)]-1]` -/
def P16167171204989546510.Spec : Prop :=
  ∀ n, (P16167171204989546510.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P961740144873020055

`char[fp[A185714(n+1)]]`
-/

namespace A185708.P961740144873020055
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185714 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A185708.P961740144873020055

namespace A185708

/-- `char[fp[A185714(n+1)]]` -/
def P961740144873020055.Spec : Prop :=
  ∀ n, (P961740144873020055.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P2076224259517493689

`char[record[A014963(5*(n+1)+2)]-1]`
-/

namespace A185708.P2076224259517493689
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (5 * (n + 1) + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P2076224259517493689

namespace A185708

/-- `char[record[A014963(5*(n+1)+2)]-1]` -/
def P2076224259517493689.Spec : Prop :=
  ∀ n, (P2076224259517493689.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P12297285854001881399

`char[A002322(p?[A017353(n)])]`
-/

namespace A185708.P12297285854001881399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P12297285854001881399

namespace A185708

/-- `char[A002322(p?[A017353(n)])]` -/
def P12297285854001881399.Spec : Prop :=
  ∀ n, (P12297285854001881399.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P8687987178631177316

`char[A029578(p?[A017353(n)])]`
-/

namespace A185708.P8687987178631177316
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185708.P8687987178631177316

namespace A185708

/-- `char[A029578(p?[A017353(n)])]` -/
def P8687987178631177316.Spec : Prop :=
  ∀ n, (P8687987178631177316.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P5372586059357057377

`char[eq[A169814(n+1), A261872(n+1)]]`
-/

namespace A185708.P5372586059357057377
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169814 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261872 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A185708.P5372586059357057377

namespace A185708

/-- `char[eq[A169814(n+1), A261872(n+1)]]` -/
def P5372586059357057377.Spec : Prop :=
  ∀ n, (P5372586059357057377.a n : ℤ) = A185708 (n + 1)

end A185708

/-! ## A185708.P15369898486507024658

`∑{p}[floor(n²/5), val(#, n+1)]`
-/

namespace A185708.P15369898486507024658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.valuation p (n + 1)

end

end A185708.P15369898486507024658

namespace A185708

/-- `∑{p}[floor(n²/5), val(#, n+1)]` -/
def P15369898486507024658.Spec : Prop :=
  ∀ n, (P15369898486507024658.a n : ℤ) = A185708 (n + 1)

end A185708

/-!
# A185709: Characteristic function of positive numbers that are primes ending in 9.

The programs for A185709, the canonical program `A185709.P14054357558459930458` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185709 has offset 1).

The definition of A185709 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185709.P9446908713110075312

`char[p?[5*n-1]-1]`
-/

namespace A185709.P9446908713110075312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185709.P9446908713110075312

namespace A185709

/-- `char[p?[5*n-1]-1]` -/
def P9446908713110075312.Spec : Prop :=
  ∀ n, (P9446908713110075312.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P14054357558459930458

`C(∑[∑[2*n]%5], ∑{d}[n+1, #])`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185709

/-- `C(∑[∑[2*n]%5], ∑{d}[n+1, #])` -/
def P14054357558459930458.Spec : Prop :=
  ∀ n, (P14054357558459930458.a n : ℤ) = A185709 (n + 1)

theorem P14054357558459930458.correct : P14054357558459930458.Spec := by
  intro n
  simp only [A185709, Nat.add_sub_cancel]

end A185709

/-! ## A185709.P5127633846721309641

`C(C(2, ∑{e}[n+1, #]), 2)*char[5*n+3]`
-/

namespace A185709.P5127633846721309641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 * (if ∃ j, f2 j = n then 1 else 0)

end

end A185709.P5127633846721309641

namespace A185709

/-- `C(C(2, ∑{e}[n+1, #]), 2)*char[5*n+3]` -/
def P5127633846721309641.Spec : Prop :=
  ∀ n, (P5127633846721309641.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P2260273377121644491

`C(∑{d}[n+1, C(#%10, 9)], n%(2-∑{d}[n+1, #])+1)`
-/

namespace A185709.P2260273377121644491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), Nat.choose (d % 10) 9) (Int.tmod (n : ℤ) (2 - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)) + 1).toNat

end

end A185709.P2260273377121644491

namespace A185709

/-- `C(∑{d}[n+1, C(#%10, 9)], n%(2-∑{d}[n+1, #])+1)` -/
def P2260273377121644491.Spec : Prop :=
  ∀ n, (P2260273377121644491.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P12432831789405651919

`char[A030433(1+n)-1]`
-/

namespace A185709.P12432831789405651919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185709.P12432831789405651919

namespace A185709

/-- `char[A030433(1+n)-1]` -/
def P12432831789405651919.Spec : Prop :=
  ∀ n, (P12432831789405651919.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P8251268297906465576

`char[xor(1, A030433(n+1))]`
-/

namespace A185709.P8251268297906465576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A030433 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185709.P8251268297906465576

namespace A185709

/-- `char[xor(1, A030433(n+1))]` -/
def P8251268297906465576.Spec : Prop :=
  ∀ n, (P8251268297906465576.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P13440176121141948798

`floor(A135679(n+1)%5/4)`
-/

namespace A185709.P13440176121141948798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.tmod (A135679 (n + 1)) 5 : ℚ) / 4⌋

end

end A185709.P13440176121141948798

namespace A185709

/-- `floor(A135679(n+1)%5/4)` -/
def P13440176121141948798.Spec : Prop :=
  ∀ n, P13440176121141948798.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P10442500519213824669

`A000332(∑{p}[n+1, C(#, n)])%5`
-/

namespace A185709.P10442500519213824669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000332 (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n)) 5

end

end A185709.P10442500519213824669

namespace A185709

/-- `A000332(∑{p}[n+1, C(#, n)])%5` -/
def P10442500519213824669.Spec : Prop :=
  ∀ n, P10442500519213824669.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P778111240534175157

`C(n%10, A236295(∑{e}[n+1, #]))`
-/

namespace A185709.P778111240534175157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % 10) (A236295 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)).toNat

end

end A185709.P778111240534175157

namespace A185709

/-- `C(n%10, A236295(∑{e}[n+1, #]))` -/
def P778111240534175157.Spec : Prop :=
  ∀ n, (P778111240534175157.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P11511984193884562240

`and(∑[floor(2*n/5)], A010051(n+1))`
-/

namespace A185709.P11511984193884562240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((n : ℚ) / 5)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A010051 (n + 1))

end

end A185709.P11511984193884562240

namespace A185709

/-- `and(∑[floor(2*n/5)], A010051(n+1))` -/
def P11511984193884562240.Spec : Prop :=
  ∀ n, P11511984193884562240.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P15084167896499761345

`A001899(A118136(n))`
-/

namespace A185709.P15084167896499761345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001899 (A118136 n).toNat

end

end A185709.P15084167896499761345

namespace A185709

/-- `A001899(A118136(n))` -/
def P15084167896499761345.Spec : Prop :=
  ∀ n, P15084167896499761345.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P16829733270797830075

`char[A000010(A030433(n+1))]`
-/

namespace A185709.P16829733270797830075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A030433 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A185709.P16829733270797830075

namespace A185709

/-- `char[A000010(A030433(n+1))]` -/
def P16829733270797830075.Spec : Prop :=
  ∀ n, (P16829733270797830075.a n : ℤ) = A185709 (n + 1)

end A185709

/-! ## A185709.P3188383745239267354

`and(A010051(n+1), A011858(n))`
-/

namespace A185709.P3188383745239267354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A011858 n)

end

end A185709.P3188383745239267354

namespace A185709

/-- `and(A010051(n+1), A011858(n))` -/
def P3188383745239267354.Spec : Prop :=
  ∀ n, P3188383745239267354.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P17824536789427464447

`and(A010051(n+1), A011887(n))`
-/

namespace A185709.P17824536789427464447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A011887 n)

end

end A185709.P17824536789427464447

namespace A185709

/-- `and(A010051(n+1), A011887(n))` -/
def P17824536789427464447.Spec : Prop :=
  ∀ n, P17824536789427464447.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P10776175616534960012

`and(A010051(n+1), A011892(n))`
-/

namespace A185709.P10776175616534960012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A011892 n)

end

end A185709.P10776175616534960012

namespace A185709

/-- `and(A010051(n+1), A011892(n))` -/
def P10776175616534960012.Spec : Prop :=
  ∀ n, P10776175616534960012.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P16669167167843974983

`and(A010051(n+1), A011912(n))`
-/

namespace A185709.P16669167167843974983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A011912 n)

end

end A185709.P16669167167843974983

namespace A185709

/-- `and(A010051(n+1), A011912(n))` -/
def P16669167167843974983.Spec : Prop :=
  ∀ n, P16669167167843974983.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P9801410316717187502

`and(char[A016885(n)], A061397(n+1))`
-/

namespace A185709.P9801410316717187502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A061397 (n + 1))

end

end A185709.P9801410316717187502

namespace A185709

/-- `and(char[A016885(n)], A061397(n+1))` -/
def P9801410316717187502.Spec : Prop :=
  ∀ n, P9801410316717187502.a n = A185709 (n + 1)

end A185709

/-! ## A185709.P1482745129365719726

`A010051(n+1)*A083919(n+1)`
-/

namespace A185709.P1482745129365719726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A083919 (n + 1)

end

end A185709.P1482745129365719726

namespace A185709

/-- `A010051(n+1)*A083919(n+1)` -/
def P1482745129365719726.Spec : Prop :=
  ∀ n, P1482745129365719726.a n = A185709 (n + 1)

end A185709

/-!
# A185711: a(n) = number of primes <= n that end in 1.

The programs for A185711, the canonical program `A185711.P3530547033872570095` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185711 has offset 1).

The definition of A185711 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185711.P1350515828072810510

`∑[char[p?[5*n+1]-1]]`
-/

namespace A185711.P1350515828072810510
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P1350515828072810510

namespace A185711

/-- `∑[char[p?[5*n+1]-1]]` -/
def P1350515828072810510.Spec : Prop :=
  ∀ n, (P1350515828072810510.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P3530547033872570095

`∑[A185705(1+n)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A185711

/-- `∑[A185705(1+n)]` -/
def P3530547033872570095.Spec : Prop :=
  ∀ n, P3530547033872570095.a n = A185711 (n + 1)

theorem P3530547033872570095.correct : P3530547033872570095.Spec := by
  intro n
  simp only [A185711, Nat.add_sub_cancel]

end A185711

/-! ## A185711.P7631550454325712414

`fp[A030430(n+1)-1]`
-/

namespace A185711.P7631550454325712414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A185711.P7631550454325712414

namespace A185711

/-- `fp[A030430(n+1)-1]` -/
def P7631550454325712414.Spec : Prop :=
  ∀ n, (P7631550454325712414.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P17910363540305589497

`∑[char[A030430(1+n)-1]]`
-/

namespace A185711.P17910363540305589497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P17910363540305589497

namespace A185711

/-- `∑[char[A030430(1+n)-1]]` -/
def P17910363540305589497.Spec : Prop :=
  ∀ n, (P17910363540305589497.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P13459424469256606386

`∑[char[A070849(n+1)-1]]`
-/

namespace A185711.P13459424469256606386
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070849 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P13459424469256606386

namespace A185711

/-- `∑[char[A070849(n+1)-1]]` -/
def P13459424469256606386.Spec : Prop :=
  ∀ n, (P13459424469256606386.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P1886484429955278858

`∑[char[A045453(n+2)-1]]`
-/

namespace A185711.P1886484429955278858
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P1886484429955278858

namespace A185711

/-- `∑[char[A045453(n+2)-1]]` -/
def P1886484429955278858.Spec : Prop :=
  ∀ n, (P1886484429955278858.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P18044264177035940440

`∑[char[10*A024912(n+1)]]`
-/

namespace A185711.P18044264177035940440
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A024912 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P18044264177035940440

namespace A185711

/-- `∑[char[10*A024912(n+1)]]` -/
def P18044264177035940440.Spec : Prop :=
  ∀ n, (P18044264177035940440.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P2315701839236751154

`∑[char[5*n]*A010051(n+1)]`
-/

namespace A185711.P2315701839236751154
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P2315701839236751154

namespace A185711

/-- `∑[char[5*n]*A010051(n+1)]` -/
def P2315701839236751154.Spec : Prop :=
  ∀ n, P2315701839236751154.a n = A185711 (n + 1)

end A185711

/-! ## A185711.P3952395680200700768

`∑[char[A008592(A024912(n+1))]]`
-/

namespace A185711.P3952395680200700768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A024912 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P3952395680200700768

namespace A185711

/-- `∑[char[A008592(A024912(n+1))]]` -/
def P3952395680200700768.Spec : Prop :=
  ∀ n, (P3952395680200700768.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P12081067526650141663

`∑[char[A008592(A126785(n+1)+1)]]`
-/

namespace A185711.P12081067526650141663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A126785 (n + 1) + 1).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P12081067526650141663

namespace A185711

/-- `∑[char[A008592(A126785(n+1)+1)]]` -/
def P12081067526650141663.Spec : Prop :=
  ∀ n, (P12081067526650141663.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P11316014403258742813

`∑[char[A008592(A024894(n+1)/2)]]`
-/

namespace A185711.P11316014403258742813
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (SequenceMachineLib.roundAway ((A024894 (n + 1) : ℚ) / 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P11316014403258742813

namespace A185711

/-- `∑[char[A008592(A024894(n+1)/2)]]` -/
def P11316014403258742813.Spec : Prop :=
  ∀ n, (P11316014403258742813.a n : ℤ) = A185711 (n + 1)

end A185711

/-! ## A185711.P1810249466833584211

`∑[round(A257303(A020639(n+1))/(n+1))]`
-/

namespace A185711.P1810249466833584211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A257303 (A020639 (n + 1)).toNat : ℚ) / (n + 1 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P1810249466833584211

namespace A185711

/-- `∑[round(A257303(A020639(n+1))/(n+1))]` -/
def P1810249466833584211.Spec : Prop :=
  ∀ n, P1810249466833584211.a n = A185711 (n + 1)

end A185711

/-! ## A185711.P4092677544887574036

`A185705(n+1)+a(n-1)%A000720(n+1)` with `a(0)=0`
-/

namespace A185711.P4092677544887574036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A185705 (n + 1) + Int.tmod (a (n - 1)) (A000720 (n + 1))

end

end A185711.P4092677544887574036

namespace A185711

/-- `A185705(n+1)+a(n-1)%A000720(n+1)` -/
def P4092677544887574036.Spec : Prop :=
  ∀ n, P4092677544887574036.a n = A185711 (n + 1)

end A185711

/-! ## A185711.P14609472638371962472

`∑[char[record[A014963(10*n+11)]-1]]`
-/

namespace A185711.P14609472638371962472
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (10 * n + 11)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185711.P14609472638371962472

namespace A185711

/-- `∑[char[record[A014963(10*n+11)]-1]]` -/
def P14609472638371962472.Spec : Prop :=
  ∀ n, (P14609472638371962472.a n : ℤ) = A185711 (n + 1)

end A185711

/-!
# A185712: a(n) = number of primes <= n that end in 3.

The programs for A185712, the canonical program `A185712.P4734389963224400334` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185712 has offset 1).

The definition of A185712 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185712.P1091569313587143705

`∑[char[p?[5*n-2]-1]]`
-/

namespace A185712.P1091569313587143705
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P1091569313587143705

namespace A185712

/-- `∑[char[p?[5*n-2]-1]]` -/
def P1091569313587143705.Spec : Prop :=
  ∀ n, (P1091569313587143705.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P4734389963224400334

`∑[A185706(1+n)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A185712

/-- `∑[A185706(1+n)]` -/
def P4734389963224400334.Spec : Prop :=
  ∀ n, P4734389963224400334.a n = A185712 (n + 1)

theorem P4734389963224400334.correct : P4734389963224400334.Spec := by
  intro n
  simp only [A185712, Nat.add_sub_cancel]

end A185712

/-! ## A185712.P16631978921826757100

`fp[A030431(n+1)-1]`
-/

namespace A185712.P16631978921826757100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A185712.P16631978921826757100

namespace A185712

/-- `fp[A030431(n+1)-1]` -/
def P16631978921826757100.Spec : Prop :=
  ∀ n, (P16631978921826757100.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P17834615191731417475

`∑[char[A030431(1+n)-1]]`
-/

namespace A185712.P17834615191731417475
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P17834615191731417475

namespace A185712

/-- `∑[char[A030431(1+n)-1]]` -/
def P17834615191731417475.Spec : Prop :=
  ∀ n, (P17834615191731417475.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P6967620368596236947

`∑[char[record[A006530(3*n+2*n+3)]-1]]`
-/

namespace A185712.P6967620368596236947
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (3 * n + (2 * n + 3))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P6967620368596236947

namespace A185712

/-- `∑[char[record[A006530(3*n+2*n+3)]-1]]` -/
def P6967620368596236947.Spec : Prop :=
  ∀ n, (P6967620368596236947.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P17721484145490900978

`∑[A001878(A014973(n+1))]`
-/

namespace A185712.P17721484145490900978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001878 (A014973 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P17721484145490900978

namespace A185712

/-- `∑[A001878(A014973(n+1))]` -/
def P17721484145490900978.Spec : Prop :=
  ∀ n, P17721484145490900978.a n = A185712 (n + 1)

end A185712

/-! ## A185712.P17593612725803670598

`∑[A001878(A061397(n+1))]`
-/

namespace A185712.P17593612725803670598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001878 (A061397 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P17593612725803670598

namespace A185712

/-- `∑[A001878(A061397(n+1))]` -/
def P17593612725803670598.Spec : Prop :=
  ∀ n, P17593612725803670598.a n = A185712 (n + 1)

end A185712

/-! ## A185712.P10007697591785131165

`∑[A001878(A089026(n+1))]`
-/

namespace A185712.P10007697591785131165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001878 (A089026 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P10007697591785131165

namespace A185712

/-- `∑[A001878(A089026(n+1))]` -/
def P10007697591785131165.Spec : Prop :=
  ∀ n, P10007697591785131165.a n = A185712 (n + 1)

end A185712

/-! ## A185712.P6882311342182494548

`∑[and(A010051(n+1), A035043(n))]`
-/

namespace A185712.P6882311342182494548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A035043 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P6882311342182494548

namespace A185712

/-- `∑[and(A010051(n+1), A035043(n))]` -/
def P6882311342182494548.Spec : Prop :=
  ∀ n, P6882311342182494548.a n = A185712 (n + 1)

end A185712

/-! ## A185712.P619898077681904168

`∑[char[record[A014963(10*n+3)]-1]]`
-/

namespace A185712.P619898077681904168
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (10 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P619898077681904168

namespace A185712

/-- `∑[char[record[A014963(10*n+3)]-1]]` -/
def P619898077681904168.Spec : Prop :=
  ∀ n, (P619898077681904168.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P17170656518613713203

`∑[char[eq[A001065(n+1), (n+4)%5]]]`
-/

namespace A185712.P17170656518613713203
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 4) % 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = (f4 j : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P17170656518613713203

namespace A185712

/-- `∑[char[eq[A001065(n+1), (n+4)%5]]]` -/
def P17170656518613713203.Spec : Prop :=
  ∀ n, (P17170656518613713203.a n : ℤ) = A185712 (n + 1)

end A185712

/-! ## A185712.P12918721043338911596

`∑[((n+1)%A065186(A151800(n)+1))%(n+1)]`
-/

namespace A185712.P12918721043338911596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (n + 1 : ℤ) (A065186 (A151800 n + 1).toNat)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P12918721043338911596

namespace A185712

/-- `∑[((n+1)%A065186(A151800(n)+1))%(n+1)]` -/
def P12918721043338911596.Spec : Prop :=
  ∀ n, P12918721043338911596.a n = A185712 (n + 1)

end A185712

/-! ## A185712.P11125920873571217827

`∑[and(A010051(n+1), A018922(n))]`
-/

namespace A185712.P11125920873571217827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A018922 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185712.P11125920873571217827

namespace A185712

/-- `∑[and(A010051(n+1), A018922(n))]` -/
def P11125920873571217827.Spec : Prop :=
  ∀ n, P11125920873571217827.a n = A185712 (n + 1)

end A185712

/-!
# A185714: a(n) = number of primes <= n that end in 7.

The programs for A185714, the canonical program `A185714.P14230647716207036197` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185714 has offset 1).

The definition of A185714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185714.P7287555870313634730

`∑[char[p?[5*n+7]-1]]`
-/

namespace A185714.P7287555870313634730
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P7287555870313634730

namespace A185714

/-- `∑[char[p?[5*n+7]-1]]` -/
def P7287555870313634730.Spec : Prop :=
  ∀ n, (P7287555870313634730.a n : ℤ) = A185714 (n + 1)

end A185714

/-! ## A185714.P9323152171684020962

`∑[A185708(1+n)]`
-/

namespace A185714.P9323152171684020962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185708 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P9323152171684020962

namespace A185714

/-- `∑[A185708(1+n)]` -/
def P9323152171684020962.Spec : Prop :=
  ∀ n, P9323152171684020962.a n = A185714 (n + 1)

end A185714

/-! ## A185714.P3942565208258920943

`fp[A030432(n+1)-1]`
-/

namespace A185714.P3942565208258920943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A185714.P3942565208258920943

namespace A185714

/-- `fp[A030432(n+1)-1]` -/
def P3942565208258920943.Spec : Prop :=
  ∀ n, (P3942565208258920943.a n : ℤ) = A185714 (n + 1)

end A185714

/-! ## A185714.P4856436925048569566

`∑[char[A030432(1+n)-1]]`
-/

namespace A185714.P4856436925048569566
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P4856436925048569566

namespace A185714

/-- `∑[char[A030432(1+n)-1]]` -/
def P4856436925048569566.Spec : Prop :=
  ∀ n, (P4856436925048569566.a n : ℤ) = A185714 (n + 1)

end A185714

/-! ## A185714.P4260572125077881881

`∑[char[A338715(or(3, n))-1]]`
-/

namespace A185714.P4260572125077881881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338715 (Nat.lor 3 n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P4260572125077881881

namespace A185714

/-- `∑[char[A338715(or(3, n))-1]]` -/
def P4260572125077881881.Spec : Prop :=
  ∀ n, (P4260572125077881881.a n : ℤ) = A185714 (n + 1)

end A185714

/-! ## A185714.P1978985789533873418

`∑[∑{d}[n+1, val(#%10+3, 10)]*A010051(n+1)]`
-/

namespace A185714.P1978985789533873418
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), SequenceMachineLib.valuation (d % 10 + 3) 10 : ℕ) : ℤ) * A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P1978985789533873418

namespace A185714

/-- `∑[∑{d}[n+1, val(#%10+3, 10)]*A010051(n+1)]` -/
def P1978985789533873418.Spec : Prop :=
  ∀ n, P1978985789533873418.a n = A185714 (n + 1)

end A185714

/-! ## A185714.P2288886454259389106

`∑[and(A008496(n), A010051(n+1))]`
-/

namespace A185714.P2288886454259389106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008496 n) (A010051 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P2288886454259389106

namespace A185714

/-- `∑[and(A008496(n), A010051(n+1))]` -/
def P2288886454259389106.Spec : Prop :=
  ∀ n, P2288886454259389106.a n = A185714 (n + 1)

end A185714

/-! ## A185714.P14230647716207036197

`∑[A001877((n+1)*A151763(n+1)²)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A185714

/-- `∑[A001877((n+1)*A151763(n+1)²)]` -/
def P14230647716207036197.Spec : Prop :=
  ∀ n, P14230647716207036197.a n = A185714 (n + 1)

theorem P14230647716207036197.correct : P14230647716207036197.Spec := by
  intro n
  simp only [A185714, Nat.add_sub_cancel]

end A185714

/-! ## A185714.P1645258899235997955

`∑[A001877(C(n+1, A151763(n+1)²))]`
-/

namespace A185714.P1645258899235997955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001877 (Nat.choose (n + 1) (A151763 (n + 1) ^ 2).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185714.P1645258899235997955

namespace A185714

/-- `∑[A001877(C(n+1, A151763(n+1)²))]` -/
def P1645258899235997955.Spec : Prop :=
  ∀ n, P1645258899235997955.a n = A185714 (n + 1)

end A185714

/-! ## A185714.P9992832888472470949

`A071841(A352241(n+1))`
-/

namespace A185714.P9992832888472470949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071841 (A352241 (n + 1)).toNat

end

end A185714.P9992832888472470949

namespace A185714

/-- `A071841(A352241(n+1))` -/
def P9992832888472470949.Spec : Prop :=
  ∀ n, P9992832888472470949.a n = A185714 (n + 1)

end A185714

/-!
# A185715: a(n) = number of primes <= n that end in 9.

The programs for A185715, the canonical program `A185715.P14310917771619347887` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185715 has offset 1).

The definition of A185715 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185715.P12484725993052401246

`∑[char[p?[5*n-1]-1]]`
-/

namespace A185715.P12484725993052401246
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P12484725993052401246

namespace A185715

/-- `∑[char[p?[5*n-1]-1]]` -/
def P12484725993052401246.Spec : Prop :=
  ∀ n, (P12484725993052401246.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P6842640192348328697

`∑[char[xor(1, p?[5*n+4])]]`
-/

namespace A185715.P6842640192348328697
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P6842640192348328697

namespace A185715

/-- `∑[char[xor(1, p?[5*n+4])]]` -/
def P6842640192348328697.Spec : Prop :=
  ∀ n, (P6842640192348328697.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P14310917771619347887

`∑[A185709(1+n)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A185715

/-- `∑[A185709(1+n)]` -/
def P14310917771619347887.Spec : Prop :=
  ∀ n, P14310917771619347887.a n = A185715 (n + 1)

theorem P14310917771619347887.correct : P14310917771619347887.Spec := by
  intro n
  simp only [A185715, Nat.add_sub_cancel]

end A185715

/-! ## A185715.P10391867747963924091

`fp[A030433(n+1)-1]`
-/

namespace A185715.P10391867747963924091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A185715.P10391867747963924091

namespace A185715

/-- `fp[A030433(n+1)-1]` -/
def P10391867747963924091.Spec : Prop :=
  ∀ n, (P10391867747963924091.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P17571331725308242165

`∑[char[A085090(5*(n+1))-1]]`
-/

namespace A185715.P17571331725308242165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085090 (5 * (n + 1)) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P17571331725308242165

namespace A185715

/-- `∑[char[A085090(5*(n+1))-1]]` -/
def P17571331725308242165.Spec : Prop :=
  ∀ n, (P17571331725308242165.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P775688209231061350

`∑[char[A338715(or(3, n)+1)-1]]`
-/

namespace A185715.P775688209231061350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338715 (Nat.lor 3 n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P775688209231061350

namespace A185715

/-- `∑[char[A338715(or(3, n)+1)-1]]` -/
def P775688209231061350.Spec : Prop :=
  ∀ n, (P775688209231061350.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P12420114478635037011

`∑[and(A008080(n), A010051(n+1))]`
-/

namespace A185715.P12420114478635037011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008080 n) (A010051 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P12420114478635037011

namespace A185715

/-- `∑[and(A008080(n), A010051(n+1))]` -/
def P12420114478635037011.Spec : Prop :=
  ∀ n, P12420114478635037011.a n = A185715 (n + 1)

end A185715

/-! ## A185715.P6199245069197804376

`∑[and(A010051(n+1), A011887(n))]`
-/

namespace A185715.P6199245069197804376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010051 (n + 1)) (A011887 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P6199245069197804376

namespace A185715

/-- `∑[and(A010051(n+1), A011887(n))]` -/
def P6199245069197804376.Spec : Prop :=
  ∀ n, P6199245069197804376.a n = A185715 (n + 1)

end A185715

/-! ## A185715.P5323513502478350649

`∑[C(A061007(n+1), A251984(n+1))]`
-/

namespace A185715.P5323513502478350649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A061007 (n + 1)).toNat (A251984 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P5323513502478350649

namespace A185715

/-- `∑[C(A061007(n+1), A251984(n+1))]` -/
def P5323513502478350649.Spec : Prop :=
  ∀ n, (P5323513502478350649.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P4759248972727549761

`∑[C(n%10, A312623(A000005(n+1)))]`
-/

namespace A185715.P4759248972727549761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % 10) (A312623 (A000005 (n + 1)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P4759248972727549761

namespace A185715

/-- `∑[C(n%10, A312623(A000005(n+1)))]` -/
def P4759248972727549761.Spec : Prop :=
  ∀ n, (P4759248972727549761.a n : ℤ) = A185715 (n + 1)

end A185715

/-! ## A185715.P4753970282248414464

`∑[A122840(lcm(A064722(n+2)²%3+n, n+1)+1)]`
-/

namespace A185715.P4753970282248414464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122840 (Int.lcm (Int.tmod (A064722 (n + 2) ^ 2) 3 + (n : ℤ)) (n + 1 : ℤ) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185715.P4753970282248414464

namespace A185715

/-- `∑[A122840(lcm(A064722(n+2)²%3+n, n+1)+1)]` -/
def P4753970282248414464.Spec : Prop :=
  ∀ n, P4753970282248414464.a n = A185715 (n + 1)

end A185715

/-!
# A185717: Expansion of q^(-1) * c(q^2) * (c(q) - c(q^4)) / 9 in powers of q^2 where c() is a cubic AGM theta function.

The programs for A185717, the canonical program `A185717.P5465608127689346911` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185717 has offset 0).

The definition of A185717 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A121443, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A185717.P6162985227785712426

`A078708(2*n+1)`
-/

namespace A185717.P6162985227785712426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078708 (2 * n + 1)

end

end A185717.P6162985227785712426

namespace A185717

/-- `A078708(2*n+1)` -/
def P6162985227785712426.Spec : Prop :=
  ∀ n, P6162985227785712426.a n = A185717 n

end A185717

/-! ## A185717.P5465608127689346911

`A121443(2*n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A185717

/-- `A121443(2*n+1)` -/
def P5465608127689346911.Spec : Prop :=
  ∀ n, P5465608127689346911.a n = A185717 n

theorem P5465608127689346911.correct : P5465608127689346911.Spec := by
  intro n
  simp only [A185717]

end A185717

/-! ## A185717.P16647190637357847856

`A124449(2*n+1)`
-/

namespace A185717.P16647190637357847856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124449 (2 * n + 1)

end

end A185717.P16647190637357847856

namespace A185717

/-- `A124449(2*n+1)` -/
def P16647190637357847856.Spec : Prop :=
  ∀ n, P16647190637357847856.a n = A185717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16647190637357847856.correct : P16647190637357847856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185717] [A185717.P16647190637357847856.a, A185717.P5465608127689346911.a] [A121443, A121443.P5986038354224394648.a, A124449, A124449.P1414096876915059449.a, A010684, A010684.P11440423886746696901.a, A046897, A046897.P18358075196062207374.f1, A046897.P18358075196062207374.a, A226132, A226132.P3984057379380350820.a]

end A185717

/-! ## A185717.P314513438047689523

`A008438(n)-A321527(2*n+1)`
-/

namespace A185717.P314513438047689523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 n - A321527 (2 * n + 1)

end

end A185717.P314513438047689523

namespace A185717

/-- `A008438(n)-A321527(2*n+1)` -/
def P314513438047689523.Spec : Prop :=
  ∀ n, P314513438047689523.a n = A185717 n

end A185717

/-! ## A185717.P13194274890799331733

`A008438(n)-A328788(2*n+1)`
-/

namespace A185717.P13194274890799331733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 n - A328788 (2 * n + 1)

end

end A185717.P13194274890799331733

namespace A185717

/-- `A008438(n)-A328788(2*n+1)` -/
def P13194274890799331733.Spec : Prop :=
  ∀ n, P13194274890799331733.a n = A185717 n

end A185717

/-! ## A185717.P2297638551021093607

`A000203(2*n+1)-A321527(2*n+1)`
-/

namespace A185717.P2297638551021093607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * n + 1) - A321527 (2 * n + 1)

end

end A185717.P2297638551021093607

namespace A185717

/-- `A000203(2*n+1)-A321527(2*n+1)` -/
def P2297638551021093607.Spec : Prop :=
  ∀ n, P2297638551021093607.a n = A185717 n

end A185717

/-! ## A185717.P6795769185430049084

`A000203(2*n+1)-A328788(2*n+1)`
-/

namespace A185717.P6795769185430049084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * n + 1) - A328788 (2 * n + 1)

end

end A185717.P6795769185430049084

namespace A185717

/-- `A000203(2*n+1)-A328788(2*n+1)` -/
def P6795769185430049084.Spec : Prop :=
  ∀ n, P6795769185430049084.a n = A185717 n

end A185717

/-! ## A185717.P12605693589220020070

`A115607(2*n+1)-A321527(2*n+1)`
-/

namespace A185717.P12605693589220020070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115607 (2 * n + 1) - A321527 (2 * n + 1)

end

end A185717.P12605693589220020070

namespace A185717

/-- `A115607(2*n+1)-A321527(2*n+1)` -/
def P12605693589220020070.Spec : Prop :=
  ∀ n, P12605693589220020070.a n = A185717 n

end A185717

/-! ## A185717.P3583087746655614399

`A214361(Δ[n²])`
-/

namespace A185717.P3583087746655614399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214361 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A185717.P3583087746655614399

namespace A185717

/-- `A214361(Δ[n²])` -/
def P3583087746655614399.Spec : Prop :=
  ∀ n, P3583087746655614399.a n = A185717 n

end A185717

/-! ## A185717.P10065703851305066561

`A226132(Δ[n²])`
-/

namespace A185717.P10065703851305066561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226132 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A185717.P10065703851305066561

namespace A185717

/-- `A226132(Δ[n²])` -/
def P10065703851305066561.Spec : Prop :=
  ∀ n, P10065703851305066561.a n = A185717 n

end A185717

/-! ## A185717.P11774070347185794543

`A385138(Δ[n²])`
-/

namespace A185717.P11774070347185794543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385138 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A185717.P11774070347185794543

namespace A185717

/-- `A385138(Δ[n²])` -/
def P11774070347185794543.Spec : Prop :=
  ∀ n, P11774070347185794543.a n = A185717 n

end A185717

/-! ## A185717.P5188361937347779899

`∑{d}[2*n+1, A186101(#)]`
-/

namespace A185717.P5188361937347779899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A186101 d

end

end A185717.P5188361937347779899

namespace A185717

/-- `∑{d}[2*n+1, A186101(#)]` -/
def P5188361937347779899.Spec : Prop :=
  ∀ n, P5188361937347779899.a n = A185717 n

end A185717

/-! ## A185717.P12356525476321919023

`∑{d}[2*n+1, A255368(#)]`
-/

namespace A185717.P12356525476321919023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A255368 d

end

end A185717.P12356525476321919023

namespace A185717

/-- `∑{d}[2*n+1, A255368(#)]` -/
def P12356525476321919023.Spec : Prop :=
  ∀ n, P12356525476321919023.a n = A185717 n

end A185717

/-! ## A185717.P9135567514150984644

`∑{d}[2*n+1, A384042(#)]`
-/

namespace A185717.P9135567514150984644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A384042 d

end

end A185717.P9135567514150984644

namespace A185717

/-- `∑{d}[2*n+1, A384042(#)]` -/
def P9135567514150984644.Spec : Prop :=
  ∀ n, P9135567514150984644.a n = A185717 n

end A185717

/-! ## A185717.P10879672168386867046

`A008438(n)-A224226(2*n+1)`
-/

namespace A185717.P10879672168386867046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 n - A224226 (2 * n + 1)

end

end A185717.P10879672168386867046

namespace A185717

/-- `A008438(n)-A224226(2*n+1)` -/
def P10879672168386867046.Spec : Prop :=
  ∀ n, P10879672168386867046.a n = A185717 n

end A185717

/-! ## A185717.P10461072651220423377

`A005880(n)-A232356(2*n+1)`
-/

namespace A185717.P10461072651220423377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005880 n - A232356 (2 * n + 1)

end

end A185717.P10461072651220423377

namespace A185717

/-- `A005880(n)-A232356(2*n+1)` -/
def P10461072651220423377.Spec : Prop :=
  ∀ n, P10461072651220423377.a n = A185717 n

end A185717

/-! ## A185717.P7654887787886449810

`A326400(2*n+1)+A326399(2*n+1)`
-/

namespace A185717.P7654887787886449810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326400 (2 * n + 1) + A326399 (2 * n + 1)

end

end A185717.P7654887787886449810

namespace A185717

/-- `A326400(2*n+1)+A326399(2*n+1)` -/
def P7654887787886449810.Spec : Prop :=
  ∀ n, P7654887787886449810.a n = A185717 n

end A185717

/-! ## A185717.P13668148644070711261

`A364012(2*n+1)+A326400(2*n+1)`
-/

namespace A185717.P13668148644070711261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364012 (2 * n + 1) + A326400 (2 * n + 1)

end

end A185717.P13668148644070711261

namespace A185717

/-- `A364012(2*n+1)+A326400(2*n+1)` -/
def P13668148644070711261.Spec : Prop :=
  ∀ n, P13668148644070711261.a n = A185717 n

end A185717

/-! ## A185717.P4364664560447336472

`A364232(2*n+1)+A326400(2*n+1)`
-/

namespace A185717.P4364664560447336472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364232 (2 * n + 1) + A326400 (2 * n + 1)

end

end A185717.P4364664560447336472

namespace A185717

/-- `A364232(2*n+1)+A326400(2*n+1)` -/
def P4364664560447336472.Spec : Prop :=
  ∀ n, P4364664560447336472.a n = A185717 n

end A185717

/-! ## A185717.P10539749778514195993

`A364235(2*n+1)+A326399(2*n+1)`
-/

namespace A185717.P10539749778514195993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364235 (2 * n + 1) + A326399 (2 * n + 1)

end

end A185717.P10539749778514195993

namespace A185717

/-- `A364235(2*n+1)+A326399(2*n+1)` -/
def P10539749778514195993.Spec : Prop :=
  ∀ n, P10539749778514195993.a n = A185717 n

end A185717

/-!
# A185718: For positive n with prime decomposition n = Product_{j=1..m} (p_j^k_j) define A_n = Sum_{j=1..m} (p_j*k_j) and B_n = Sum_{j=1..m} (p_j^k_j). This sequence gives those n for which A_n and B_n are both prime and B_n = A_n + 2 (i.e., form a twin prime pair).

The programs for A185718, there is no canonical definition to state claims against.
-/

/-! ## A185718.P10236723378063360896

`∩[A179435(n+1), A191483(n+1)]`
-/

namespace A185718.P10236723378063360896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191483 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A185718.P10236723378063360896

/-! ## A185718.P7394637884935452983

`filter[A179435(n+1), A290098(#)]`
-/

namespace A185718.P7394637884935452983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179435 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A290098 (f1 j).toNat = 1) n)

end

end A185718.P7394637884935452983

/-! ## A185718.P17385114323199967728

`∩[A133466(n+1), A179435(n+1)]`
-/

namespace A185718.P17385114323199967728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A185718.P17385114323199967728

/-! ## A185718.P10325998893303301678

`∩[A003657(n+1), A179435(n+1)]`
-/

namespace A185718.P10325998893303301678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003657 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A185718.P10325998893303301678

/-! ## A185718.P12123699603690924500

`record[A302138(A179435(n+1))]`
-/

namespace A185718.P12123699603690924500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302138 (A179435 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185718.P12123699603690924500

/-!
# A185720: Square roots of discriminants of norm-Euclidean Galois cubic fields.

The programs for A185720, there is no canonical definition to state claims against.
-/

/-! ## A185720.P8732911683902089080

`A297063(comp[10*(1-n)²])`
-/

namespace A185720.P8732911683902089080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (1 - (n : ℤ)) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297063 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A185720.P8732911683902089080

/-! ## A185720.P16221901917109909752

`∩[A219361(n+1), A297063(n+1)]`
-/

namespace A185720.P16221901917109909752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219361 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297063 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A185720.P16221901917109909752

/-! ## A185720.P2314238189310448635

`A207376(A343022(n+1))`
-/

namespace A185720.P2314238189310448635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207376 (A343022 (n + 1)).toNat

end

end A185720.P2314238189310448635

/-! ## A185720.P8785705647736085177

`eq[A028920(n), A357618(n)]`
-/

namespace A185720.P8785705647736085177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357618 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A185720.P8785705647736085177

/-! ## A185720.P592802262032236918

`eq[A117970(n), A298423(n)]`
-/

namespace A185720.P592802262032236918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117970 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298423 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A185720.P592802262032236918

/-!
# A185721: Arises in the maximum number of C5's in a triangle-free graph.

The programs for A185721, the canonical program `A185721.P10812198493115536392` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185721 has offset 0).

The definition of A185721 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A185721.P10812198493115536392

`floor((n/5)^5)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185721

/-- `floor((n/5)^5)` -/
def P10812198493115536392.Spec : Prop :=
  ∀ n, P10812198493115536392.a n = A185721 n

theorem P10812198493115536392.correct : P10812198493115536392.Spec := by
  intro n
  simp only [A185721]

end A185721

/-! ## A185721.P15315420507486235925

`fp[5*root(n+1, 5)]`
-/

namespace A185721.P15315420507486235925
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  5 * (n + 1 : ℝ) ^ (1 / (5 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A185721.P15315420507486235925

namespace A185721

/-- `fp[5*root(n+1, 5)]` -/
def P15315420507486235925.Spec : Prop :=
  ∀ n, (P15315420507486235925.a n : ℤ) = A185721 n

end A185721

/-! ## A185721.P13362130989692753006

`A331912(A136417(n))-A136417(n)`
-/

namespace A185721.P13362130989692753006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331912 (A136417 n).toNat - A136417 n

end

end A185721.P13362130989692753006

namespace A185721

/-- `A331912(A136417(n))-A136417(n)` -/
def P13362130989692753006.Spec : Prop :=
  ∀ n, P13362130989692753006.a n = A185721 n

end A185721

/-! ## A185721.P6277739244475539693

`A135663(floor(A212265(n)/A003059(2*n+5))+1)`
-/

namespace A185721.P6277739244475539693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135663 (⌊(A212265 n : ℚ) / (A003059 (2 * n + 5) : ℚ)⌋ + 1).toNat

end

end A185721.P6277739244475539693

namespace A185721

/-- `A135663(floor(A212265(n)/A003059(2*n+5))+1)` -/
def P6277739244475539693.Spec : Prop :=
  ∀ n, P6277739244475539693.a n = A185721 n

end A185721

/-! ## A185721.P8216771084577192080

`∑[A108611(A005169(n))]`
-/

namespace A185721.P8216771084577192080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108611 (A005169 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185721.P8216771084577192080

namespace A185721

/-- `∑[A108611(A005169(n))]` -/
def P8216771084577192080.Spec : Prop :=
  ∀ n, P8216771084577192080.a n = A185721 n

end A185721

/-!
# A185722: Triangle read by rows: The number of m-path covers of the n-cycle C_n.

The programs for A185722, there is no canonical definition to state claims against.
-/

/-! ## A185722.P6054670546506646111

`A125127(A245300(n)+A193592(n))`
-/

namespace A185722.P6054670546506646111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125127 (A245300 n + A193592 n).toNat

end

end A185722.P6054670546506646111

/-!
# A185723: Numbers that are the sum of distinct primes with prime subscripts.

The programs for A185723, there is no canonical definition to state claims against.
-/

/-! ## A185723.P13548006705573972085

`lt[0, A271368(n+1)]+1`
-/

namespace A185723.P13548006705573972085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271368 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A185723.P13548006705573972085

/-! ## A185723.P10063896756269173384

`lt[0, A271368(A028310(n))]`
-/

namespace A185723.P10063896756269173384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271368 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A185723.P10063896756269173384

/-! ## A185723.P16552906623545517831

`A065475(lt[0, A271368(n+1)])`
-/

namespace A185723.P16552906623545517831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271368 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A185723.P16552906623545517831

/-! ## A185723.P11978581396249276959

`lt[0, A271368(A004277(n)-n)]`
-/

namespace A185723.P11978581396249276959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271368 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A185723.P11978581396249276959

/-! ## A185723.P13794973175290875636

`comp[A213356(n+1)-1]+1`
-/

namespace A185723.P13794973175290875636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213356 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A185723.P13794973175290875636

/-! ## A185723.P6497171845183846778

`comp[∪[A213356(n+1), A014417(n)]]`
-/

namespace A185723.P6497171845183846778
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213356 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014417 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A185723.P6497171845183846778

/-! ## A185723.P1326465015587161229

`eq[char[A213356(n+1)], A151933(n)]`
-/

namespace A185723.P1326465015587161229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213356 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A185723.P1326465015587161229

/-! ## A185723.P10631044688493874997

`eq[char[eq[0, A271368(n+1)]+1], A151933(n)]`
-/

namespace A185723.P10631044688493874997
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271368 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f5 j) n

end

end A185723.P10631044688493874997

/-!
# A185725: Array associated with squares, by antidiagonals.

The programs for A185725, the canonical program `A185725.P11872821372324176057` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185725 has offset 1).

The definition of A185725 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185725.P13305320554673553121

`A375510(n)+A068344(n)`
-/

namespace A185725.P13305320554673553121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375510 n + A068344 n

end

end A185725.P13305320554673553121

namespace A185725

/-- `A375510(n)+A068344(n)` -/
def P13305320554673553121.Spec : Prop :=
  ∀ n, P13305320554673553121.a n = A185725 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13305320554673553121.correct : P13305320554673553121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185725] [A185725.P13305320554673553121.a, A185725.P11872821372324176057.a] [A003983, A003983.P7727487912887196060.a, A003984, A003984.P8615453586607429040.a, A053616, A053616.P15730649175569513944.a, A068344, A068344.P56134880898199442.a, A375510, A375510.P9338399749928913470.a, A003056, A003056.P5318256527314048597.a, A036561, A036561.P15934191307956815672.a, A049581, A049581.P10108526043471454015.a, A061579, A061579.P7462537595056690109.a, A101688, A101688.P16852833126151798959.a]

end A185725

/-! ## A185725.P2360822363520672344

`A194959(1+n)+A003984(n)²`
-/

namespace A185725.P2360822363520672344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194959 (1 + n) + A003984 n ^ 2

end

end A185725.P2360822363520672344

namespace A185725

/-- `A194959(1+n)+A003984(n)²` -/
def P2360822363520672344.Spec : Prop :=
  ∀ n, P2360822363520672344.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P11872821372324176057

`A003983(n+1)+A053616(n)+A003984(n)²`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A185725

/-- `A003983(n+1)+A053616(n)+A003984(n)²` -/
def P11872821372324176057.Spec : Prop :=
  ∀ n, P11872821372324176057.a n = A185725 (n + 1)

theorem P11872821372324176057.correct : P11872821372324176057.Spec := by
  intro n
  simp only [A185725, Nat.add_sub_cancel]

end A185725

/-! ## A185725.P283182427913849951

`A375510(n)-Δ[A053616(n)]`
-/

namespace A185725.P283182427913849951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375510 n - (f1 (n + 1) - f1 n)

end

end A185725.P283182427913849951

namespace A185725

/-- `A375510(n)-Δ[A053616(n)]` -/
def P283182427913849951.Spec : Prop :=
  ∀ n, P283182427913849951.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P11841627920724113406

`A375510(A061579(n))`
-/

namespace A185725.P11841627920724113406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375510 (A061579 n).toNat

end

end A185725.P11841627920724113406

namespace A185725

/-- `A375510(A061579(n))` -/
def P11841627920724113406.Spec : Prop :=
  ∀ n, P11841627920724113406.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P12250618107723258724

`A003984(n)²+A210535(comp[∑[n]])-1`
-/

namespace A185725.P12250618107723258724
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 n ^ 2 + (A210535 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - 1)

end

end A185725.P12250618107723258724

namespace A185725

/-- `A003984(n)²+A210535(comp[∑[n]])-1` -/
def P12250618107723258724.Spec : Prop :=
  ∀ n, P12250618107723258724.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P11540708435128908127

`A068344(n)+A020703(A213922(n+1))`
-/

namespace A185725.P11540708435128908127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068344 n + A020703 (A213922 (n + 1)).toNat

end

end A185725.P11540708435128908127

namespace A185725

/-- `A068344(n)+A020703(A213922(n+1))` -/
def P11540708435128908127.Spec : Prop :=
  ∀ n, P11540708435128908127.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P3466584547383962532

`A068344(n)+A020703(A253146(n+1)+A003984(n)²)`
-/

namespace A185725.P3466584547383962532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068344 n + A020703 (A253146 (n + 1) + A003984 n ^ 2).toNat

end

end A185725.P3466584547383962532

namespace A185725

/-- `A068344(n)+A020703(A253146(n+1)+A003984(n)²)` -/
def P3466584547383962532.Spec : Prop :=
  ∀ n, P3466584547383962532.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P9916470047457849023

`A068344(n)+A020703(A051125(n+1)²+1-A210535(n+1))`
-/

namespace A185725.P9916470047457849023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068344 n + A020703 (A051125 (n + 1) ^ 2 + (1 - A210535 (n + 1))).toNat

end

end A185725.P9916470047457849023

namespace A185725

/-- `A068344(n)+A020703(A051125(n+1)²+1-A210535(n+1))` -/
def P9916470047457849023.Spec : Prop :=
  ∀ n, P9916470047457849023.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P16358918113398362188

`A143051(A214871(n+1))`
-/

namespace A185725.P16358918113398362188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143051 (A214871 (n + 1)).toNat

end

end A185725.P16358918113398362188

namespace A185725

/-- `A143051(A214871(n+1))` -/
def P16358918113398362188.Spec : Prop :=
  ∀ n, P16358918113398362188.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P14078967870693340017

`ceil(A004741(2*n+1)/2)+A003984(n)²`
-/

namespace A185725.P14078967870693340017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004741 (2 * n + 1) : ℚ) / 2⌉ + A003984 n ^ 2

end

end A185725.P14078967870693340017

namespace A185725

/-- `ceil(A004741(2*n+1)/2)+A003984(n)²` -/
def P14078967870693340017.Spec : Prop :=
  ∀ n, P14078967870693340017.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P16596925167441715067

`A060736(A064790(A213922(A064790(A060736(n+1)))))`
-/

namespace A185725.P16596925167441715067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060736 (A064790 (A213922 (A064790 (A060736 (n + 1)).toNat).toNat).toNat).toNat

end

end A185725.P16596925167441715067

namespace A185725

/-- `A060736(A064790(A213922(A064790(A060736(n+1)))))` -/
def P16596925167441715067.Spec : Prop :=
  ∀ n, P16596925167441715067.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P8269194741545436550

`A004739(2*n+1)+A003984(n)²`
-/

namespace A185725.P8269194741545436550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004739 (2 * n + 1) + A003984 n ^ 2

end

end A185725.P8269194741545436550

namespace A185725

/-- `A004739(2*n+1)+A003984(n)²` -/
def P8269194741545436550.Spec : Prop :=
  ∀ n, P8269194741545436550.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P9724915334272583518

`A053188(comp[∑[n]]+n)+A003984(n)²`
-/

namespace A185725.P9724915334272583518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053188 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) + A003984 n ^ 2

end

end A185725.P9724915334272583518

namespace A185725

/-- `A053188(comp[∑[n]]+n)+A003984(n)²` -/
def P9724915334272583518.Spec : Prop :=
  ∀ n, P9724915334272583518.a n = A185725 (n + 1)

end A185725

/-! ## A185725.P11593660196717084774

`A003983(A185869(n+1))+A003984(n)²`
-/

namespace A185725.P11593660196717084774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (A185869 (n + 1)).toNat + A003984 n ^ 2

end

end A185725.P11593660196717084774

namespace A185725

/-- `A003983(A185869(n+1))+A003984(n)²` -/
def P11593660196717084774.Spec : Prop :=
  ∀ n, P11593660196717084774.a n = A185725 (n + 1)

end A185725

/-!
# A185727: Integers of the form A145911(k)/(k+1) sorted along increasing k.

The programs for A185727, the canonical program `A185727.P6271212796240227817` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185727 has offset 0).

The definition of A185727 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A185727.P6271212796240227817

`ogf((2x+x^2+5x^3+2x^4+8x^5+x^6+7x^7+2x^8+4x^9+x^10+x^11)/(1-2x^6+x^12))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185727

/-- `ogf((2x+x^2+5x^3+2x^4+8x^5+x^6+7x^7+2x^8+4x^9+x^10+x^11)/(1-2x^6+x^12))` -/
def P6271212796240227817.Spec : Prop :=
  ∀ n, P6271212796240227817.a n = A185727 n

theorem P6271212796240227817.correct : P6271212796240227817.Spec := by
  intro n
  simp only [A185727]

end A185727

/-! ## A185727.P16343768880754420424

`lcm(floor((1+n)/2)+n, 9)/9`
-/

namespace A185727.P16343768880754420424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (⌊(1 + n : ℚ) / 2⌋ + (n : ℤ)) 9 : ℚ) / 9

end

end A185727.P16343768880754420424

namespace A185727

/-- `lcm(floor((1+n)/2)+n, 9)/9` -/
def P16343768880754420424.Spec : Prop :=
  ∀ n, P16343768880754420424.a n = (A185727 n : ℚ)

end A185727

/-! ## A185727.P1819146553106936744

`A106610(comp[1+3*n])`
-/

namespace A185727.P1819146553106936744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106610 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A185727.P1819146553106936744

namespace A185727

/-- `A106610(comp[1+3*n])` -/
def P1819146553106936744.Spec : Prop :=
  ∀ n, P1819146553106936744.a n = A185727 n

end A185727

/-! ## A185727.P11716500159915403589

`gcd(A011195(n), A014682(n))`
-/

namespace A185727.P11716500159915403589
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A011195 n) (A014682 n)

end

end A185727.P11716500159915403589

namespace A185727

/-- `gcd(A011195(n), A014682(n))` -/
def P11716500159915403589.Spec : Prop :=
  ∀ n, (P11716500159915403589.a n : ℤ) = A185727 n

end A185727

/-! ## A185727.P12632438437467128374

`A014682(n/gcd(3, A014682(n)²))`
-/

namespace A185727.P12632438437467128374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (SequenceMachineLib.roundAway ((n : ℚ) / (Int.gcd 3 (A014682 n ^ 2) : ℚ))).toNat

end

end A185727.P12632438437467128374

namespace A185727

/-- `A014682(n/gcd(3, A014682(n)²))` -/
def P12632438437467128374.Spec : Prop :=
  ∀ n, P12632438437467128374.a n = A185727 n

end A185727

/-! ## A185727.P16829302411102061236

`A051176(∑[2-xor(1, a(n-1))])` with `a(0)=0, a(1)=2`
-/

namespace A185727.P16829302411102061236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 - Int.xor 1 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A185727.P16829302411102061236

namespace A185727

/-- `A051176(∑[2-xor(1, a(n-1))])` -/
def P16829302411102061236.Spec : Prop :=
  ∀ n, P16829302411102061236.a n = A185727 n

end A185727

/-! ## A185727.P1252183660347785126

`gcd(n*n%2+ceil(n/2), A000292(n*n%2+ceil(n/2)))`
-/

namespace A185727.P1252183660347785126
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((n * (n % 2) : ℕ) : ℤ) + ⌈(n : ℚ) / 2⌉) (A000292 (((n * (n % 2) : ℕ) : ℤ) + ⌈(n : ℚ) / 2⌉).toNat)

end

end A185727.P1252183660347785126

namespace A185727

/-- `gcd(n*n%2+ceil(n/2), A000292(n*n%2+ceil(n/2)))` -/
def P1252183660347785126.Spec : Prop :=
  ∀ n, (P1252183660347785126.a n : ℤ) = A185727 n

end A185727

/-! ## A185727.P4742496785518099436

`A106619(A047233(n+1))`
-/

namespace A185727.P4742496785518099436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106619 (A047233 (n + 1)).toNat

end

end A185727.P4742496785518099436

namespace A185727

/-- `A106619(A047233(n+1))` -/
def P4742496785518099436.Spec : Prop :=
  ∀ n, P4742496785518099436.a n = A185727 n

end A185727

/-! ## A185727.P11499663336693488939

`A350034(2*(A001057(n)+n))`
-/

namespace A185727.P11499663336693488939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350034 (2 * (A001057 n + (n : ℤ))).toNat

end

end A185727.P11499663336693488939

namespace A185727

/-- `A350034(2*(A001057(n)+n))` -/
def P11499663336693488939.Spec : Prop :=
  ∀ n, P11499663336693488939.a n = A185727 n

end A185727

/-!
# A185728: Array associated with squares, by antidiagonals.

The programs for A185728, there is no canonical definition to state claims against.
-/

/-! ## A185728.P9240578338936018561

`A060734(A064788(A214870(A064788(A214871(n+1)))))`
-/

namespace A185728.P9240578338936018561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060734 (A064788 (A214870 (A064788 (A214871 (n + 1)).toNat).toNat).toNat).toNat

end

end A185728.P9240578338936018561

/-!
# A185731: Array by antidiagonals: T(n,k)=F*(k*n-n+3*k+13), where F = k*(k+1)*(k+2)*n*(n+1)*(n+2)/576.

The programs for A185731, there is no canonical definition to state claims against.
-/

/-! ## A185731.P17555543797954263921

`A185733(n+1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A185731.P17555543797954263921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A185733 (n + 1) + SequenceMachineLib.triUpLeft a n

end

end A185731.P17555543797954263921

/-!
# A185732: Accumulation array of the polygonal number array (A086270), by antidiagonals.

The programs for A185732, the canonical program `A185732.P11587150449158894074` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185732 has offset 1).

The definition of A185732 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185732.P11587150449158894074

`T(n-1,k)+A268759(comp[∑[n-1]])+A003991(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A185732

/-- `T(n-1,k)+A268759(comp[∑[n-1]])+A003991(n+1)` -/
def P11587150449158894074.Spec : Prop :=
  ∀ n, P11587150449158894074.a n = A185732 (n + 1)

theorem P11587150449158894074.correct : P11587150449158894074.Spec := by
  intro n
  simp only [A185732, Nat.add_sub_cancel]

end A185732

/-! ## A185732.P13869304590030054507

`T(n-1,k)+A134172(A049207(n))+A104633(n+1)` with `a(0)=1`
-/

namespace A185732.P13869304590030054507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A134172 (A049207 n).toNat + A104633 (n + 1))

end

end A185732.P13869304590030054507

namespace A185732

/-- `T(n-1,k)+A134172(A049207(n))+A104633(n+1)` -/
def P13869304590030054507.Spec : Prop :=
  ∀ n, P13869304590030054507.a n = A185732 (n + 1)

end A185732

/-!
# A185738: Rectangular array T(n,k) = 2^n + k - 2, by antidiagonals.

The programs for A185738, the canonical program `A185738.P9867058357219840490` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185738 has offset 1).

The definition of A185738 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(col(n)+1)+row(n)-col(n)+1-2` (program `A185738.P9867058357219840490`, by `A185738.P9867058357219840490.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A185738.P9867058357219840490

`2^(col(n)+1)+row(n)-col(n)+1-2`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185738

/-- `2^(col(n)+1)+row(n)-col(n)+1-2` -/
def P9867058357219840490.Spec : Prop :=
  ∀ n, P9867058357219840490.a n = A185738 (n + 1)

theorem P9867058357219840490.correct : P9867058357219840490.Spec := by
  intro n
  simp only [A185738, Nat.add_sub_cancel]

end A185738

/-! ## A185738.P394284117589674873

`abs(T(n-1,k-1)-T(n-1,k))+1+T(n-1,k-1)` with `a(0)=1`
-/

namespace A185738.P394284117589674873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n| + 1 + SequenceMachineLib.triUpLeft a n

end

end A185738.P394284117589674873

namespace A185738

/-- `abs(T(n-1,k-1)-T(n-1,k))+1+T(n-1,k-1)` -/
def P394284117589674873.Spec : Prop :=
  ∀ n, P394284117589674873.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P2615665159671029510

`T(n-1,k)+T(n-1,k-1)*T(1, T(n-1,k))+1` with `a(0)=1, a(1)=2`
-/

namespace A185738.P2615665159671029510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + 1

end

end A185738.P2615665159671029510

namespace A185738

/-- `T(n-1,k)+T(n-1,k-1)*T(1, T(n-1,k))+1` -/
def P2615665159671029510.Spec : Prop :=
  ∀ n, (P2615665159671029510.a n : ℤ) = A185738 (n + 1)

end A185738

/-! ## A185738.P4372485126332471784

`2^(col(n)+1)-(col(n)+1)+row(n)`
-/

namespace A185738.P4372485126332471784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triCol n + 1) : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + (SequenceMachineLib.triRow n : ℤ)

end

end A185738.P4372485126332471784

namespace A185738

/-- `2^(col(n)+1)-(col(n)+1)+row(n)` -/
def P4372485126332471784.Spec : Prop :=
  ∀ n, P4372485126332471784.a n = A185738 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4372485126332471784.correct : P4372485126332471784.Spec := by
  intro n
  simp only [A185738, Nat.add_sub_cancel, A185738.P4372485126332471784.a, A185738.P9867058357219840490.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A185738

/-! ## A185738.P12817117262017316850

`A000325(col(n)+1)+row(n)`
-/

namespace A185738.P12817117262017316850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (SequenceMachineLib.triCol n + 1) + (SequenceMachineLib.triRow n : ℤ)

end

end A185738.P12817117262017316850

namespace A185738

/-- `A000325(col(n)+1)+row(n)` -/
def P12817117262017316850.Spec : Prop :=
  ∀ n, P12817117262017316850.a n = A185738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12817117262017316850.correct : P12817117262017316850.Spec := by
  intro n
  simp only [A185738, Nat.add_sub_cancel, A185738.P12817117262017316850.a, A185738.P9867058357219840490.a, A000325, A000325.P17729744711211405807.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A185738

/-! ## A185738.P14189444722905300499

`A000295(col(n)+1)+row(n)+1`
-/

namespace A185738.P14189444722905300499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 (SequenceMachineLib.triCol n + 1) + (SequenceMachineLib.triRow n + 1 : ℤ)

end

end A185738.P14189444722905300499

namespace A185738

/-- `A000295(col(n)+1)+row(n)+1` -/
def P14189444722905300499.Spec : Prop :=
  ∀ n, P14189444722905300499.a n = A185738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14189444722905300499.correct : P14189444722905300499.Spec := by
  intro n
  simp only [A185738, Nat.add_sub_cancel, A185738.P14189444722905300499.a, A185738.P9867058357219840490.a, A000295, A000295.P9955939544913215267.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A185738

/-! ## A185738.P17577800189153037198

`A000225(col(n)+1)+row(n)-col(n)`
-/

namespace A185738.P17577800189153037198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (SequenceMachineLib.triCol n + 1) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A185738.P17577800189153037198

namespace A185738

/-- `A000225(col(n)+1)+row(n)-col(n)` -/
def P17577800189153037198.Spec : Prop :=
  ∀ n, P17577800189153037198.a n = A185738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17577800189153037198.correct : P17577800189153037198.Spec := by
  intro n
  simp only [A185738, Nat.add_sub_cancel, A185738.P17577800189153037198.a, A185738.P9867058357219840490.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A185738

/-! ## A185738.P5339397896700539405

`A004736(n+1)+2*(A059268(n)-1)`
-/

namespace A185738.P5339397896700539405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + 2 * (A059268 n - 1)

end

end A185738.P5339397896700539405

namespace A185738

/-- `A004736(n+1)+2*(A059268(n)-1)` -/
def P5339397896700539405.Spec : Prop :=
  ∀ n, P5339397896700539405.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P7117715559796832709

`A003056(n)+A000325(A002262(n)+1)`
-/

namespace A185738.P7117715559796832709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + A000325 (A002262 n + 1).toNat

end

end A185738.P7117715559796832709

namespace A185738

/-- `A003056(n)+A000325(A002262(n)+1)` -/
def P7117715559796832709.Spec : Prop :=
  ∀ n, P7117715559796832709.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P1988820426674367262

`A025581(n)+A000225(A002260(n+1))`
-/

namespace A185738.P1988820426674367262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + A000225 (A002260 (n + 1)).toNat

end

end A185738.P1988820426674367262

namespace A185738

/-- `A025581(n)+A000225(A002260(n+1))` -/
def P1988820426674367262.Spec : Prop :=
  ∀ n, P1988820426674367262.a n = A185738 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1988820426674367262.correct : P1988820426674367262.Spec := by
  sequence_tactic Tactics.window7_closers_references [A185738] [A185738.P1988820426674367262.a, A185738.P9867058357219840490.a] [A000225, A000225.P6535533121115206393.a, A002260, A002260.P9170571874073898642.a, A025581, A025581.P16112744757063613497.a]

end A185738

/-! ## A185738.P15074844204551547782

`A025581(n)+A000225(A002262(n)+1)`
-/

namespace A185738.P15074844204551547782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + A000225 (A002262 n + 1).toNat

end

end A185738.P15074844204551547782

namespace A185738

/-- `A025581(n)+A000225(A002262(n)+1)` -/
def P15074844204551547782.Spec : Prop :=
  ∀ n, P15074844204551547782.a n = A185738 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15074844204551547782.correct : P15074844204551547782.Spec := by
  sequence_tactic Tactics.window7_closers_references [A185738] [A185738.P15074844204551547782.a, A185738.P9867058357219840490.a] [A000225, A000225.P6535533121115206393.a, A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a]

end A185738

/-! ## A185738.P13251538679238526603

`A052955(2*A002262(n))+A025581(n)`
-/

namespace A185738.P13251538679238526603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * A002262 n).toNat + A025581 n

end

end A185738.P13251538679238526603

namespace A185738

/-- `A052955(2*A002262(n))+A025581(n)` -/
def P13251538679238526603.Spec : Prop :=
  ∀ n, P13251538679238526603.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P17833257274851982574

`A004736(n+1)+A000918(A002260(n+1))`
-/

namespace A185738.P17833257274851982574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + A000918 (A002260 (n + 1)).toNat

end

end A185738.P17833257274851982574

namespace A185738

/-- `A004736(n+1)+A000918(A002260(n+1))` -/
def P17833257274851982574.Spec : Prop :=
  ∀ n, P17833257274851982574.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P8901386337394844238

`A004736(n+1)+A059268(A014132(n+1))-2`
-/

namespace A185738.P8901386337394844238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + (A059268 (A014132 (n + 1)).toNat - 2)

end

end A185738.P8901386337394844238

namespace A185738

/-- `A004736(n+1)+A059268(A014132(n+1))-2` -/
def P8901386337394844238.Spec : Prop :=
  ∀ n, P8901386337394844238.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P10134425278847876685

`A002260(A038722(n+1))+A000918(A002260(n+1))`
-/

namespace A185738.P10134425278847876685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (n + 1)).toNat + A000918 (A002260 (n + 1)).toNat

end

end A185738.P10134425278847876685

namespace A185738

/-- `A002260(A038722(n+1))+A000918(A002260(n+1))` -/
def P10134425278847876685.Spec : Prop :=
  ∀ n, P10134425278847876685.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P12546667229318899352

`A000079(A002260(n+1))+A003056(n)-A002260(n+1)`
-/

namespace A185738.P12546667229318899352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002260 (n + 1)).toNat + (A003056 n - A002260 (n + 1))

end

end A185738.P12546667229318899352

namespace A185738

/-- `A000079(A002260(n+1))+A003056(n)-A002260(n+1)` -/
def P12546667229318899352.Spec : Prop :=
  ∀ n, P12546667229318899352.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P4500089983840749526

`A002024(n+1)+A000225(A002260(n+1))-A002260(n+1)`
-/

namespace A185738.P4500089983840749526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) + (A000225 (A002260 (n + 1)).toNat - A002260 (n + 1))

end

end A185738.P4500089983840749526

namespace A185738

/-- `A002024(n+1)+A000225(A002260(n+1))-A002260(n+1)` -/
def P4500089983840749526.Spec : Prop :=
  ∀ n, P4500089983840749526.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P8788820569991530923

`A025581(n)+∑{d}[A059268(n), #]`
-/

namespace A185738.P8788820569991530923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ)

end

end A185738.P8788820569991530923

namespace A185738

/-- `A025581(n)+∑{d}[A059268(n), #]` -/
def P8788820569991530923.Spec : Prop :=
  ∀ n, P8788820569991530923.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P18103664722618840963

`A025581(n)+∑{d}[A123519(n)/A085478(n), #]`
-/

namespace A185738.P18103664722618840963
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123519 n : ℚ) / (A085478 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + ((∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d : ℕ) : ℤ)

end

end A185738.P18103664722618840963

namespace A185738

/-- `A025581(n)+∑{d}[A123519(n)/A085478(n), #]` -/
def P18103664722618840963.Spec : Prop :=
  ∀ n, P18103664722618840963.a n = A185738 (n + 1)

end A185738

/-! ## A185738.P2674005794149500118

`A004736(n+1)+A000203(A059268(n))-1`
-/

namespace A185738.P2674005794149500118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + (A000203 (A059268 n).toNat - 1)

end

end A185738.P2674005794149500118

namespace A185738

/-- `A004736(n+1)+A000203(A059268(n))-1` -/
def P2674005794149500118.Spec : Prop :=
  ∀ n, P2674005794149500118.a n = A185738 (n + 1)

end A185738

/-!
# A185740: Weight array of A185738, by antidiagonals.

The programs for A185740, the canonical program `A185740.P16449816303873469913` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185740 has offset 1).

The definition of A185740 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185740.P5258659912582685052

`Δ[abs(T(n-1,k))]^col(n)` with `a(0)=2`
-/

namespace A185740.P5258659912582685052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ SequenceMachineLib.triCol n

end

end A185740.P5258659912582685052

namespace A185740

/-- `Δ[abs(T(n-1,k))]^col(n)` -/
def P5258659912582685052.Spec : Prop :=
  ∀ n, P5258659912582685052.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P6132339732831336165

`Δ[2*row(n)]^col(n)`
-/

namespace A185740.P6132339732831336165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ SequenceMachineLib.triCol n

end

end A185740.P6132339732831336165

namespace A185740

/-- `Δ[2*row(n)]^col(n)` -/
def P6132339732831336165.Spec : Prop :=
  ∀ n, P6132339732831336165.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P18018890858737168987

`lcm(2, Δ[row(n)])^col(n)`
-/

namespace A185740.P18018890858737168987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ SequenceMachineLib.triCol n

end

end A185740.P18018890858737168987

namespace A185740

/-- `lcm(2, Δ[row(n)])^col(n)` -/
def P18018890858737168987.Spec : Prop :=
  ∀ n, (P18018890858737168987.a n : ℤ) = A185740 (n + 1)

end A185740

/-! ## A185740.P16447575338229944853

`(2*char[∑[n+2]])^col(n)`
-/

namespace A185740.P16447575338229944853
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (if ∃ j, f1 j = n then 1 else 0)) ^ SequenceMachineLib.triCol n

end

end A185740.P16447575338229944853

namespace A185740

/-- `(2*char[∑[n+2]])^col(n)` -/
def P16447575338229944853.Spec : Prop :=
  ∀ n, (P16447575338229944853.a n : ℤ) = A185740 (n + 1)

end A185740

/-! ## A185740.P13245380467556096080

`and(2*T(n-1,k-1)+T(n-1,k), T(n-2,k-1)-1)` with `a(0)=1`
-/

namespace A185740.P13245380467556096080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp2Left a n - 1)

end

end A185740.P13245380467556096080

namespace A185740

/-- `and(2*T(n-1,k-1)+T(n-1,k), T(n-2,k-1)-1)` -/
def P13245380467556096080.Spec : Prop :=
  ∀ n, P13245380467556096080.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P3189295801275460586

`C(2, col(n+1)+1)^row(n)`
-/

namespace A185740.P3189295801275460586
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (SequenceMachineLib.triCol (n + 1) + 1) ^ SequenceMachineLib.triRow n

end

end A185740.P3189295801275460586

namespace A185740

/-- `C(2, col(n+1)+1)^row(n)` -/
def P3189295801275460586.Spec : Prop :=
  ∀ n, (P3189295801275460586.a n : ℤ) = A185740 (n + 1)

end A185740

/-! ## A185740.P15739335295494547749

`T(n-1,k)*T(n-2,k)+2*(T(n-1,k-1)-T(n,k-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A185740.P15739335295494547749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triUp a n * SequenceMachineLib.triUp2 a n + 2 * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n)

end

end A185740.P15739335295494547749

namespace A185740

/-- `T(n-1,k)*T(n-2,k)+2*(T(n-1,k-1)-T(n,k-1))` -/
def P15739335295494547749.Spec : Prop :=
  ∀ n, P15739335295494547749.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P6000859067024488043

`T(n-1,k)*T(n-2,k)-2*(T(n,k-1)-T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A185740.P6000859067024488043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triUp a n * SequenceMachineLib.triUp2 a n - 2 * (SequenceMachineLib.triLeft a n - SequenceMachineLib.triUpLeft a n)

end

end A185740.P6000859067024488043

namespace A185740

/-- `T(n-1,k)*T(n-2,k)-2*(T(n,k-1)-T(n-1,k-1))` -/
def P6000859067024488043.Spec : Prop :=
  ∀ n, P6000859067024488043.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P9360069097686034355

`(1-T(n-1,k-1))*T(n-1,k)+2*(T(n-1,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A185740.P9360069097686034355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp a n + 2 * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A185740.P9360069097686034355

namespace A185740

/-- `(1-T(n-1,k-1))*T(n-1,k)+2*(T(n-1,k-1)-T(n-2,k-1))` -/
def P9360069097686034355.Spec : Prop :=
  ∀ n, P9360069097686034355.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P5632132784295331787

`(1-T(n-1,k-1))*T(n-1,k)-2*(T(n-2,k-1)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A185740.P5632132784295331787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp a n - 2 * (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUpLeft a n)

end

end A185740.P5632132784295331787

namespace A185740

/-- `(1-T(n-1,k-1))*T(n-1,k)-2*(T(n-2,k-1)-T(n-1,k-1))` -/
def P5632132784295331787.Spec : Prop :=
  ∀ n, P5632132784295331787.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P37620557426497148

`A131572(A185911(n+1))`
-/

namespace A185740.P37620557426497148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 (A185911 (n + 1)).toNat

end

end A185740.P37620557426497148

namespace A185740

/-- `A131572(A185911(n+1))` -/
def P37620557426497148.Spec : Prop :=
  ∀ n, P37620557426497148.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P16449816303873469913

`A130123(n)+A073424(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A185740

/-- `A130123(n)+A073424(n)` -/
def P16449816303873469913.Spec : Prop :=
  ∀ n, P16449816303873469913.a n = A185740 (n + 1)

theorem P16449816303873469913.correct : P16449816303873469913.Spec := by
  intro n
  simp only [A185740, Nat.add_sub_cancel]

end A185740

/-! ## A185740.P10203839943443459186

`A008949(n)*A103451(n)`
-/

namespace A185740.P10203839943443459186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008949 n * A103451 n

end

end A185740.P10203839943443459186

namespace A185740

/-- `A008949(n)*A103451(n)` -/
def P10203839943443459186.Spec : Prop :=
  ∀ n, P10203839943443459186.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P13474915669122419582

`A013609(n)*A103451(n)`
-/

namespace A185740.P13474915669122419582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n * A103451 n

end

end A185740.P13474915669122419582

namespace A185740

/-- `A013609(n)*A103451(n)` -/
def P13474915669122419582.Spec : Prop :=
  ∀ n, P13474915669122419582.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P639184520359918442

`A059268(n)*A103451(n)`
-/

namespace A185740.P639184520359918442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A103451 n

end

end A185740.P639184520359918442

namespace A185740

/-- `A059268(n)*A103451(n)` -/
def P639184520359918442.Spec : Prop :=
  ∀ n, P639184520359918442.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P10033619928156191821

`A097750(n)*A103451(n)`
-/

namespace A185740.P10033619928156191821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097750 n * A103451 n

end

end A185740.P10033619928156191821

namespace A185740

/-- `A097750(n)*A103451(n)` -/
def P10033619928156191821.Spec : Prop :=
  ∀ n, P10033619928156191821.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P5636875152457312980

`A103451(n)*A123519(n)`
-/

namespace A185740.P5636875152457312980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A123519 n

end

end A185740.P5636875152457312980

namespace A185740

/-- `A103451(n)*A123519(n)` -/
def P5636875152457312980.Spec : Prop :=
  ∀ n, P5636875152457312980.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P2369447945802516779

`A103451(n)*A132110(n)`
-/

namespace A185740.P2369447945802516779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A132110 n

end

end A185740.P2369447945802516779

namespace A185740

/-- `A103451(n)*A132110(n)` -/
def P2369447945802516779.Spec : Prop :=
  ∀ n, P2369447945802516779.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P9280518767293293080

`A103451(n)*A141539(n)`
-/

namespace A185740.P9280518767293293080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A141539 n

end

end A185740.P9280518767293293080

namespace A185740

/-- `A103451(n)*A141539(n)` -/
def P9280518767293293080.Spec : Prop :=
  ∀ n, P9280518767293293080.a n = A185740 (n + 1)

end A185740

/-! ## A185740.P15082379217084896020

`A103451(n)*A166555(n)`
-/

namespace A185740.P15082379217084896020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A166555 n

end

end A185740.P15082379217084896020

namespace A185740

/-- `A103451(n)*A166555(n)` -/
def P15082379217084896020.Spec : Prop :=
  ∀ n, P15082379217084896020.a n = A185740 (n + 1)

end A185740

/-!
# A185741: Number of (n+1)X(n+1) binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185741, there is no canonical definition to state claims against.
-/

/-! ## A185741.P8052196234954956016

`A185750(∑[4*n]+1)`
-/

namespace A185741.P8052196234954956016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185741.P8052196234954956016

/-! ## A185741.P13942420993886440424

`record[A077606(n+1)*A185750(n+1)]`
-/

namespace A185741.P13942420993886440424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A185750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185741.P13942420993886440424

/-!
# A185742: Number of (n+1) X 2 binary arrays with every 2 X 2 subblock trace equal to some horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185742, the canonical program `A185742.P5537263854461325821` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185742 has offset 1).

The definition of A185742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 226 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185742.P18004330173891172757

`ogf((24x-32x^2+48x^3)/(1-3x+x^2+2x^3-8x^4))`
-/

namespace A185742.P18004330173891172757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24, -32, 48] [1, -3, 1, 2, -8] n

end

end A185742.P18004330173891172757

namespace A185742

/-- `ogf((24x-32x^2+48x^3)/(1-3x+x^2+2x^3-8x^4))` -/
def P18004330173891172757.Spec : Prop :=
  ∀ n, P18004330173891172757.a n = A185742 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18004330173891172757.correct : P18004330173891172757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185742, Nat.add_sub_cancel, A185742.P18004330173891172757.a, A185742.P5537263854461325821.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A185742

/-! ## A185742.P5537263854461325821

`3*a(n-1)-a(n-2)-2*a(n-3)+8*a(n-4)` with `a(0)=0, a(1)=24, a(2)=40, a(3)=144`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185742

/-- `3*a(n-1)-a(n-2)-2*a(n-3)+8*a(n-4)` -/
def P5537263854461325821.Spec : Prop :=
  ∀ n, P5537263854461325821.a n = A185742 (n + 1)

theorem P5537263854461325821.correct : P5537263854461325821.Spec := by
  intro n
  simp only [A185742, Nat.add_sub_cancel]

end A185742

/-! ## A185742.P14166379602775040644

`A185750(∑[n]+1)`
-/

namespace A185742.P14166379602775040644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185742.P14166379602775040644

namespace A185742

/-- `A185750(∑[n]+1)` -/
def P14166379602775040644.Spec : Prop :=
  ∀ n, P14166379602775040644.a n = A185742 (n + 1)

end A185742

/-! ## A185742.P17629213444544233904

`record[gcd(A185750(n+1), A291556(n))]`
-/

namespace A185742.P17629213444544233904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185750 (n + 1)) (A291556 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185742.P17629213444544233904

namespace A185742

/-- `record[gcd(A185750(n+1), A291556(n))]` -/
def P17629213444544233904.Spec : Prop :=
  ∀ n, (P17629213444544233904.a n : ℤ) = A185742 (n + 1)

end A185742

/-! ## A185742.P9799484162498033342

`record[(2-A185722(n+1))*A185750(n+1)]`
-/

namespace A185742.P9799484162498033342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A185722 (n + 1)) * A185750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185742.P9799484162498033342

namespace A185742

/-- `record[(2-A185722(n+1))*A185750(n+1)]` -/
def P9799484162498033342.Spec : Prop :=
  ∀ n, P9799484162498033342.a n = A185742 (n + 1)

end A185742

/-!
# A185743: Number of (n+1)X3 binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185743, there is no canonical definition to state claims against.
-/

/-! ## A185743.P13622682096280312487

`A185750(∑[n+1]+2)`
-/

namespace A185743.P13622682096280312487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A185743.P13622682096280312487

/-! ## A185743.P12280755141203922823

`record[gcd(A185750(n+2), A291556(n))]`
-/

namespace A185743.P12280755141203922823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185750 (n + 2)) (A291556 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185743.P12280755141203922823

/-! ## A185743.P11298383880275430587

`record[root(A185750(n+2), A185722(n+1))]`
-/

namespace A185743.P11298383880275430587
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A185750 (n + 2) : ℝ) ^ (1 / (A185722 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185743.P11298383880275430587

/-! ## A185743.P873868961500477742

`record[A185750(abs(A201163(n)))]`
-/

namespace A185743.P873868961500477742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185743.P873868961500477742

/-! ## A185743.P3234508645234324931

`record[A129186(n+1)*A185750(n+2)]`
-/

namespace A185743.P3234508645234324931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129186 (n + 1) * A185750 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185743.P3234508645234324931

/-!
# A185744: Number of (n+1)X4 binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185744, there is no canonical definition to state claims against.
-/

/-! ## A185744.P16957343132893708364

`A185750(∑[n+2]+4)`
-/

namespace A185744.P16957343132893708364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A185744.P16957343132893708364

/-!
# A185745: Number of (n+1) X 5 binary arrays with every 2 X 2 subblock trace equal to some horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185745, there is no canonical definition to state claims against.
-/

/-! ## A185745.P11016480979581730547

`A185750(A374004(n+1))`
-/

namespace A185745.P11016480979581730547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A374004 (n + 1)).toNat

end

end A185745.P11016480979581730547

/-! ## A185745.P16042688768849890160

`A185750(A141214(n+1))`
-/

namespace A185745.P16042688768849890160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A141214 (n + 1)).toNat

end

end A185745.P16042688768849890160

/-!
# A185746: Number of (n+1)X6 binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185746, there is no canonical definition to state claims against.
-/

/-! ## A185746.P1878057621594373944

`A185750(A374005(n+1))`
-/

namespace A185746.P1878057621594373944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A374005 (n + 1)).toNat

end

end A185746.P1878057621594373944

/-!
# A185747: Number of (n+1)X7 binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185747, there is no canonical definition to state claims against.
-/

/-! ## A185747.P11997227934724918739

`A185750(A374007(n+1))`
-/

namespace A185747.P11997227934724918739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A374007 (n + 1)).toNat

end

end A185747.P11997227934724918739

/-!
# A185748: Number of (n+1) X 8 binary arrays with every 2 X 2 subblock trace equal to some horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185748, there is no canonical definition to state claims against.
-/

/-! ## A185748.P8485213147977759102

`A185750(A374008(n+1))`
-/

namespace A185748.P8485213147977759102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A374008 (n + 1)).toNat

end

end A185748.P8485213147977759102

/-!
# A185749: Number of (n+1)X9 binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185749, there is no canonical definition to state claims against.
-/

/-! ## A185749.P8139840319254075124

`A185750(A374009(n+1))`
-/

namespace A185749.P8139840319254075124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185750 (A374009 (n + 1)).toNat

end

end A185749.P8139840319254075124

/-!
# A185750: T(n,k)=Number of (n+1)X(k+1) binary arrays with every 2X2 subblock trace equal to some horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185750, there is no canonical definition to state claims against.
-/

/-! ## A185750.P9811251106329296627

`A186939(n+1)^C(n, 6)!`
-/

namespace A185750.P9811251106329296627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186939 (n + 1) ^ Nat.factorial (Nat.choose n 6)

end

end A185750.P9811251106329296627

/-! ## A185750.P4379298579420320279

`A186939((n+1)*gcd(7, n)^n)`
-/

namespace A185750.P4379298579420320279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186939 ((n + 1) * Nat.gcd 7 n ^ n)

end

end A185750.P4379298579420320279

/-!
# A185751: a(n) equals the coefficient of x^(2n-1) in the n-th iteration of x/(1-x^2) for n>=1.

The programs for A185751, there is no canonical definition to state claims against.
-/

/-! ## A185751.P11331702877097102233

`A007094(A354240(n))`
-/

namespace A185751.P11331702877097102233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 (A354240 n).toNat

end

end A185751.P11331702877097102233

/-!
# A185753: G.f. satisfies: A(x/A(x)) = 1 + sqrt(x - x/A(x)).

The programs for A185753, there is no canonical definition to state claims against.
-/

/-! ## A185753.P11547427684316818991

`round(A352189(A000166(n)+1)/4)`
-/

namespace A185753.P11547427684316818991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A352189 (A000166 n + 1).toNat : ℚ) / 4)

end

end A185753.P11547427684316818991

/-! ## A185753.P6865722637147565011

`A174480(A285769(∑[∏{p}[n+1, #]]))`
-/

namespace A185753.P6865722637147565011
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174480 (A285769 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A185753.P6865722637147565011

/-! ## A185753.P15730026024133519644

`or(A124767(A385427(n)), A385427(n))`
-/

namespace A185753.P15730026024133519644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A124767 (A385427 n).toNat) (A385427 n)

end

end A185753.P15730026024133519644

/-!
# A185754: G.f. satisfies: A(x) = x + x*sqrt(A(A(x)) - A(x)).

The programs for A185754, there is no canonical definition to state claims against.
-/

/-! ## A185754.P15633354483237155760

`A122797(A073279(n)+∑[n])`
-/

namespace A185754.P15633354483237155760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122797 (A073279 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A185754.P15633354483237155760

/-! ## A185754.P4556656881461188969

`A110655(A318683(2*n+1)*A328440(n))`
-/

namespace A185754.P4556656881461188969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A318683 (2 * n + 1) * A328440 n).toNat

end

end A185754.P4556656881461188969

/-!
# A185755: Triangle: T(n,k) equals the coefficient of x^n*y^k in the n-th iteration of x*(1+xy)/(1-x), for n>=1, 0<=k<n, as read by rows.

The programs for A185755, there is no canonical definition to state claims against.
-/

/-! ## A185755.P1294453935545968434

`A093412(n+1)*A117535(A001353(n))`
-/

namespace A185755.P1294453935545968434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093412 (n + 1) * A117535 (A001353 n).toNat

end

end A185755.P1294453935545968434

/-!
# A185756: Column 1 of triangle A185755.

The programs for A185756, there is no canonical definition to state claims against.
-/

/-! ## A185756.P4433100255528892289

`A185755(∑[n+1]+2)`
-/

namespace A185756.P4433100255528892289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A185756.P4433100255528892289

/-! ## A185756.P10936908468038434434

`record[A185755(A061579(n)+3)]`
-/

namespace A185756.P10936908468038434434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (A061579 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185756.P10936908468038434434

/-! ## A185756.P15161146773846431724

`record[A185755(A114091(n+1)+1)]`
-/

namespace A185756.P15161146773846431724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185756.P15161146773846431724

/-!
# A185757: Column 2 of triangle A185755.

The programs for A185757, there is no canonical definition to state claims against.
-/

/-! ## A185757.P4051998745675177437

`A185755(∑[n+2]+4)`
-/

namespace A185757.P4051998745675177437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A185757.P4051998745675177437

/-!
# A185758: A diagonal of triangle A185755.

The programs for A185758, there is no canonical definition to state claims against.
-/

/-! ## A185758.P17254057155941096285

`A185755(∑[2+n])`
-/

namespace A185758.P17254057155941096285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A185758.P17254057155941096285

/-! ## A185758.P131830888503522545

`record[A185755(lt[A296548(n), n])]`
-/

namespace A185758.P131830888503522545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296548 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185758.P131830888503522545

/-! ## A185758.P13255686535861011689

`record[A185755(A000096(∏{e}[n+1, #]))]`
-/

namespace A185758.P13255686535861011689
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (A000096 (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185758.P13255686535861011689

/-!
# A185759: A diagonal of triangle A185755.

The programs for A185759, there is no canonical definition to state claims against.
-/

/-! ## A185759.P14941978852736507282

`A185755(∑[n+3]+1)`
-/

namespace A185759.P14941978852736507282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185755 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185759.P14941978852736507282

/-!
# A185760: Number of (n+1) X (n+1) binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185760, there is no canonical definition to state claims against.
-/

/-! ## A185760.P1770892329003847387

`A185769(∑[4*n]+1)`
-/

namespace A185760.P1770892329003847387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185760.P1770892329003847387

/-! ## A185760.P13124439799059519708

`record[A003982(n)*A185769(n+1)]`
-/

namespace A185760.P13124439799059519708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A185769 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185760.P13124439799059519708

/-! ## A185760.P1144384856555678615

`record[gcd(A003987(n), A185769(n+1))]`
-/

namespace A185760.P1144384856555678615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A185769 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185760.P1144384856555678615

/-!
# A185761: Number of (n+1) X 2 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185761, the canonical program `A185761.P10854738246735365749` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185761 has offset 1).

The definition of A185761 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185761.P2014532576019056133

`ogf((16+24x)/(1-x-4x^2))`
-/

namespace A185761.P2014532576019056133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 24] [1, -1, -4] n

end

end A185761.P2014532576019056133

namespace A185761

/-- `ogf((16+24x)/(1-x-4x^2))` -/
def P2014532576019056133.Spec : Prop :=
  ∀ n, P2014532576019056133.a n = A185761 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2014532576019056133.correct : P2014532576019056133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185761, Nat.add_sub_cancel, A185761.P2014532576019056133.a, A185761.P10854738246735365749.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A185761

/-! ## A185761.P10854738246735365749

`a(n-1)+4*a(n-2)` with `a(0)=16, a(1)=40`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185761

/-- `a(n-1)+4*a(n-2)` -/
def P10854738246735365749.Spec : Prop :=
  ∀ n, (P10854738246735365749.a n : ℤ) = A185761 (n + 1)

theorem P10854738246735365749.correct : P10854738246735365749.Spec := by
  intro n
  simp only [A185761, Nat.add_sub_cancel]

end A185761

/-! ## A185761.P567214430609936021

`8*A183774(n)`
-/

namespace A185761.P567214430609936021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A183774 n

end

end A185761.P567214430609936021

namespace A185761

/-- `8*A183774(n)` -/
def P567214430609936021.Spec : Prop :=
  ∀ n, P567214430609936021.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P567214430609936021.correct : P567214430609936021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P567214430609936021.a, A185761.P10854738246735365749.a] [A183774, A183774.P2978237285844373184.a]

end A185761

/-! ## A185761.P5151874916740855673

`Δ[A259290(n+1)]`
-/

namespace A185761.P5151874916740855673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259290 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A185761.P5151874916740855673

namespace A185761

/-- `Δ[A259290(n+1)]` -/
def P5151874916740855673.Spec : Prop :=
  ∀ n, P5151874916740855673.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5151874916740855673.correct : P5151874916740855673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P5151874916740855673.f1, A185761.P5151874916740855673.a, A185761.P10854738246735365749.a] [A259290, A259290.P13449320422031342313.a]

end A185761

/-! ## A185761.P566971856890036606

`Δ[A277236(n+2)]`
-/

namespace A185761.P566971856890036606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277236 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A185761.P566971856890036606

namespace A185761

/-- `Δ[A277236(n+2)]` -/
def P566971856890036606.Spec : Prop :=
  ∀ n, P566971856890036606.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P566971856890036606.correct : P566971856890036606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P566971856890036606.f1, A185761.P566971856890036606.a, A185761.P10854738246735365749.a] [A277236, A277236.P16289241980516051603.a]

end A185761

/-! ## A185761.P4310527758686593668

`2*A205219(n+1)`
-/

namespace A185761.P4310527758686593668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A205219 (n + 1)

end

end A185761.P4310527758686593668

namespace A185761

/-- `2*A205219(n+1)` -/
def P4310527758686593668.Spec : Prop :=
  ∀ n, P4310527758686593668.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4310527758686593668.correct : P4310527758686593668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P4310527758686593668.a, A185761.P10854738246735365749.a] [A205219, A205219.P10441012288052257025.a]

end A185761

/-! ## A185761.P5902525043182811955

`A183682(n+2)/2`
-/

namespace A185761.P5902525043182811955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183682 (n + 2) : ℚ) / 2

end

end A185761.P5902525043182811955

namespace A185761

/-- `A183682(n+2)/2` -/
def P5902525043182811955.Spec : Prop :=
  ∀ n, P5902525043182811955.a n = (A185761 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5902525043182811955.correct : P5902525043182811955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P5902525043182811955.a, A185761.P10854738246735365749.a] [A183682, A183682.P9077725578486908699.a]

end A185761

/-! ## A185761.P7446635177582995704

`4*A277236(n+1)`
-/

namespace A185761.P7446635177582995704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A277236 (n + 1)

end

end A185761.P7446635177582995704

namespace A185761

/-- `4*A277236(n+1)` -/
def P7446635177582995704.Spec : Prop :=
  ∀ n, P7446635177582995704.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7446635177582995704.correct : P7446635177582995704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P7446635177582995704.a, A185761.P10854738246735365749.a] [A277236, A277236.P16289241980516051603.a]

end A185761

/-! ## A185761.P12602881780184697829

`floor(A204707(n+2)/2)`
-/

namespace A185761.P12602881780184697829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A204707 (n + 2) : ℚ) / 2⌋

end

end A185761.P12602881780184697829

namespace A185761

/-- `floor(A204707(n+2)/2)` -/
def P12602881780184697829.Spec : Prop :=
  ∀ n, P12602881780184697829.a n = A185761 (n + 1)

end A185761

/-! ## A185761.P5618611814197434606

`abs(Δ[2*A122112(n+1)])`
-/

namespace A185761.P5618611814197434606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A185761.P5618611814197434606

namespace A185761

/-- `abs(Δ[2*A122112(n+1)])` -/
def P5618611814197434606.Spec : Prop :=
  ∀ n, P5618611814197434606.a n = A185761 (n + 1)

end A185761

/-! ## A185761.P9480563307348573107

`A277237(n+2)+A006131(n)`
-/

namespace A185761.P9480563307348573107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277237 (n + 2) + A006131 n

end

end A185761.P9480563307348573107

namespace A185761

/-- `A277237(n+2)+A006131(n)` -/
def P9480563307348573107.Spec : Prop :=
  ∀ n, P9480563307348573107.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9480563307348573107.correct : P9480563307348573107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P9480563307348573107.a, A185761.P10854738246735365749.a] [A006131, A006131.P12045941891764013901.a, A277237, A277237.P11498998563528001892.a]

end A185761

/-! ## A185761.P12888401441986410928

`A259290(n+2)-A259290(n+1)`
-/

namespace A185761.P12888401441986410928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259290 (n + 2) - A259290 (n + 1)

end

end A185761.P12888401441986410928

namespace A185761

/-- `A259290(n+2)-A259290(n+1)` -/
def P12888401441986410928.Spec : Prop :=
  ∀ n, P12888401441986410928.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12888401441986410928.correct : P12888401441986410928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P12888401441986410928.a, A185761.P10854738246735365749.a] [A259290, A259290.P13449320422031342313.a]

end A185761

/-! ## A185761.P14169872810606166401

`A026581(n+3)-A026581(n+1)`
-/

namespace A185761.P14169872810606166401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026581 (n + 3) - A026581 (n + 1)

end

end A185761.P14169872810606166401

namespace A185761

/-- `A026581(n+3)-A026581(n+1)` -/
def P14169872810606166401.Spec : Prop :=
  ∀ n, P14169872810606166401.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14169872810606166401.correct : P14169872810606166401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P14169872810606166401.a, A185761.P10854738246735365749.a] [A026581, A026581.P1232774146462448162.a]

end A185761

/-! ## A185761.P15230679251107518000

`A277236(n+3)-A277236(n+2)`
-/

namespace A185761.P15230679251107518000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277236 (n + 3) - A277236 (n + 2)

end

end A185761.P15230679251107518000

namespace A185761

/-- `A277236(n+3)-A277236(n+2)` -/
def P15230679251107518000.Spec : Prop :=
  ∀ n, P15230679251107518000.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15230679251107518000.correct : P15230679251107518000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P15230679251107518000.a, A185761.P10854738246735365749.a] [A277236, A277236.P16289241980516051603.a]

end A185761

/-! ## A185761.P17100778215128959364

`2*(A205220(n+1)-A183682(n+1))`
-/

namespace A185761.P17100778215128959364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A205220 (n + 1) - A183682 (n + 1))

end

end A185761.P17100778215128959364

namespace A185761

/-- `2*(A205220(n+1)-A183682(n+1))` -/
def P17100778215128959364.Spec : Prop :=
  ∀ n, P17100778215128959364.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17100778215128959364.correct : P17100778215128959364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P17100778215128959364.a, A185761.P10854738246735365749.a] [A183682, A183682.P9077725578486908699.a, A205220, A205220.P7567849375519951530.a]

end A185761

/-! ## A185761.P10481212074505900158

`A277236(n+1)+A277237(n+1)+A277237(n+1)`
-/

namespace A185761.P10481212074505900158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277236 (n + 1) + (A277237 (n + 1) + A277237 (n + 1))

end

end A185761.P10481212074505900158

namespace A185761

/-- `A277236(n+1)+A277237(n+1)+A277237(n+1)` -/
def P10481212074505900158.Spec : Prop :=
  ∀ n, P10481212074505900158.a n = A185761 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10481212074505900158.correct : P10481212074505900158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P10481212074505900158.a, A185761.P10854738246735365749.a] [A277236, A277236.P16289241980516051603.a, A277237, A277237.P11498998563528001892.a]

end A185761

/-! ## A185761.P10849168688643885881

`Δ[A205220(n+1)/2]`
-/

namespace A185761.P10849168688643885881
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205220 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A185761.P10849168688643885881

namespace A185761

/-- `Δ[A205220(n+1)/2]` -/
def P10849168688643885881.Spec : Prop :=
  ∀ n, P10849168688643885881.a n = (A185761 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10849168688643885881.correct : P10849168688643885881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P10849168688643885881.f1, A185761.P10849168688643885881.a, A185761.P10854738246735365749.a] [A205220, A205220.P7567849375519951530.a]

end A185761

/-! ## A185761.P4259184108906241915

`Δ[A205219(n+2)/2]`
-/

namespace A185761.P4259184108906241915
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205219 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A185761.P4259184108906241915

namespace A185761

/-- `Δ[A205219(n+2)/2]` -/
def P4259184108906241915.Spec : Prop :=
  ∀ n, P4259184108906241915.a n = (A185761 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4259184108906241915.correct : P4259184108906241915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P4259184108906241915.f1, A185761.P4259184108906241915.a, A185761.P10854738246735365749.a] [A205219, A205219.P10441012288052257025.a]

end A185761

/-! ## A185761.P6641726679978132533

`Δ[Δ[A183774(n+2)/2]]`
-/

namespace A185761.P6641726679978132533
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183774 (n + 2) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A185761.P6641726679978132533

namespace A185761

/-- `Δ[Δ[A183774(n+2)/2]]` -/
def P6641726679978132533.Spec : Prop :=
  ∀ n, P6641726679978132533.a n = (A185761 (n + 1) : ℚ)

end A185761

/-! ## A185761.P15383898331635585765

`(A205220(n+2)-A205219(n+2))/2`
-/

namespace A185761.P15383898331635585765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205220 (n + 2) - A205219 (n + 2) : ℚ) / 2

end

end A185761.P15383898331635585765

namespace A185761

/-- `(A205220(n+2)-A205219(n+2))/2` -/
def P15383898331635585765.Spec : Prop :=
  ∀ n, P15383898331635585765.a n = (A185761 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15383898331635585765.correct : P15383898331635585765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185761] [A185761.P15383898331635585765.a, A185761.P10854738246735365749.a] [A205219, A205219.P10441012288052257025.a, A205220, A205220.P7567849375519951530.a]

end A185761

/-!
# A185762: Number of (n+1) X 3 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185762, the canonical program `A185762.P16992338785112918292` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185762 has offset 1).

The definition of A185762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185762.P2039091093845925972

`ogf((40+80x+8x^2)/(1-x-6x^2-x^3))`
-/

namespace A185762.P2039091093845925972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [40, 80, 8] [1, -1, -6, -1] n

end

end A185762.P2039091093845925972

namespace A185762

/-- `ogf((40+80x+8x^2)/(1-x-6x^2-x^3))` -/
def P2039091093845925972.Spec : Prop :=
  ∀ n, P2039091093845925972.a n = A185762 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2039091093845925972.correct : P2039091093845925972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185762, Nat.add_sub_cancel, A185762.P2039091093845925972.a, A185762.P16992338785112918292.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A185762

/-! ## A185762.P16992338785112918292

`a(n-1)+6*a(n-2)+a(n-3)` with `a(0)=40, a(1)=120, a(2)=368`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185762

/-- `a(n-1)+6*a(n-2)+a(n-3)` -/
def P16992338785112918292.Spec : Prop :=
  ∀ n, (P16992338785112918292.a n : ℤ) = A185762 (n + 1)

theorem P16992338785112918292.correct : P16992338785112918292.Spec := by
  intro n
  simp only [A185762, Nat.add_sub_cancel]

end A185762

/-! ## A185762.P5162913943736156211

`A185769(∑[n+1]+2)`
-/

namespace A185762.P5162913943736156211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A185762.P5162913943736156211

namespace A185762

/-- `A185769(∑[n+1]+2)` -/
def P5162913943736156211.Spec : Prop :=
  ∀ n, P5162913943736156211.a n = A185762 (n + 1)

end A185762

/-! ## A185762.P1396638658677251788

`record[gcd(A141169(n), A185769(n+2))]`
-/

namespace A185762.P1396638658677251788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A141169 n) (A185769 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185762.P1396638658677251788

namespace A185762

/-- `record[gcd(A141169(n), A185769(n+2))]` -/
def P1396638658677251788.Spec : Prop :=
  ∀ n, (P1396638658677251788.a n : ℤ) = A185762 (n + 1)

end A185762

/-!
# A185763: Number of (n+1) X 4 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185763, the canonical program `A185763.P12631505280252335018` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185763 has offset 1).

The definition of A185763 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185763.P12631505280252335018

`ogf((104+264x-128x^3+56x^4-8x^5)/(1-x-10x^2-3x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185763

/-- `ogf((104+264x-128x^3+56x^4-8x^5)/(1-x-10x^2-3x^3+5x^4-x^5))` -/
def P12631505280252335018.Spec : Prop :=
  ∀ n, P12631505280252335018.a n = A185763 (n + 1)

theorem P12631505280252335018.correct : P12631505280252335018.Spec := by
  intro n
  simp only [A185763, Nat.add_sub_cancel]

end A185763

/-! ## A185763.P6389993387475065175

`A185769(∑[n+2]+4)`
-/

namespace A185763.P6389993387475065175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A185763.P6389993387475065175

namespace A185763

/-- `A185769(∑[n+2]+4)` -/
def P6389993387475065175.Spec : Prop :=
  ∀ n, P6389993387475065175.a n = A185763 (n + 1)

end A185763

/-!
# A185764: Number of (n+1) X 5 binary arrays with no 2 X 2 subblock trace equal to any horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185764, there is no canonical definition to state claims against.
-/

/-! ## A185764.P16341917307838916787

`A185769(A374004(n+1))`
-/

namespace A185764.P16341917307838916787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (A374004 (n + 1)).toNat

end

end A185764.P16341917307838916787

/-!
# A185765: Number of (n+1)X6 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185765, there is no canonical definition to state claims against.
-/

/-! ## A185765.P5258042066819343390

`A185769(A374005(n+1))`
-/

namespace A185765.P5258042066819343390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (A374005 (n + 1)).toNat

end

end A185765.P5258042066819343390

/-!
# A185766: Number of (n+1)X7 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185766, there is no canonical definition to state claims against.
-/

/-! ## A185766.P11990507774462317634

`A185769(A374007(n+1))`
-/

namespace A185766.P11990507774462317634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (A374007 (n + 1)).toNat

end

end A185766.P11990507774462317634

/-!
# A185767: Number of (n+1)X8 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185767, there is no canonical definition to state claims against.
-/

/-! ## A185767.P9800570927331424196

`A185769(A374008(n+1))`
-/

namespace A185767.P9800570927331424196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (A374008 (n + 1)).toNat

end

end A185767.P9800570927331424196

/-!
# A185768: Number of (n+1)X9 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185768, there is no canonical definition to state claims against.
-/

/-! ## A185768.P4615491356895859588

`A185769(A374009(n+1))`
-/

namespace A185768.P4615491356895859588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185769 (A374009 (n + 1)).toNat

end

end A185768.P4615491356895859588

/-!
# A185769: T(n,k)=Number of (n+1)X(k+1) binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace.

The programs for A185769, there is no canonical definition to state claims against.
-/

/-! ## A185769.P5611663138309916401

`A253698(n+1)+A129551(A144436(n+1))`
-/

namespace A185769.P5611663138309916401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253698 (n + 1) + A129551 (A144436 (n + 1)).toNat

end

end A185769.P5611663138309916401

/-! ## A185769.P6167163043731190848

`A253698(n+1)+A129551(A286899(n+1))`
-/

namespace A185769.P6167163043731190848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253698 (n + 1) + A129551 (A286899 (n + 1)).toNat

end

end A185769.P6167163043731190848

/-! ## A185769.P9795773753176135755

`A277256(A166979(n+1))+A253698(n+1)`
-/

namespace A185769.P9795773753176135755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277256 (A166979 (n + 1)).toNat + A253698 (n + 1)

end

end A185769.P9795773753176135755

/-!
# A185770: Number of (n+1)X(n+1) 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185770, there is no canonical definition to state claims against.
-/

/-! ## A185770.P3048109263221653704

`A185777(∑[4*n]+1)`
-/

namespace A185770.P3048109263221653704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185770.P3048109263221653704

/-!
# A185771: Number of (n+1) X 2 0..2 arrays with no 2 X 2 subblock sum equal to any horizontal or vertical neighbor 2 X 2 subblock sum.

The programs for A185771, there is no canonical definition to state claims against.
-/

/-! ## A185771.P12101419521614094370

`A253294(∑[n]+1)`
-/

namespace A185771.P12101419521614094370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253294 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185771.P12101419521614094370

/-! ## A185771.P10821937564510000126

`record[A253294(A106247(n))]`
-/

namespace A185771.P10821937564510000126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253294 (A106247 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185771.P10821937564510000126

/-! ## A185771.P16173737989457861549

`record[A253294(A329854(n))]`
-/

namespace A185771.P16173737989457861549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253294 (A329854 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185771.P16173737989457861549

/-! ## A185771.P901931031382499063

`record[A253294(A056534(n+1))]`
-/

namespace A185771.P901931031382499063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253294 (A056534 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185771.P901931031382499063

/-! ## A185771.P3755143363726056506

`record[A253294(A056536(n+1))]`
-/

namespace A185771.P3755143363726056506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253294 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185771.P3755143363726056506

/-!
# A185772: Number of (n+1)X3 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185772, there is no canonical definition to state claims against.
-/

/-! ## A185772.P4147980455585821141

`A185777(2+∑[n+1])`
-/

namespace A185772.P4147980455585821141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A185772.P4147980455585821141

/-! ## A185772.P5572961984257920341

`record[A185777(A347629(n+1)+1)]`
-/

namespace A185772.P5572961984257920341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A347629 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185772.P5572961984257920341

/-! ## A185772.P13264041210899472019

`record[A185777(A127773(n+1)+2)]`
-/

namespace A185772.P13264041210899472019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A127773 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185772.P13264041210899472019

/-! ## A185772.P8794030932920163811

`record[gcd(A185777(n+3), A185813(n))]`
-/

namespace A185772.P8794030932920163811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185777 (n + 3)) (A185813 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185772.P8794030932920163811

/-! ## A185772.P10269024442795123868

`record[root(A185777(n+2), A208337(n+1))]`
-/

namespace A185772.P10269024442795123868
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A185777 (n + 2) : ℝ) ^ (1 / (A208337 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185772.P10269024442795123868

/-!
# A185773: Number of (n+1)X4 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185773, there is no canonical definition to state claims against.
-/

/-! ## A185773.P12605398042676457770

`A185777(∑[n+2]+4)`
-/

namespace A185773.P12605398042676457770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A185773.P12605398042676457770

/-! ## A185773.P6755351318629782360

`record[A185777(A347629(n+1)+2)]`
-/

namespace A185773.P6755351318629782360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A347629 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185773.P6755351318629782360

/-! ## A185773.P14205873963675529525

`record[A185777(A127773(n+1)+3)]`
-/

namespace A185773.P14205873963675529525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A127773 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185773.P14205873963675529525

/-! ## A185773.P9163651107967652345

`record[gcd(A185777(n+4), A185813(n))]`
-/

namespace A185773.P9163651107967652345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185777 (n + 4)) (A185813 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185773.P9163651107967652345

/-!
# A185774: Number of (n+1)X5 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185774, there is no canonical definition to state claims against.
-/

/-! ## A185774.P15021459892200968052

`A185777(A374004(n+1))`
-/

namespace A185774.P15021459892200968052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A374004 (n + 1)).toNat

end

end A185774.P15021459892200968052

/-! ## A185774.P6192296687863744503

`A185777(A141214(n+1))`
-/

namespace A185774.P6192296687863744503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (A141214 (n + 1)).toNat

end

end A185774.P6192296687863744503

/-!
# A185775: Number of (n+1)X6 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185775, there is no canonical definition to state claims against.
-/

/-! ## A185775.P6487652559887197602

`A185777(∑[n+5]+6)`
-/

namespace A185775.P6487652559887197602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A185775.P6487652559887197602

/-!
# A185776: Number of (n+1)X7 0..2 arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185776, there is no canonical definition to state claims against.
-/

/-! ## A185776.P11273002232947168186

`A185777(n*(n+13)/2+16)`
-/

namespace A185776.P11273002232947168186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185777 (SequenceMachineLib.roundAway ((n : ℚ) * ((n + 13 : ℚ) / 2) + 16)).toNat

end

end A185776.P11273002232947168186

/-!
# A185780: Array T(n,k) = k*(n*k-n+1), by antidiagonals.

The programs for A185780, the canonical program `A185780.P17836270290522178465` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185780 has offset 1).

The definition of A185780 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*((col(n)+1)*(row(n)-col(n)+1)-col(n))` (program `A185780.P17836270290522178465`, by `A185780.P17836270290522178465.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A185780.P17836270290522178465

`(row(n)-col(n)+1)*((col(n)+1)*(row(n)-col(n)+1)-col(n))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185780

/-- `(row(n)-col(n)+1)*((col(n)+1)*(row(n)-col(n)+1)-col(n))` -/
def P17836270290522178465.Spec : Prop :=
  ∀ n, P17836270290522178465.a n = A185780 (n + 1)

theorem P17836270290522178465.correct : P17836270290522178465.Spec := by
  intro n
  simp only [A185780, Nat.add_sub_cancel]

end A185780

/-! ## A185780.P3851165445784936673

`(row(n)-col(n)+1)*((col(n)+1)*(row(n)-col(n)+1)-(col(n)+1)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A185780.P3851165445784936673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * ((SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - (SequenceMachineLib.triCol n + 1 : ℤ) + 1)

end

end A185780.P3851165445784936673

namespace A185780

/-- `(row(n)-col(n)+1)*((col(n)+1)*(row(n)-col(n)+1)-(col(n)+1)+1)` -/
def P3851165445784936673.Spec : Prop :=
  ∀ n, P3851165445784936673.a n = A185780 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3851165445784936673.correct : P3851165445784936673.Spec := by
  intro n
  simp only [A185780, Nat.add_sub_cancel, A185780.P3851165445784936673.a, A185780.P17836270290522178465.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A185780

/-! ## A185780.P8078960439694303711

`(1+(row(n)-col(n))*(col(n)+1))*(1+row(n)-col(n))`
-/

namespace A185780.P8078960439694303711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n + 1 : ℤ)) * (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)))

end

end A185780.P8078960439694303711

namespace A185780

/-- `(1+(row(n)-col(n))*(col(n)+1))*(1+row(n)-col(n))` -/
def P8078960439694303711.Spec : Prop :=
  ∀ n, P8078960439694303711.a n = A185780 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8078960439694303711.correct : P8078960439694303711.Spec := by
  intro n
  simp only [A185780, Nat.add_sub_cancel, A185780.P8078960439694303711.a, A185780.P17836270290522178465.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A185780

/-! ## A185780.P7223391410020158159

`(A003991(n+1)+1)*(row(n)-col(n))+1`
-/

namespace A185780.P7223391410020158159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003991 (n + 1) + 1) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1

end

end A185780.P7223391410020158159

namespace A185780

/-- `(A003991(n+1)+1)*(row(n)-col(n))+1` -/
def P7223391410020158159.Spec : Prop :=
  ∀ n, P7223391410020158159.a n = A185780 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7223391410020158159.correct : P7223391410020158159.Spec := by
  intro n
  simp only [A185780, Nat.add_sub_cancel, A185780.P7223391410020158159.a, A185780.P17836270290522178465.a, A003991, A003991.P6365127437582401781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A185780

/-! ## A185780.P13066242038255754829

`A055461(n+1)+2*A062707(n)`
-/

namespace A185780.P13066242038255754829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055461 (n + 1) + 2 * A062707 n

end

end A185780.P13066242038255754829

namespace A185780

/-- `A055461(n+1)+2*A062707(n)` -/
def P13066242038255754829.Spec : Prop :=
  ∀ n, P13066242038255754829.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P2550786543854942238

`A004736(n+1)²+2*A062707(n)`
-/

namespace A185780.P2550786543854942238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) ^ 2 + 2 * A062707 n

end

end A185780.P2550786543854942238

namespace A185780

/-- `A004736(n+1)²+2*A062707(n)` -/
def P2550786543854942238.Spec : Prop :=
  ∀ n, P2550786543854942238.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P1034950601838180190

`(∑[A114327(n)]+1)*A004736(n+1)`
-/

namespace A185780.P1034950601838180190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A004736 (n + 1)

end

end A185780.P1034950601838180190

namespace A185780

/-- `(∑[A114327(n)]+1)*A004736(n+1)` -/
def P1034950601838180190.Spec : Prop :=
  ∀ n, P1034950601838180190.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P7567951503517327657

`(A094053(n+1)+1)*A004736(n+1)`
-/

namespace A185780.P7567951503517327657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094053 (n + 1) + 1) * A004736 (n + 1)

end

end A185780.P7567951503517327657

namespace A185780

/-- `(A094053(n+1)+1)*A004736(n+1)` -/
def P7567951503517327657.Spec : Prop :=
  ∀ n, P7567951503517327657.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P6884402506278338398

`A004736(n+1)*A077028(A014132(n+1))`
-/

namespace A185780.P6884402506278338398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A077028 (A014132 (n + 1)).toNat

end

end A185780.P6884402506278338398

namespace A185780

/-- `A004736(n+1)*A077028(A014132(n+1))` -/
def P6884402506278338398.Spec : Prop :=
  ∀ n, P6884402506278338398.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P2957380982906930037

`(A004736(n+1)+A004247(n))*A004736(n+1)`
-/

namespace A185780.P2957380982906930037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) + A004247 n) * A004736 (n + 1)

end

end A185780.P2957380982906930037

namespace A185780

/-- `(A004736(n+1)+A004247(n))*A004736(n+1)` -/
def P2957380982906930037.Spec : Prop :=
  ∀ n, P2957380982906930037.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P4922208488055237991

`A004736(n+1)+A003991(n+1)*A025581(n)`
-/

namespace A185780.P4922208488055237991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + A003991 (n + 1) * A025581 n

end

end A185780.P4922208488055237991

namespace A185780

/-- `A004736(n+1)+A003991(n+1)*A025581(n)` -/
def P4922208488055237991.Spec : Prop :=
  ∀ n, P4922208488055237991.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P14345692469007368252

`A004736(n+1)*A128139(n+1)`
-/

namespace A185780.P14345692469007368252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A128139 (n + 1)

end

end A185780.P14345692469007368252

namespace A185780

/-- `A004736(n+1)*A128139(n+1)` -/
def P14345692469007368252.Spec : Prop :=
  ∀ n, P14345692469007368252.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P190556501750655708

`A055461(n+1)+A005843(A062707(n))`
-/

namespace A185780.P190556501750655708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055461 (n + 1) + A005843 (A062707 n).toNat

end

end A185780.P190556501750655708

namespace A185780

/-- `A055461(n+1)+A005843(A062707(n))` -/
def P190556501750655708.Spec : Prop :=
  ∀ n, P190556501750655708.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P992124015809394758

`A002260(∑[A061579(n)]+1)*A004736(n+1)`
-/

namespace A185780.P992124015809394758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat * A004736 (n + 1)

end

end A185780.P992124015809394758

namespace A185780

/-- `A002260(∑[A061579(n)]+1)*A004736(n+1)` -/
def P992124015809394758.Spec : Prop :=
  ∀ n, P992124015809394758.a n = A185780 (n + 1)

end A185780

/-! ## A185780.P11071944132744010327

`A002260(∑[A038722(n+1)]+1)*A004736(n+1)`
-/

namespace A185780.P11071944132744010327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat * A004736 (n + 1)

end

end A185780.P11071944132744010327

namespace A185780

/-- `A002260(∑[A038722(n+1)]+1)*A004736(n+1)` -/
def P11071944132744010327.Spec : Prop :=
  ∀ n, P11071944132744010327.a n = A185780 (n + 1)

end A185780

/-!
# A185782: Weight array of A185780, by antidiagonals.

The programs for A185782, the canonical program `A185782.P9206641103907000175` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185782 has offset 1).

The definition of A185782 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185782.P13252304338733776026

`char[∑[n]]+2*(row(n)-col(n))`
-/

namespace A185782.P13252304338733776026
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A185782.P13252304338733776026

namespace A185782

/-- `char[∑[n]]+2*(row(n)-col(n))` -/
def P13252304338733776026.Spec : Prop :=
  ∀ n, P13252304338733776026.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P17707567357533177021

`T(n-1,k)+2*(1-T(col(n)-row(n), T(n-1,k+1)))` with `a(0)=1`
-/

namespace A185782.P17707567357533177021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * (1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) (SequenceMachineLib.triUpRight a n))

end

end A185782.P17707567357533177021

namespace A185782

/-- `T(n-1,k)+2*(1-T(col(n)-row(n), T(n-1,k+1)))` -/
def P17707567357533177021.Spec : Prop :=
  ∀ n, P17707567357533177021.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P7788940829954767608

`T(n-1,k)+2*(1-T(col(n)-row(n), T(n-1,k)))` with `a(0)=1`
-/

namespace A185782.P7788940829954767608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * (1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) (SequenceMachineLib.triUp a n))

end

end A185782.P7788940829954767608

namespace A185782

/-- `T(n-1,k)+2*(1-T(col(n)-row(n), T(n-1,k)))` -/
def P7788940829954767608.Spec : Prop :=
  ∀ n, P7788940829954767608.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P14997589526709798704

`T(n-1,k)-2*(T(col(n)-row(n), T(n-1,k+1))-1)` with `a(0)=1`
-/

namespace A185782.P14997589526709798704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - 2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) (SequenceMachineLib.triUpRight a n) - 1)

end

end A185782.P14997589526709798704

namespace A185782

/-- `T(n-1,k)-2*(T(col(n)-row(n), T(n-1,k+1))-1)` -/
def P14997589526709798704.Spec : Prop :=
  ∀ n, P14997589526709798704.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P7572179507080469901

`T(n-1,k)-2*(T(col(n)-row(n), T(n-1,k))-1)` with `a(0)=1`
-/

namespace A185782.P7572179507080469901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - 2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) (SequenceMachineLib.triUp a n) - 1)

end

end A185782.P7572179507080469901

namespace A185782

/-- `T(n-1,k)-2*(T(col(n)-row(n), T(n-1,k))-1)` -/
def P7572179507080469901.Spec : Prop :=
  ∀ n, P7572179507080469901.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P4073497689683693107

`T(T(n-1,k-1)-col(n), T(n-1,k-1))-2*(col(n)-row(n))` with `a(0)=1`
-/

namespace A185782.P4073497689683693107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triCol n : ℤ)) (SequenceMachineLib.triUpLeft a n) - 2 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A185782.P4073497689683693107

namespace A185782

/-- `T(T(n-1,k-1)-col(n), T(n-1,k-1))-2*(col(n)-row(n))` -/
def P4073497689683693107.Spec : Prop :=
  ∀ n, P4073497689683693107.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P13066226868997179160

`T(col(n), 2*col(n))-2*(col(n)-row(n))` with `a(0)=1`
-/

namespace A185782.P13066226868997179160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (2 * SequenceMachineLib.triCol n : ℤ) - 2 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A185782.P13066226868997179160

namespace A185782

/-- `T(col(n), 2*col(n))-2*(col(n)-row(n))` -/
def P13066226868997179160.Spec : Prop :=
  ∀ n, P13066226868997179160.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P13367356852141215012

`char[∑[n]]+log2(A262616(n))`
-/

namespace A185782.P13367356852141215012
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ) + Real.logb 2 (A262616 n : ℝ)

end

end A185782.P13367356852141215012

namespace A185782

/-- `char[∑[n]]+log2(A262616(n))` -/
def P13367356852141215012.Spec : Prop :=
  ∀ n, P13367356852141215012.a n = (A185782 (n + 1) : ℝ)

end A185782

/-! ## A185782.P8357803702587872541

`char[∑[n]]+A099375(n)-1`
-/

namespace A185782.P8357803702587872541
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A099375 n - 1)

end

end A185782.P8357803702587872541

namespace A185782

/-- `char[∑[n]]+A099375(n)-1` -/
def P8357803702587872541.Spec : Prop :=
  ∀ n, P8357803702587872541.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P12408272691083941208

`char[∑[n]]+2*A025581(n)`
-/

namespace A185782.P12408272691083941208
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + 2 * A025581 n

end

end A185782.P12408272691083941208

namespace A185782

/-- `char[∑[n]]+2*A025581(n)` -/
def P12408272691083941208.Spec : Prop :=
  ∀ n, P12408272691083941208.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P8724319418288439216

`A131914(n+1)-round(sqrt(2*n))`
-/

namespace A185782.P8724319418288439216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131914 (n + 1) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

end

end A185782.P8724319418288439216

namespace A185782

/-- `A131914(n+1)-round(sqrt(2*n))` -/
def P8724319418288439216.Spec : Prop :=
  ∀ n, P8724319418288439216.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P7173392976696297820

`2*A004736(n+1)+char[∑[n]]-2`
-/

namespace A185782.P7173392976696297820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004736 (n + 1) + (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 2)

end

end A185782.P7173392976696297820

namespace A185782

/-- `2*A004736(n+1)+char[∑[n]]-2` -/
def P7173392976696297820.Spec : Prop :=
  ∀ n, P7173392976696297820.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P14495697883864343097

`A144257(n+1)+C(comp[∑[n]]-n, 2)-(n+1)`
-/

namespace A185782.P14495697883864343097
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144257 (n + 1) + ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ))

end

end A185782.P14495697883864343097

namespace A185782

/-- `A144257(n+1)+C(comp[∑[n]]-n, 2)-(n+1)` -/
def P14495697883864343097.Spec : Prop :=
  ∀ n, P14495697883864343097.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P1987837296415268475

`log2(A035214(n)*A262616(n))`
-/

namespace A185782.P1987837296415268475
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A035214 n * A262616 n : ℝ)

end

end A185782.P1987837296415268475

namespace A185782

/-- `log2(A035214(n)*A262616(n))` -/
def P1987837296415268475.Spec : Prop :=
  ∀ n, P1987837296415268475.a n = (A185782 (n + 1) : ℝ)

end A185782

/-! ## A185782.P9206641103907000175

`A144257(n+1)+A025581(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A185782

/-- `A144257(n+1)+A025581(n)` -/
def P9206641103907000175.Spec : Prop :=
  ∀ n, P9206641103907000175.a n = A185782 (n + 1)

theorem P9206641103907000175.correct : P9206641103907000175.Spec := by
  intro n
  simp only [A185782, Nat.add_sub_cancel]

end A185782

/-! ## A185782.P5484906284969340230

`A212012(n+1)-A238303(n)`
-/

namespace A185782.P5484906284969340230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212012 (n + 1) - A238303 n

end

end A185782.P5484906284969340230

namespace A185782

/-- `A212012(n+1)-A238303(n)` -/
def P5484906284969340230.Spec : Prop :=
  ∀ n, P5484906284969340230.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P11856878060108163424

`or(2*A025581(n), A198954(n))`
-/

namespace A185782.P11856878060108163424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * A025581 n) (A198954 n)

end

end A185782.P11856878060108163424

namespace A185782

/-- `or(2*A025581(n), A198954(n))` -/
def P11856878060108163424.Spec : Prop :=
  ∀ n, P11856878060108163424.a n = A185782 (n + 1)

end A185782

/-! ## A185782.P857029779951364539

`A010054(n)+log2(A130321(n)²)`
-/

namespace A185782.P857029779951364539
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A010054 n : ℝ) + Real.logb 2 (A130321 n ^ 2 : ℝ)

end

end A185782.P857029779951364539

namespace A185782

/-- `A010054(n)+log2(A130321(n)²)` -/
def P857029779951364539.Spec : Prop :=
  ∀ n, P857029779951364539.a n = (A185782 (n + 1) : ℝ)

end A185782

/-! ## A185782.P4619777609183763425

`log2((A010054(n)+1)*A262616(n))`
-/

namespace A185782.P4619777609183763425
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((A010054 n + 1) * A262616 n : ℝ)

end

end A185782.P4619777609183763425

namespace A185782

/-- `log2((A010054(n)+1)*A262616(n))` -/
def P4619777609183763425.Spec : Prop :=
  ∀ n, P4619777609183763425.a n = (A185782 (n + 1) : ℝ)

end A185782

/-! ## A185782.P16744571472695294229

`A010054(n)+A002024(n+1)-A127948(n)`
-/

namespace A185782.P16744571472695294229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + A002024 (n + 1) - A127948 n

end

end A185782.P16744571472695294229

namespace A185782

/-- `A010054(n)+A002024(n+1)-A127948(n)` -/
def P16744571472695294229.Spec : Prop :=
  ∀ n, P16744571472695294229.a n = A185782 (n + 1)

end A185782

/-!
# A185784: Accumulation array of A107985, by antidiagonals.

The programs for A185784, the canonical program `A185784.P16112622413165029801` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185784 has offset 1).

The definition of A185784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185784.P16112622413165029801

`A185874(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A185784

/-- `A185874(1+n)+T(n-1,k)` -/
def P16112622413165029801.Spec : Prop :=
  ∀ n, P16112622413165029801.a n = A185784 (n + 1)

theorem P16112622413165029801.correct : P16112622413165029801.Spec := by
  intro n
  simp only [A185784, Nat.add_sub_cancel]

end A185784

/-! ## A185784.P18083472459623469980

`T(n-1,k)+A004736(n+1)/2*A193975(n)` with `a(0)=1`
-/

namespace A185784.P18083472459623469980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A004736 (n + 1) : ℚ) / 2 * (A193975 n : ℚ)

end

end A185784.P18083472459623469980

namespace A185784

/-- `T(n-1,k)+A004736(n+1)/2*A193975(n)` -/
def P18083472459623469980.Spec : Prop :=
  ∀ n, P18083472459623469980.a n = (A185784 (n + 1) : ℚ)

end A185784

/-! ## A185784.P15181477525422291651

`T(n-1,k)+A212012(n+1)/4*A193975(n)` with `a(0)=1`
-/

namespace A185784.P15181477525422291651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A212012 (n + 1) : ℚ) / 4 * (A193975 n : ℚ)

end

end A185784.P15181477525422291651

namespace A185784

/-- `T(n-1,k)+A212012(n+1)/4*A193975(n)` -/
def P15181477525422291651.Spec : Prop :=
  ∀ n, P15181477525422291651.a n = (A185784 (n + 1) : ℚ)

end A185784

/-! ## A185784.P9495896459432570443

`T(n-1,k)+A082652(A014132(n+1))%(n+2)²/2*val(A043569(n+1), 2)` with `a(0)=1`
-/

namespace A185784.P9495896459432570443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (Int.tmod (A082652 (A014132 (n + 1)).toNat) ((n + 2) ^ 2 : ℤ) : ℚ) / 2 * (SequenceMachineLib.valuation (A043569 (n + 1)).toNat 2 : ℚ)

end

end A185784.P9495896459432570443

namespace A185784

/-- `T(n-1,k)+A082652(A014132(n+1))%(n+2)²/2*val(A043569(n+1), 2)` -/
def P9495896459432570443.Spec : Prop :=
  ∀ n, P9495896459432570443.a n = (A185784 (n + 1) : ℚ)

end A185784

/-! ## A185784.P13130017394552203303

`A001281(A004736(n+1)*A193975(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A185784.P13130017394552203303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001281 (A004736 (n + 1) * A193975 n).toNat + SequenceMachineLib.triUp a n

end

end A185784.P13130017394552203303

namespace A185784

/-- `A001281(A004736(n+1)*A193975(n))+T(n-1,k)` -/
def P13130017394552203303.Spec : Prop :=
  ∀ n, P13130017394552203303.a n = A185784 (n + 1)

end A185784

/-! ## A185784.P14535509821794124855

`A006370(A004736(n+1)*A193975(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A185784.P14535509821794124855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006370 (A004736 (n + 1) * A193975 n).toNat + SequenceMachineLib.triUp a n

end

end A185784.P14535509821794124855

namespace A185784

/-- `A006370(A004736(n+1)*A193975(n))+T(n-1,k)` -/
def P14535509821794124855.Spec : Prop :=
  ∀ n, P14535509821794124855.a n = A185784 (n + 1)

end A185784

/-! ## A185784.P6912465425116025941

`A025480(A004736(n+1)*A193975(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A185784.P6912465425116025941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025480 (A004736 (n + 1) * A193975 n).toNat + SequenceMachineLib.triUp a n

end

end A185784.P6912465425116025941

namespace A185784

/-- `A025480(A004736(n+1)*A193975(n))+T(n-1,k)` -/
def P6912465425116025941.Spec : Prop :=
  ∀ n, P6912465425116025941.a n = A185784 (n + 1)

end A185784

/-!
# A185785: Second accumulation array of A107985, by antidiagonals.

The programs for A185785, there is no canonical definition to state claims against.
-/

/-! ## A185785.P4027833936690934331

`A198409(A337975(n+1)%A080558(2*n+3))`
-/

namespace A185785.P4027833936690934331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198409 (Int.tmod (A337975 (n + 1)) (A080558 (2 * n + 3))).toNat

end

end A185785.P4027833936690934331

/-!
# A185786: Third accumulation array of A107985, by antidiagonals.

The programs for A185786, there is no canonical definition to state claims against.
-/

/-! ## A185786.P2116180756102346724

`A185876(1+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A185786.P2116180756102346724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A185876 (1 + n) + SequenceMachineLib.triUp a n

end

end A185786.P2116180756102346724

/-!
# A185787: Sum of first k numbers in column k of the natural number array A000027; by antidiagonals.

The programs for A185787, the canonical program `A185787.P4731155673786348027` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185787 has offset 1).

The definition of A185787 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A185787.P4731155673786348027

`ogf((1+3x+3x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185787

/-- `ogf((1+3x+3x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P4731155673786348027.Spec : Prop :=
  ∀ n, P4731155673786348027.a n = A185787 (n + 1)

theorem P4731155673786348027.correct : P4731155673786348027.Spec := by
  intro n
  simp only [A185787, Nat.add_sub_cancel]

end A185787

/-! ## A185787.P5022183743860758900

`(n+1)*(7*(n+1)²-6*(n+1)+5)/6`
-/

namespace A185787.P5022183743860758900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((7 * (n + 1) ^ 2 : ℤ) - (6 * (n + 1) : ℤ) + 5) : ℚ) / 6

end

end A185787.P5022183743860758900

namespace A185787

/-- `(n+1)*(7*(n+1)²-6*(n+1)+5)/6` -/
def P5022183743860758900.Spec : Prop :=
  ∀ n, P5022183743860758900.a n = (A185787 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5022183743860758900.correct : P5022183743860758900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185787, Nat.add_sub_cancel, A185787.P5022183743860758900.a, A185787.P4731155673786348027.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A185787

/-! ## A185787.P6851094703796886201

`∑[∑[7+a(n-1)]]` with `a(0)=1, a(1)=5`
-/

namespace A185787.P6851094703796886201
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  7 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P6851094703796886201

namespace A185787

/-- `∑[∑[7+a(n-1)]]` -/
def P6851094703796886201.Spec : Prop :=
  ∀ n, (P6851094703796886201.a n : ℤ) = A185787 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6851094703796886201.correct : P6851094703796886201.Spec := by
  sequence_tactic Tactics.offset_window_closers [A185787] [A185787.P6851094703796886201.f2, A185787.P6851094703796886201.f1, A185787.P6851094703796886201.a, A185787.P4731155673786348027.a] []

end A185787

/-! ## A185787.P10108338748290755144

`∑[∑[ogf((1+3x+3x^2)/(1-2x+x^2))]]`
-/

namespace A185787.P10108338748290755144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P10108338748290755144

namespace A185787

/-- `∑[∑[ogf((1+3x+3x^2)/(1-2x+x^2))]]` -/
def P10108338748290755144.Spec : Prop :=
  ∀ n, P10108338748290755144.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10108338748290755144.correct : P10108338748290755144.Spec := by
  sequence_tactic Tactics.keepers_merged [A185787] [A185787.P10108338748290755144.f2, A185787.P10108338748290755144.f1, A185787.P10108338748290755144.a, A185787.P4731155673786348027.a] []

end A185787

/-! ## A185787.P3570557995659159661

`∑[3-∑[a(n-1)-7]]` with `a(0)=2`
-/

namespace A185787.P3570557995659159661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) - 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P3570557995659159661

namespace A185787

/-- `∑[3-∑[a(n-1)-7]]` -/
def P3570557995659159661.Spec : Prop :=
  ∀ n, P3570557995659159661.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3570557995659159661.correct : P3570557995659159661.Spec := by
  sequence_tactic Tactics.keepers_merged [A185787] [A185787.P3570557995659159661.f2, A185787.P3570557995659159661.f1, A185787.P3570557995659159661.a, A185787.P4731155673786348027.a] []

end A185787

/-! ## A185787.P1705670895286415956

`∑[2*n+C(7*n, 2)/7+1]`
-/

namespace A185787.P1705670895286415956
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) + (Nat.choose (7 * n) 2 : ℚ) / 7 + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P1705670895286415956

namespace A185787

/-- `∑[2*n+C(7*n, 2)/7+1]` -/
def P1705670895286415956.Spec : Prop :=
  ∀ n, P1705670895286415956.a n = (A185787 (n + 1) : ℚ)

end A185787

/-! ## A185787.P1429098178271312511

`C(n+3, 3)+(2*n+1)*∑[n]`
-/

namespace A185787.P1429098178271312511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3 + (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A185787.P1429098178271312511

namespace A185787

/-- `C(n+3, 3)+(2*n+1)*∑[n]` -/
def P1429098178271312511.Spec : Prop :=
  ∀ n, (P1429098178271312511.a n : ℤ) = A185787 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1429098178271312511.correct : P1429098178271312511.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185787, Nat.add_sub_cancel, A185787.P1429098178271312511.f1, A185787.P1429098178271312511.a, A185787.P4731155673786348027.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A185787

/-! ## A185787.P4944619510605142911

`∑[∑[n+1]]+lcm(2*n+1, ∑[n])`
-/

namespace A185787.P4944619510605142911
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm (2 * n + 1) (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A185787.P4944619510605142911

namespace A185787

/-- `∑[∑[n+1]]+lcm(2*n+1, ∑[n])` -/
def P4944619510605142911.Spec : Prop :=
  ∀ n, (P4944619510605142911.a n : ℤ) = A185787 (n + 1)

end A185787

/-! ## A185787.P5516646734938100637

`(n+1)*C(n, 2)+C(n+2, 2)*n+C(n+3, 3)`
-/

namespace A185787.P5516646734938100637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose n 2 + Nat.choose (n + 2) 2 * n + Nat.choose (n + 3) 3

end

end A185787.P5516646734938100637

namespace A185787

/-- `(n+1)*C(n, 2)+C(n+2, 2)*n+C(n+3, 3)` -/
def P5516646734938100637.Spec : Prop :=
  ∀ n, (P5516646734938100637.a n : ℤ) = A185787 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5516646734938100637.correct : P5516646734938100637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185787, Nat.add_sub_cancel, A185787.P5516646734938100637.a, A185787.P4731155673786348027.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A185787

/-! ## A185787.P6493622376015811831

`∑[A389615(n)]`
-/

namespace A185787.P6493622376015811831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P6493622376015811831

namespace A185787

/-- `∑[A389615(n)]` -/
def P6493622376015811831.Spec : Prop :=
  ∀ n, P6493622376015811831.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6493622376015811831.correct : P6493622376015811831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P6493622376015811831.f1, A185787.P6493622376015811831.a, A185787.P4731155673786348027.a] [A389615, A389615.P17259956088823391134.a]

end A185787

/-! ## A185787.P13844264346438220223

`∑[A186029(n)+1]`
-/

namespace A185787.P13844264346438220223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186029 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P13844264346438220223

namespace A185787

/-- `∑[A186029(n)+1]` -/
def P13844264346438220223.Spec : Prop :=
  ∀ n, P13844264346438220223.a n = A185787 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13844264346438220223.correct : P13844264346438220223.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185787, Nat.add_sub_cancel, A185787.P13844264346438220223.f1, A185787.P13844264346438220223.a, A185787.P4731155673786348027.a, A186029, A186029.P5831791685190948445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, 3] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A185787

/-! ## A185787.P95716090874825523

`A245301(n)+1+n`
-/

namespace A185787.P95716090874825523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245301 n + 1 + (n : ℤ)

end

end A185787.P95716090874825523

namespace A185787

/-- `A245301(n)+1+n` -/
def P95716090874825523.Spec : Prop :=
  ∀ n, P95716090874825523.a n = A185787 (n + 1)

end A185787

/-! ## A185787.P2629531751853881273

`∑[A038764(n)-n²]`
-/

namespace A185787.P2629531751853881273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038764 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P2629531751853881273

namespace A185787

/-- `∑[A038764(n)-n²]` -/
def P2629531751853881273.Spec : Prop :=
  ∀ n, P2629531751853881273.a n = A185787 (n + 1)

end A185787

/-! ## A185787.P14089626650323226411

`A069778(n)+∑[∑[n]]`
-/

namespace A185787.P14089626650323226411
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069778 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185787.P14089626650323226411

namespace A185787

/-- `A069778(n)+∑[∑[n]]` -/
def P14089626650323226411.Spec : Prop :=
  ∀ n, P14089626650323226411.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14089626650323226411.correct : P14089626650323226411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P14089626650323226411.f2, A185787.P14089626650323226411.f1, A185787.P14089626650323226411.a, A185787.P4731155673786348027.a] [A069778, A069778.P902300681639061686.a]

end A185787

/-! ## A185787.P12615554107821092352

`A255211(n)+(n+1)²`
-/

namespace A185787.P12615554107821092352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255211 n + ((n + 1) ^ 2 : ℤ)

end

end A185787.P12615554107821092352

namespace A185787

/-- `A255211(n)+(n+1)²` -/
def P12615554107821092352.Spec : Prop :=
  ∀ n, P12615554107821092352.a n = A185787 (n + 1)

end A185787

/-! ## A185787.P13756246184819428628

`∑[A022265(n)+n+1]`
-/

namespace A185787.P13756246184819428628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P13756246184819428628

namespace A185787

/-- `∑[A022265(n)+n+1]` -/
def P13756246184819428628.Spec : Prop :=
  ∀ n, P13756246184819428628.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13756246184819428628.correct : P13756246184819428628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P13756246184819428628.f1, A185787.P13756246184819428628.a, A185787.P4731155673786348027.a] [A022265, A022265.P16574911985288338222.a]

end A185787

/-! ## A185787.P17848856389225054162

`A304993(n)+∑[n+1]`
-/

namespace A185787.P17848856389225054162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304993 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185787.P17848856389225054162

namespace A185787

/-- `A304993(n)+∑[n+1]` -/
def P17848856389225054162.Spec : Prop :=
  ∀ n, P17848856389225054162.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17848856389225054162.correct : P17848856389225054162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P17848856389225054162.f1, A185787.P17848856389225054162.a, A185787.P4731155673786348027.a] [A304993, A304993.P13883220675694656387.a]

end A185787

/-! ## A185787.P17165491271376893721

`A100182(n+1)-∑[n]`
-/

namespace A185787.P17165491271376893721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100182 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185787.P17165491271376893721

namespace A185787

/-- `A100182(n+1)-∑[n]` -/
def P17165491271376893721.Spec : Prop :=
  ∀ n, P17165491271376893721.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17165491271376893721.correct : P17165491271376893721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P17165491271376893721.f1, A185787.P17165491271376893721.a, A185787.P4731155673786348027.a] [A100182, A100182.P455290244468639896.a]

end A185787

/-! ## A185787.P5026850766596467451

`A255687(n)+∑[1-n]`
-/

namespace A185787.P5026850766596467451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255687 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P5026850766596467451

namespace A185787

/-- `A255687(n)+∑[1-n]` -/
def P5026850766596467451.Spec : Prop :=
  ∀ n, P5026850766596467451.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5026850766596467451.correct : P5026850766596467451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P5026850766596467451.f1, A185787.P5026850766596467451.a, A185787.P4731155673786348027.a] [A255687, A255687.P606655382252547481.a]

end A185787

/-! ## A185787.P2865064158706506102

`∑[A005476(n)+(n+1)²]`
-/

namespace A185787.P2865064158706506102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005476 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185787.P2865064158706506102

namespace A185787

/-- `∑[A005476(n)+(n+1)²]` -/
def P2865064158706506102.Spec : Prop :=
  ∀ n, P2865064158706506102.a n = A185787 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2865064158706506102.correct : P2865064158706506102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185787] [A185787.P2865064158706506102.f1, A185787.P2865064158706506102.a, A185787.P4731155673786348027.a] [A005476, A005476.P15608745038286327048.a]

end A185787

/-!
# A185788: Sum of the first k-1 numbers in the k-th column of the natural number array A000027, by antidiagonals.

The programs for A185788, the canonical program `A185788.P12793349720463774638` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185788 has offset 1).

The definition of A185788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A185788.P12793349720463774638

`ogf((2x+4x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185788

/-- `ogf((2x+4x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12793349720463774638.Spec : Prop :=
  ∀ n, P12793349720463774638.a n = A185788 (n + 1)

theorem P12793349720463774638.correct : P12793349720463774638.Spec := by
  intro n
  simp only [A185788, Nat.add_sub_cancel]

end A185788

/-! ## A185788.P148712462389868341

`n*(7*(n+1)²-11*(n+1)+6)/6`
-/

namespace A185788.P148712462389868341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((7 * (n + 1) ^ 2 : ℤ) - (11 * (n + 1) : ℤ) + 6) : ℚ) / 6

end

end A185788.P148712462389868341

namespace A185788

/-- `n*(7*(n+1)²-11*(n+1)+6)/6` -/
def P148712462389868341.Spec : Prop :=
  ∀ n, P148712462389868341.a n = (A185788 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P148712462389868341.correct : P148712462389868341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185788, Nat.add_sub_cancel, A185788.P148712462389868341.a, A185788.P12793349720463774638.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A185788

/-! ## A185788.P16577332023575832209

`C(2+n, 3)+n^3`
-/

namespace A185788.P16577332023575832209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + n) 3 + n ^ 3

end

end A185788.P16577332023575832209

namespace A185788

/-- `C(2+n, 3)+n^3` -/
def P16577332023575832209.Spec : Prop :=
  ∀ n, (P16577332023575832209.a n : ℤ) = A185788 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16577332023575832209.correct : P16577332023575832209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185788, Nat.add_sub_cancel, A185788.P16577332023575832209.a, A185788.P12793349720463774638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A185788

/-! ## A185788.P6506118347883465888

`∑[∑[or(n, n)]]+n^3`
-/

namespace A185788.P6506118347883465888
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 3

end

end A185788.P6506118347883465888

namespace A185788

/-- `∑[∑[or(n, n)]]+n^3` -/
def P6506118347883465888.Spec : Prop :=
  ∀ n, (P6506118347883465888.a n : ℤ) = A185788 (n + 1)

end A185788

/-! ## A185788.P585809689730258138

`Δ[C(n, 2)²]+∑[∑[n]]`
-/

namespace A185788.P585809689730258138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A185788.P585809689730258138

namespace A185788

/-- `Δ[C(n, 2)²]+∑[∑[n]]` -/
def P585809689730258138.Spec : Prop :=
  ∀ n, P585809689730258138.a n = A185788 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P585809689730258138.correct : P585809689730258138.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185788, Nat.add_sub_cancel, A185788.P585809689730258138.f1, A185788.P585809689730258138.f3, A185788.P585809689730258138.f2, A185788.P585809689730258138.a, A185788.P12793349720463774638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A185788

/-! ## A185788.P3588309758620897952

`(n+1)*n²+C(n, 3)`
-/

namespace A185788.P3588309758620897952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * n ^ 2 + Nat.choose n 3

end

end A185788.P3588309758620897952

namespace A185788

/-- `(n+1)*n²+C(n, 3)` -/
def P3588309758620897952.Spec : Prop :=
  ∀ n, (P3588309758620897952.a n : ℤ) = A185788 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3588309758620897952.correct : P3588309758620897952.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185788, Nat.add_sub_cancel, A185788.P3588309758620897952.a, A185788.P12793349720463774638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A185788

/-! ## A185788.P132289881532096240

`∑[7*C(n, 2)+n]+n`
-/

namespace A185788.P132289881532096240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose n 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A185788.P132289881532096240

namespace A185788

/-- `∑[7*C(n, 2)+n]+n` -/
def P132289881532096240.Spec : Prop :=
  ∀ n, (P132289881532096240.a n : ℤ) = A185788 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P132289881532096240.correct : P132289881532096240.Spec := by
  sequence_tactic Tactics.keepers_merged [A185788] [A185788.P132289881532096240.f1, A185788.P132289881532096240.a, A185788.P12793349720463774638.a] []

end A185788

/-! ## A185788.P7403727336341416394

`∑[∑[a(n-1)+7]]` with `a(0)=0, a(1)=2, a(2)=8`
-/

namespace A185788.P7403727336341416394
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 8] fun n f2 =>
  f2 (n - 1) + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185788.P7403727336341416394

namespace A185788

/-- `∑[∑[a(n-1)+7]]` -/
def P7403727336341416394.Spec : Prop :=
  ∀ n, (P7403727336341416394.a n : ℤ) = A185788 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7403727336341416394.correct : P7403727336341416394.Spec := by
  sequence_tactic Tactics.offset_window_closers [A185788] [A185788.P7403727336341416394.f2, A185788.P7403727336341416394.f1, A185788.P7403727336341416394.a, A185788.P12793349720463774638.a] []

end A185788

/-! ## A185788.P10833351546694289686

`n^3-∑[a(n-1)-n]` with `a(0)=0`
-/

namespace A185788.P10833351546694289686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A185788.P10833351546694289686

namespace A185788

/-- `n^3-∑[a(n-1)-n]` -/
def P10833351546694289686.Spec : Prop :=
  ∀ n, P10833351546694289686.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10833351546694289686.correct : P10833351546694289686.Spec := by
  sequence_tactic Tactics.keepers_merged [A185788] [A185788.P10833351546694289686.f1, A185788.P10833351546694289686.a, A185788.P12793349720463774638.a] []

end A185788

/-! ## A185788.P900631104924228431

`n^3+(n/2+1)*lcm(n, n+1)/3`
-/

namespace A185788.P900631104924228431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℚ) + ((n : ℚ) / 2 + 1) * (Nat.lcm n (n + 1) : ℚ) / 3

end

end A185788.P900631104924228431

namespace A185788

/-- `n^3+(n/2+1)*lcm(n, n+1)/3` -/
def P900631104924228431.Spec : Prop :=
  ∀ n, P900631104924228431.a n = (A185788 (n + 1) : ℚ)

end A185788

/-! ## A185788.P17848553401261855932

`A007584(n)+n`
-/

namespace A185788.P17848553401261855932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007584 n + (n : ℤ)

end

end A185788.P17848553401261855932

namespace A185788

/-- `A007584(n)+n` -/
def P17848553401261855932.Spec : Prop :=
  ∀ n, P17848553401261855932.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17848553401261855932.correct : P17848553401261855932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P17848553401261855932.a, A185788.P12793349720463774638.a] [A007584, A007584.P4702603288148869977.a]

end A185788

/-! ## A185788.P5219796390647055907

`∑[A389608(n)]-1`
-/

namespace A185788.P5219796390647055907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389608 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A185788.P5219796390647055907

namespace A185788

/-- `∑[A389608(n)]-1` -/
def P5219796390647055907.Spec : Prop :=
  ∀ n, P5219796390647055907.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5219796390647055907.correct : P5219796390647055907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P5219796390647055907.f1, A185788.P5219796390647055907.a, A185788.P12793349720463774638.a] [A389608, A389608.P13899346501261076921.a]

end A185788

/-! ## A185788.P1213921781906940820

`A255211(n)-n²`
-/

namespace A185788.P1213921781906940820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255211 n - (n ^ 2 : ℤ)

end

end A185788.P1213921781906940820

namespace A185788

/-- `A255211(n)-n²` -/
def P1213921781906940820.Spec : Prop :=
  ∀ n, P1213921781906940820.a n = A185788 (n + 1)

end A185788

/-! ## A185788.P3623971422217059389

`∑[A001106(n)]+n`
-/

namespace A185788.P3623971422217059389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A185788.P3623971422217059389

namespace A185788

/-- `∑[A001106(n)]+n` -/
def P3623971422217059389.Spec : Prop :=
  ∀ n, P3623971422217059389.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3623971422217059389.correct : P3623971422217059389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P3623971422217059389.f1, A185788.P3623971422217059389.a, A185788.P12793349720463774638.a] [A001106, A001106.P14394773760670510598.a]

end A185788

/-! ## A185788.P6270221195311405906

`A004126(n)+∑[n]`
-/

namespace A185788.P6270221195311405906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004126 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185788.P6270221195311405906

namespace A185788

/-- `A004126(n)+∑[n]` -/
def P6270221195311405906.Spec : Prop :=
  ∀ n, P6270221195311405906.a n = A185788 (n + 1)

end A185788

/-! ## A185788.P11834119419413992209

`A101165(n)-∑[n]`
-/

namespace A185788.P11834119419413992209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101165 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185788.P11834119419413992209

namespace A185788

/-- `A101165(n)-∑[n]` -/
def P11834119419413992209.Spec : Prop :=
  ∀ n, P11834119419413992209.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11834119419413992209.correct : P11834119419413992209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P11834119419413992209.f1, A185788.P11834119419413992209.a, A185788.P12793349720463774638.a] [A101165, A101165.P6282767770251905788.a]

end A185788

/-! ## A185788.P233400883530274019

`n/3*A389615(n)`
-/

namespace A185788.P233400883530274019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A389615 n : ℚ)

end

end A185788.P233400883530274019

namespace A185788

/-- `n/3*A389615(n)` -/
def P233400883530274019.Spec : Prop :=
  ∀ n, P233400883530274019.a n = (A185788 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P233400883530274019.correct : P233400883530274019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P233400883530274019.a, A185788.P12793349720463774638.a] [A389615, A389615.P17259956088823391134.a]

end A185788

/-! ## A185788.P962585165507323424

`n^3+A000292(n)`
-/

namespace A185788.P962585165507323424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) + A000292 n

end

end A185788.P962585165507323424

namespace A185788

/-- `n^3+A000292(n)` -/
def P962585165507323424.Spec : Prop :=
  ∀ n, P962585165507323424.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P962585165507323424.correct : P962585165507323424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P962585165507323424.a, A185788.P12793349720463774638.a] [A000292, A000292.P18322089543142633594.a]

end A185788

/-! ## A185788.P7843974426829149284

`A004068(n)+∑[n²]`
-/

namespace A185788.P7843974426829149284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004068 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A185788.P7843974426829149284

namespace A185788

/-- `A004068(n)+∑[n²]` -/
def P7843974426829149284.Spec : Prop :=
  ∀ n, P7843974426829149284.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7843974426829149284.correct : P7843974426829149284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P7843974426829149284.f1, A185788.P7843974426829149284.a, A185788.P12793349720463774638.a] [A004068, A004068.P10357954129654491446.a]

end A185788

/-! ## A185788.P8197820600332604734

`∑[A022264(n)]-n²`
-/

namespace A185788.P8197820600332604734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A185788.P8197820600332604734

namespace A185788

/-- `∑[A022264(n)]-n²` -/
def P8197820600332604734.Spec : Prop :=
  ∀ n, P8197820600332604734.a n = A185788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8197820600332604734.correct : P8197820600332604734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A185788] [A185788.P8197820600332604734.f1, A185788.P8197820600332604734.a, A185788.P12793349720463774638.a] [A022264, A022264.P2699644023608496467.a]

end A185788

/-!
# A185789: Number of (n+1)X(n+1) binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185789, there is no canonical definition to state claims against.
-/

/-! ## A185789.P11631373972999022608

`A185798(∑[4*n]+1)`
-/

namespace A185789.P11631373972999022608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185789.P11631373972999022608

/-! ## A185789.P1877562582257373765

`record[A185798(A330613(n+1))]`
-/

namespace A185789.P1877562582257373765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185789.P1877562582257373765

/-! ## A185789.P15229373705664802905

`record[gcd(A003285(2*n+1), A185798(n+1))]`
-/

namespace A185789.P15229373705664802905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003285 (2 * n + 1)) (A185798 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185789.P15229373705664802905

/-!
# A185790: Number of (n+1) X 2 binary arrays with no 2 X 2 subblock sum equal to any horizontal or vertical neighbor 2 X 2 subblock sum.

The programs for A185790, the canonical program `A185790.P1143439715729063618` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185790 has offset 1).

The definition of A185790 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185790.P1143439715729063618

`a(n-1)+4*a(n-3)+16*a(n-4)` with `a(0)=16, a(1)=40, a(2)=100, a(3)=260`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185790

/-- `a(n-1)+4*a(n-3)+16*a(n-4)` -/
def P1143439715729063618.Spec : Prop :=
  ∀ n, (P1143439715729063618.a n : ℤ) = A185790 (n + 1)

theorem P1143439715729063618.correct : P1143439715729063618.Spec := by
  intro n
  simp only [A185790, Nat.add_sub_cancel]

end A185790

/-! ## A185790.P6435068357672027904

`ogf((16+24x+60x^2+96x^3)/(1-x-4x^3-16x^4))`
-/

namespace A185790.P6435068357672027904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 24, 60, 96] [1, -1, 0, -4, -16] n

end

end A185790.P6435068357672027904

namespace A185790

/-- `ogf((16+24x+60x^2+96x^3)/(1-x-4x^3-16x^4))` -/
def P6435068357672027904.Spec : Prop :=
  ∀ n, P6435068357672027904.a n = A185790 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6435068357672027904.correct : P6435068357672027904.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A185790, Nat.add_sub_cancel, A185790.P6435068357672027904.a, A185790.P1143439715729063618.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A185790

/-! ## A185790.P9006171812335272208

`A185798(∑[n]+1)`
-/

namespace A185790.P9006171812335272208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185790.P9006171812335272208

namespace A185790

/-- `A185798(∑[n]+1)` -/
def P9006171812335272208.Spec : Prop :=
  ∀ n, P9006171812335272208.a n = A185790 (n + 1)

end A185790

/-! ## A185790.P12627473327857137513

`record[A185798(A106247(n))]`
-/

namespace A185790.P12627473327857137513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A106247 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185790.P12627473327857137513

namespace A185790

/-- `record[A185798(A106247(n))]` -/
def P12627473327857137513.Spec : Prop :=
  ∀ n, P12627473327857137513.a n = A185790 (n + 1)

end A185790

/-!
# A185791: Number of (n+1) X 3 binary arrays with no 2 X 2 subblock sum equal to any horizontal or vertical neighbor 2 X 2 subblock sum.

The programs for A185791, the canonical program `A185791.P15416552646020527306` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A185791 has offset 1).

The definition of A185791 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 252 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A185791.P15416552646020527306

`ogf((40+56x+48x^2+160x^3-256x^4)/(1-x-2x^2-16x^4+16x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A185791

/-- `ogf((40+56x+48x^2+160x^3-256x^4)/(1-x-2x^2-16x^4+16x^5))` -/
def P15416552646020527306.Spec : Prop :=
  ∀ n, P15416552646020527306.a n = A185791 (n + 1)

theorem P15416552646020527306.correct : P15416552646020527306.Spec := by
  intro n
  simp only [A185791, Nat.add_sub_cancel]

end A185791

/-! ## A185791.P12236465338435817341

`A185798(∑[n+1]+2)`
-/

namespace A185791.P12236465338435817341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A185791.P12236465338435817341

namespace A185791

/-- `A185798(∑[n+1]+2)` -/
def P12236465338435817341.Spec : Prop :=
  ∀ n, P12236465338435817341.a n = A185791 (n + 1)

end A185791

/-! ## A185791.P6345628789017189382

`record[A185798(A106247(n+2)-n)]`
-/

namespace A185791.P6345628789017189382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A106247 (n + 2) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185791.P6345628789017189382

namespace A185791

/-- `record[A185798(A106247(n+2)-n)]` -/
def P6345628789017189382.Spec : Prop :=
  ∀ n, P6345628789017189382.a n = A185791 (n + 1)

end A185791

/-! ## A185791.P7226331480209310631

`record[A010054(n)*A185798(n+2)]`
-/

namespace A185791.P7226331480209310631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A185798 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185791.P7226331480209310631

namespace A185791

/-- `record[A010054(n)*A185798(n+2)]` -/
def P7226331480209310631.Spec : Prop :=
  ∀ n, P7226331480209310631.a n = A185791 (n + 1)

end A185791

/-! ## A185791.P497564881338700252

`record[root(A185798(n+2), A059268(n))]`
-/

namespace A185791.P497564881338700252
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A185798 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185791.P497564881338700252

namespace A185791

/-- `record[root(A185798(n+2), A059268(n))]` -/
def P497564881338700252.Spec : Prop :=
  ∀ n, P497564881338700252.a n = (A185791 (n + 1) : ℝ)

end A185791

/-!
# A185792: Number of (n+1)X4 binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185792, there is no canonical definition to state claims against.
-/

/-! ## A185792.P6772784589358414769

`A185798(∑[n+2]+4)`
-/

namespace A185792.P6772784589358414769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A185792.P6772784589358414769

/-! ## A185792.P1859318549341105821

`record[A103452(n)*A185798(n+4)]`
-/

namespace A185792.P1859318549341105821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n * A185798 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185792.P1859318549341105821

/-! ## A185792.P610998463152786718

`record[A185798(n+4)/A193722(n+1)]`
-/

namespace A185792.P610998463152786718
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185798 (n + 4) : ℚ) / (A193722 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185792.P610998463152786718

/-!
# A185793: Number of (n+1)X5 binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185793, there is no canonical definition to state claims against.
-/

/-! ## A185793.P4338985689177084898

`A185798(∑[n+3]+7)`
-/

namespace A185793.P4338985689177084898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A185793.P4338985689177084898

/-!
# A185794: Number of (n+1)X6 binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185794, there is no canonical definition to state claims against.
-/

/-! ## A185794.P5503096425451164535

`A185798(∑[n+4]+11)`
-/

namespace A185794.P5503096425451164535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A185794.P5503096425451164535

/-!
# A185795: Number of (n+1)X7 binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185795, there is no canonical definition to state claims against.
-/

/-! ## A185795.P6102833014818027933

`A185798(A374007(n+1))`
-/

namespace A185795.P6102833014818027933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A374007 (n + 1)).toNat

end

end A185795.P6102833014818027933

/-!
# A185796: Number of (n+1)X8 binary arrays with no 2X2 subblock sum equal to any horizontal or vertical neighbor 2X2 subblock sum.

The programs for A185796, there is no canonical definition to state claims against.
-/

/-! ## A185796.P16402521769974822849

`A185798(A374008(n+1))`
-/

namespace A185796.P16402521769974822849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A374008 (n + 1)).toNat

end

end A185796.P16402521769974822849

/-!
# A185797: Number of (n+1) X 9 binary arrays with no 2 X 2 subblock sum equal to any horizontal or vertical neighbor 2 X 2 subblock sum.

The programs for A185797, there is no canonical definition to state claims against.
-/

/-! ## A185797.P9326511424444674678

`A185798(A374009(n+1))`
-/

namespace A185797.P9326511424444674678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185798 (A374009 (n + 1)).toNat

end

end A185797.P9326511424444674678

/-!
# A185799: Number of (n+1) X 2 0..3 arrays with every 2 X 2 subblock trace equal to some horizontal or vertical neighbor 2 X 2 subblock trace.

The programs for A185799, there is no canonical definition to state claims against.
-/

/-! ## A185799.P15444199152478424162

`A185807(∑[n]+1)`
-/

namespace A185799.P15444199152478424162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185807 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185799.P15444199152478424162

/-! ## A185799.P17676734722440351231

`A186923(∑[n]+1)`
-/

namespace A185799.P17676734722440351231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186923 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A185799.P17676734722440351231

/-! ## A185799.P14006907887627230567

`record[gcd(A002262(n), A185807(n+1))]`
-/

namespace A185799.P14006907887627230567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A185807 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185799.P14006907887627230567

/-! ## A185799.P11432599877580461938

`record[(1-A004247(n))*A185807(n+1)]`
-/

namespace A185799.P11432599877580461938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A004247 n) * A185807 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A185799.P11432599877580461938

