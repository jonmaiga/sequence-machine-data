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
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A238203: Squares s such that s^2+s+41 is prime.

The programs for A238203, there is no canonical definition to state claims against.
-/

/-! ## A238203.P1700652511078208373

`∩[A056561(n+2), n²]`
-/

namespace A238203.P1700652511078208373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A238203.P1700652511078208373

/-! ## A238203.P16648131304180292364

`filter[A056561(n+2), A010052(#)]`
-/

namespace A238203.P16648131304180292364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010052 (f1 j).toNat = 1) n)

end

end A238203.P16648131304180292364

/-! ## A238203.P17012315217911128401

`record[A058933(A135764(n+1))²]`
-/

namespace A238203.P17012315217911128401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A135764 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238203.P17012315217911128401

/-! ## A238203.P3281984780684617194

`A000290(record[A058933(A135764(n+1))])`
-/

namespace A238203.P3281984780684617194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A135764 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A238203.P3281984780684617194

/-! ## A238203.P10027894772170072939

`record[A058933(A135764(n+1))]^(A057427(n)+1)`
-/

namespace A238203.P10027894772170072939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A135764 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) ^ (A057427 n + 1 : ℤ)

end

end A238203.P10027894772170072939

/-!
# A238204: Even numbers n such that the difference with the preceding prime is prime.

The programs for A238204, the canonical program `A238204.P8101858339685720932` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238204 has offset 1).

The definition of A238204 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238204.P3106980245826460319

`eq[2, gcd(n, A175078(n+1))]`
-/

namespace A238204.P3106980245826460319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A175078 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P3106980245826460319

namespace A238204

/-- `eq[2, gcd(n, A175078(n+1))]` -/
def P3106980245826460319.Spec : Prop :=
  ∀ n, (P3106980245826460319.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P8101858339685720932

`2*eq[2, A175078(2*n+1)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A238204

/-- `2*eq[2, A175078(2*n+1)]` -/
def P8101858339685720932.Spec : Prop :=
  ∀ n, (P8101858339685720932.a n : ℤ) = A238204 (n + 1)

theorem P8101858339685720932.correct : P8101858339685720932.Spec := by
  intro n
  simp only [A238204, Nat.add_sub_cancel]

end A238204

/-! ## A238204.P2326213792190979781

`eq[2, a(A064722(n))+1]` with `a(0)=0, a(1)=-22, a(2)=21`
-/

namespace A238204.P2326213792190979781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, -22, 21] fun n f2 =>
  f2 (A064722 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A238204.P2326213792190979781

namespace A238204

/-- `eq[2, a(A064722(n))+1]` -/
def P2326213792190979781.Spec : Prop :=
  ∀ n, (P2326213792190979781.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P12832019454998480109

`lt[(a(n-A007917(n))-1)², 1]` with `a(0)=2, a(1)=3, a(2)=4`
-/

namespace A238204.P12832019454998480109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 4] fun n f1 =>
  (f1 ((n : ℤ) - A007917 n).toNat - 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238204.P12832019454998480109

namespace A238204

/-- `lt[(a(n-A007917(n))-1)², 1]` -/
def P12832019454998480109.Spec : Prop :=
  ∀ n, (P12832019454998480109.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P2556106932352174666

`eq[A010717(n), A059964(n+1)]`
-/

namespace A238204.P2556106932352174666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010717 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059964 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P2556106932352174666

namespace A238204

/-- `eq[A010717(n), A059964(n+1)]` -/
def P2556106932352174666.Spec : Prop :=
  ∀ n, (P2556106932352174666.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P6899918711402749954

`eq[A010719(n), A059964(n+1)]`
-/

namespace A238204.P6899918711402749954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010719 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059964 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P6899918711402749954

namespace A238204

/-- `eq[A010719(n), A059964(n+1)]` -/
def P6899918711402749954.Spec : Prop :=
  ∀ n, (P6899918711402749954.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P13282344071036915572

`eq[A010720(n), A059964(n+1)]`
-/

namespace A238204.P13282344071036915572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010720 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059964 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P13282344071036915572

namespace A238204

/-- `eq[A010720(n), A059964(n+1)]` -/
def P13282344071036915572.Spec : Prop :=
  ∀ n, (P13282344071036915572.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P9216979375891655834

`eq[A010694(n), A175078(n+1)]`
-/

namespace A238204.P9216979375891655834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010694 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P9216979375891655834

namespace A238204

/-- `eq[A010694(n), A175078(n+1)]` -/
def P9216979375891655834.Spec : Prop :=
  ∀ n, (P9216979375891655834.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P9997460854984128108

`eq[A010695(n), A175078(n+1)]`
-/

namespace A238204.P9997460854984128108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010695 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P9997460854984128108

namespace A238204

/-- `eq[A010695(n), A175078(n+1)]` -/
def P9997460854984128108.Spec : Prop :=
  ∀ n, (P9997460854984128108.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P234789735072444621

`eq[A010696(n), A175078(n+1)]`
-/

namespace A238204.P234789735072444621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010696 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P234789735072444621

namespace A238204

/-- `eq[A010696(n), A175078(n+1)]` -/
def P234789735072444621.Spec : Prop :=
  ∀ n, (P234789735072444621.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P17336607904217751744

`eq[A010697(n), A175078(n+1)]`
-/

namespace A238204.P17336607904217751744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010697 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P17336607904217751744

namespace A238204

/-- `eq[A010697(n), A175078(n+1)]` -/
def P17336607904217751744.Spec : Prop :=
  ∀ n, (P17336607904217751744.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P12498682536363625237

`eq[A010698(n), A175078(n+1)]`
-/

namespace A238204.P12498682536363625237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010698 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P12498682536363625237

namespace A238204

/-- `eq[A010698(n), A175078(n+1)]` -/
def P12498682536363625237.Spec : Prop :=
  ∀ n, (P12498682536363625237.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P14106423110075200445

`eq[A010699(n), A175078(n+1)]`
-/

namespace A238204.P14106423110075200445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010699 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P14106423110075200445

namespace A238204

/-- `eq[A010699(n), A175078(n+1)]` -/
def P14106423110075200445.Spec : Prop :=
  ∀ n, (P14106423110075200445.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P3622825436556905769

`eq[A010700(n), A175078(n+1)]`
-/

namespace A238204.P3622825436556905769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P3622825436556905769

namespace A238204

/-- `eq[A010700(n), A175078(n+1)]` -/
def P3622825436556905769.Spec : Prop :=
  ∀ n, (P3622825436556905769.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P5736665055947659792

`eq[A106469(n), A175078(n+1)]`
-/

namespace A238204.P5736665055947659792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106469 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P5736665055947659792

namespace A238204

/-- `eq[A106469(n), A175078(n+1)]` -/
def P5736665055947659792.Spec : Prop :=
  ∀ n, (P5736665055947659792.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P455541400312610907

`eq[A113683(n), A175078(n+1)]`
-/

namespace A238204.P455541400312610907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113683 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P455541400312610907

namespace A238204

/-- `eq[A113683(n), A175078(n+1)]` -/
def P455541400312610907.Spec : Prop :=
  ∀ n, (P455541400312610907.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P16948305895403515886

`eq[A133265(n), A175078(n+1)]`
-/

namespace A238204.P16948305895403515886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P16948305895403515886

namespace A238204

/-- `eq[A133265(n), A175078(n+1)]` -/
def P16948305895403515886.Spec : Prop :=
  ∀ n, (P16948305895403515886.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P2706114016526140750

`eq[A175078(n+1), A266256(n)]`
-/

namespace A238204.P2706114016526140750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266256 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P2706114016526140750

namespace A238204

/-- `eq[A175078(n+1), A266256(n)]` -/
def P2706114016526140750.Spec : Prop :=
  ∀ n, (P2706114016526140750.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P9076794204923442536

`eq[A175078(n+1), A266662(n)]`
-/

namespace A238204.P9076794204923442536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266662 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P9076794204923442536

namespace A238204

/-- `eq[A175078(n+1), A266662(n)]` -/
def P9076794204923442536.Spec : Prop :=
  ∀ n, (P9076794204923442536.a n : ℤ) = A238204 (n + 1)

end A238204

/-! ## A238204.P15223638480413153537

`eq[A175078(n+1), A266722(n)]`
-/

namespace A238204.P15223638480413153537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266722 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238204.P15223638480413153537

namespace A238204

/-- `eq[A175078(n+1), A266722(n)]` -/
def P15223638480413153537.Spec : Prop :=
  ∀ n, (P15223638480413153537.a n : ℤ) = A238204 (n + 1)

end A238204

/-!
# A238206: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(0,k) is A007494(k) and T(n,k) = 3*T(n-1,k) + 1 for n>0.

The programs for A238206, there is no canonical definition to state claims against.
-/

/-! ## A238206.P15696525562741275881

`(3+3^(col(n)+1)*(2*floor(3*(row(n)-col(n)+1)/2)-1))/6-1`
-/

namespace A238206.P15696525562741275881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 + (3 ^ (SequenceMachineLib.triCol n + 1) : ℤ) * (2 * ⌊(3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) : ℚ) / 2⌋ - 1) : ℚ) / 6 - 1

end

end A238206.P15696525562741275881

/-! ## A238206.P8874833642343408490

`A254051(1+n)-1`
-/

namespace A238206.P8874833642343408490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254051 (1 + n) - 1

end

end A238206.P8874833642343408490

/-! ## A238206.P5757089824451055626

`floor(A135765(1+n)/2)`
-/

namespace A238206.P5757089824451055626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A135765 (1 + n) : ℚ) / 2⌋

end

end A238206.P5757089824451055626

/-! ## A238206.P9154959165971972280

`(A135765(n+1)-1)/2`
-/

namespace A238206.P9154959165971972280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135765 (n + 1) - 1 : ℚ) / 2

end

end A238206.P9154959165971972280

/-! ## A238206.P16955031866494431687

`A191450(∑[char[∑[n]]]²-n)-1`
-/

namespace A238206.P16955031866494431687
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191450 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n) - 1

end

end A238206.P16955031866494431687

/-! ## A238206.P15414735512118977701

`-xor(A254051(-xor(n, -1))-2, -1)`
-/

namespace A238206.P15414735512118977701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A254051 (-Int.xor (n : ℤ) (-1)).toNat - 2) (-1)

end

end A238206.P15414735512118977701

/-! ## A238206.P10385968680644353857

`A108228(A254053(n+1))`
-/

namespace A238206.P10385968680644353857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108228 (A254053 (n + 1)).toNat

end

end A238206.P10385968680644353857

/-! ## A238206.P9629766865363803911

`A014682(A135765(n+1)-1)`
-/

namespace A238206.P9629766865363803911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A135765 (n + 1) - 1).toNat

end

end A238206.P9629766865363803911

/-! ## A238206.P14823663240223819533

`A135765(n+1)%A254051(n+1)`
-/

namespace A238206.P14823663240223819533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135765 (n + 1)) (A254051 (n + 1))

end

end A238206.P14823663240223819533

/-! ## A238206.P1271177958431144414

`fo[A254052(n+1)-1]`
-/

namespace A238206.P1271177958431144414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254052 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A238206.P1271177958431144414

/-!
# A238207: Square array T(n,k), n>=0, k>=0, read by antidiagonals, where T(0,k) is A032766(k) and T(n,k) = 3*T(n-1,k) + 2 for n>0.

The programs for A238207, there is no canonical definition to state claims against.
-/

/-! ## A238207.P8373664903714277522

`floor((3*(row(n)-col(n)+1)-1)/2)*3^col(n)-1`
-/

namespace A238207.P8373664903714277522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1 : ℚ) / 2⌋ * (3 ^ SequenceMachineLib.triCol n : ℤ) - 1

end

end A238207.P8373664903714277522

/-! ## A238207.P15904790622803782512

`A141396(n)-1`
-/

namespace A238207.P15904790622803782512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141396 n - 1

end

end A238207.P15904790622803782512

/-! ## A238207.P2452000488334288376

`A191449(A061579(n)+1)-1`
-/

namespace A238207.P2452000488334288376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191449 (A061579 n + 1).toNat - 1

end

end A238207.P2452000488334288376

/-! ## A238207.P15482251299360863476

`A023443(A141396(n))`
-/

namespace A238207.P15482251299360863476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A141396 n).toNat

end

end A238207.P15482251299360863476

/-!
# A238208: The total number of 1's in all partitions of n into an odd number of distinct parts.

The programs for A238208, there is no canonical definition to state claims against.
-/

/-! ## A238208.P11248587835749779888

`A096765(n)-A238215(n)`
-/

namespace A238208.P11248587835749779888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096765 n - A238215 n

end

end A238208.P11248587835749779888

/-! ## A238208.P9402587344859035376

`A238215(n)+A078616(abs(A024000(n)))`
-/

namespace A238208.P9402587344859035376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238215 n + A078616 |A024000 n|.toNat

end

end A238208.P9402587344859035376

/-! ## A238208.P2156886199523090483

`A000009(n)-(A238215(n)+A025147(n))`
-/

namespace A238208.P2156886199523090483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - (A238215 n + A025147 n)

end

end A238208.P2156886199523090483

/-! ## A238208.P10426425517240464619

`A078616(n)+A238215(n)-A010815(n)`
-/

namespace A238208.P10426425517240464619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078616 n + (A238215 n - A010815 n)

end

end A238208.P10426425517240464619

/-! ## A238208.P17485759728176737001

`A067659(n)-A238215(n+1)`
-/

namespace A238208.P17485759728176737001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 n - A238215 (n + 1)

end

end A238208.P17485759728176737001

/-! ## A238208.P13307861469740846663

`A067659(n)-Δ[A238215(n)]-A238215(n)`
-/

namespace A238208.P13307861469740846663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 n - (f1 (n + 1) - f1 n) - A238215 n

end

end A238208.P13307861469740846663

/-! ## A238208.P11925957688581529658

`A264403(A027379(n))-A238215(n)`
-/

namespace A238208.P11925957688581529658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264403 (A027379 n).toNat - A238215 n

end

end A238208.P11925957688581529658

/-! ## A238208.P16139356441066484883

`A238450(A117950(n)-A133263(n))`
-/

namespace A238208.P16139356441066484883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (A117950 n - A133263 n).toNat

end

end A238208.P16139356441066484883

/-!
# A238209: The total number of 2's in all partitions of n into an odd number of distinct parts.

The programs for A238209, there is no canonical definition to state claims against.
-/

/-! ## A238209.P3826250375090666865

`A067659(n)-A238217(n+2)`
-/

namespace A238209.P3826250375090666865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 n - A238217 (n + 2)

end

end A238209.P3826250375090666865

/-! ## A238209.P13315204631295767159

`A000009(n)-A067661(n)-A238217(n+2)`
-/

namespace A238209.P13315204631295767159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A067661 n - A238217 (n + 2)

end

end A238209.P13315204631295767159

/-! ## A238209.P17923055994431315860

`A067661(n)-A010815(n)-A238217(n+2)`
-/

namespace A238209.P17923055994431315860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - A010815 n - A238217 (n + 2)

end

end A238209.P17923055994431315860

/-! ## A238209.P2915758154385019541

`A238215(n+1)+A238208(n)-A238217(n+2)`
-/

namespace A238209.P2915758154385019541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238215 (n + 1) + A238208 n - A238217 (n + 2)

end

end A238209.P2915758154385019541

/-! ## A238209.P16634651567869382913

`A035457(2*n)-A067661(n)-A238217(n+2)`
-/

namespace A238209.P16634651567869382913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n) - A067661 n - A238217 (n + 2)

end

end A238209.P16634651567869382913

/-! ## A238209.P17841547954407657906

`A015716(A152948(n+1))-A238217(n)`
-/

namespace A238209.P17841547954407657906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015716 (A152948 (n + 1)).toNat - A238217 n

end

end A238209.P17841547954407657906

/-! ## A238209.P6906326250254499695

`A238450(C(n, 2)+2)`
-/

namespace A238209.P6906326250254499695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (Nat.choose n 2 + 2)

end

end A238209.P6906326250254499695

/-! ## A238209.P1030995121705970683

`A238450(A089071(n+1))%(n+1)²`
-/

namespace A238209.P1030995121705970683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238450 (A089071 (n + 1)).toNat) ((n + 1) ^ 2 : ℤ)

end

end A238209.P1030995121705970683

/-!
# A238210: The total number of 3's in all partitions of n into an odd number of distinct parts.

The programs for A238210, there is no canonical definition to state claims against.
-/

/-! ## A238210.P4400443450770117157

`A067659(n)-A238218(n+3)`
-/

namespace A238210.P4400443450770117157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 n - A238218 (n + 3)

end

end A238210.P4400443450770117157

/-! ## A238210.P11620223983945337428

`A238450(∑[abs(1-(char[2]+n))]+1)`
-/

namespace A238210.P11620223983945337428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (((if ∃ j, f2 j = n then 1 else 0) + n : ℕ) : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A238210.P11620223983945337428

/-! ## A238210.P11479988593750478852

`A238450(A152949(1+n))%A000041(n)`
-/

namespace A238210.P11479988593750478852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238450 (A152949 (1 + n)).toNat) (A000041 n)

end

end A238210.P11479988593750478852

/-! ## A238210.P2385008428667580912

`A238450(A152949(n+1))-A170867(n)%3`
-/

namespace A238210.P2385008428667580912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (A152949 (n + 1)).toNat - Int.tmod (A170867 n) 3

end

end A238210.P2385008428667580912

/-! ## A238210.P16905691839996812202

`A238450(A152949(n+1))-A000007(A327968(n))`
-/

namespace A238210.P16905691839996812202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (A152949 (n + 1)).toNat - A000007 (A327968 n).toNat

end

end A238210.P16905691839996812202

/-!
# A238211: The total number of 4's in all partitions of n into an odd number of distinct parts.

The programs for A238211, there is no canonical definition to state claims against.
-/

/-! ## A238211.P5443377298039276602

`A238450(∑[n-1]+5)`
-/

namespace A238211.P5443377298039276602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (∑ j ∈ Finset.range (n + 1), f1 j + 5).toNat

end

end A238211.P5443377298039276602

/-!
# A238212: The total number of 5's in all partitions of n into an odd number of distinct parts.

The programs for A238212, there is no canonical definition to state claims against.
-/

/-! ## A238212.P2847455446220485854

`A238450(A288937(2+n))`
-/

namespace A238212.P2847455446220485854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238450 (A288937 (2 + n)).toNat

end

end A238212.P2847455446220485854

/-!
# A238215: The total number of 1's in all partitions of n into an even number of distinct parts.

The programs for A238215, there is no canonical definition to state claims against.
-/

/-! ## A238215.P11261871274138841465

`A096765(n)-A238208(n)`
-/

namespace A238215.P11261871274138841465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096765 n - A238208 n

end

end A238215.P11261871274138841465

/-! ## A238215.P5685760992688744152

`A067661(n)-A238208(n+1)`
-/

namespace A238215.P5685760992688744152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - A238208 (n + 1)

end

end A238215.P5685760992688744152

/-! ## A238215.P9448506722468891065

`A238208(n)-A078616(abs(A024000(n)))`
-/

namespace A238215.P9448506722468891065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238208 n - A078616 |A024000 n|.toNat

end

end A238215.P9448506722468891065

/-! ## A238215.P17261858083231153510

`A000009(n)-(A238208(n)+A025147(n))`
-/

namespace A238215.P17261858083231153510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - (A238208 n + A025147 n)

end

end A238215.P17261858083231153510

/-! ## A238215.P1591186287037103223

`A067661(n)-Δ[A238208(n)]-A238208(n)`
-/

namespace A238215.P1591186287037103223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - (f1 (n + 1) - f1 n) - A238208 n

end

end A238215.P1591186287037103223

/-! ## A238215.P11397000302926289469

`A000009(n)-(A238208(n+1)+A067659(n))`
-/

namespace A238215.P11397000302926289469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - (A238208 (n + 1) + A067659 n)

end

end A238215.P11397000302926289469

/-! ## A238215.P12043404535970817927

`A032303(n)-(A238208(n)+A000009(n))`
-/

namespace A238215.P12043404535970817927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032303 n - (A238208 n + A000009 n)

end

end A238215.P12043404535970817927

/-! ## A238215.P4412054392532199517

`(A032303(n)-A238208(n))%A081360(n)`
-/

namespace A238215.P4412054392532199517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032303 n - A238208 n) (A081360 n)

end

end A238215.P4412054392532199517

/-! ## A238215.P14394562927412102780

`A264403(A027379(n))-A238208(n)`
-/

namespace A238215.P14394562927412102780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264403 (A027379 n).toNat - A238208 n

end

end A238215.P14394562927412102780

/-! ## A238215.P12505286268054991574

`A238451(C(n, 2)+1)`
-/

namespace A238215.P12505286268054991574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238451 (Nat.choose n 2 + 1)

end

end A238215.P12505286268054991574

/-!
# A238216: Starting with a(1) = 3, a(2) = 5, a(n+1) is the smallest prime number greater than the previous term a(n) such that there exists k satisfying 1<=k<n, a(n+1) = 2*a(n) + a(k).

The programs for A238216, there is no canonical definition to state claims against.
-/

/-! ## A238216.P13576663638832287950

`A063905(A057819(n))`
-/

namespace A238216.P13576663638832287950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063905 (A057819 n).toNat

end

end A238216.P13576663638832287950

/-! ## A238216.P10755706174940920614

`A175944(A228755(n+1))`
-/

namespace A238216.P10755706174940920614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175944 (A228755 (n + 1)).toNat

end

end A238216.P10755706174940920614

/-! ## A238216.P16060107669760323188

`A389810(A199581(n+1))`
-/

namespace A238216.P16060107669760323188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389810 (A199581 (n + 1)).toNat

end

end A238216.P16060107669760323188

/-!
# A238217: The total number of 2's in all partitions of n into an even number of distinct parts.

The programs for A238217, there is no canonical definition to state claims against.
-/

/-! ## A238217.P15163464567957605791

`A067661(n)-A238209(n+2)`
-/

namespace A238217.P15163464567957605791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - A238209 (n + 2)

end

end A238217.P15163464567957605791

/-! ## A238217.P8540981355587226072

`A067659(n)+A010815(n)-A238209(n+2)`
-/

namespace A238217.P8540981355587226072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067659 n + A010815 n - A238209 (n + 2)

end

end A238217.P8540981355587226072

/-! ## A238217.P2354701490412311999

`abs(A081360(n))-A067659(n)-A238209(n+2)`
-/

namespace A238217.P2354701490412311999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A067659 n - A238209 (n + 2)

end

end A238217.P2354701490412311999

/-! ## A238217.P3434421747622095563

`A238215(n)+A238208(n+1)-A238209(n+2)`
-/

namespace A238217.P3434421747622095563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238215 n + A238208 (n + 1) - A238209 (n + 2)

end

end A238217.P3434421747622095563

/-! ## A238217.P17613502317894436235

`A007706(n)+A067659(n)-1-A238209(n+2)`
-/

namespace A238217.P17613502317894436235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007706 n + (A067659 n - 1) - A238209 (n + 2)

end

end A238217.P17613502317894436235

/-! ## A238217.P14410017376265617910

`A015716(∑[abs(1-n)]+1)-A238209(n)`
-/

namespace A238217.P14410017376265617910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015716 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - A238209 n

end

end A238217.P14410017376265617910

/-! ## A238217.P8742166818043355876

`A238451(C(n, 2)+2)`
-/

namespace A238217.P8742166818043355876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238451 (Nat.choose n 2 + 2)

end

end A238217.P8742166818043355876

/-!
# A238219: The total number of 4's in all partitions of n into an even number of distinct parts.

The programs for A238219, there is no canonical definition to state claims against.
-/

/-! ## A238219.P2248304485315690408

`A067661(n)-A238211(n+4)`
-/

namespace A238219.P2248304485315690408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - A238211 (n + 4)

end

end A238219.P2248304485315690408

/-!
# A238220: The total number of 5's in all partitions of n into an even number of distinct parts.

The programs for A238220, there is no canonical definition to state claims against.
-/

/-! ## A238220.P6861354405505684222

`A067661(n)-A238212(n+5)`
-/

namespace A238220.P6861354405505684222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 n - A238212 (n + 5)

end

end A238220.P6861354405505684222

/-!
# A238221: The total number of 6's in all partitions of n into an even number of distinct parts.

The programs for A238221, there is no canonical definition to state claims against.
-/

/-! ## A238221.P17455311960137238334

`A294234(lt[A222456(2*(n+2)), A000217(n)])`
-/

namespace A238221.P17455311960137238334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222456 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294234 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238221.P17455311960137238334

/-!
# A238222: Numbers m with property that m^2 + (m+1)^2 and (m+1)^2 + (m+2)^2 are prime.

The programs for A238222, there is no canonical definition to state claims against.
-/

/-! ## A238222.P17319921584257840167

`A109306(1+n)-1`
-/

namespace A238222.P17319921584257840167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109306 (1 + n) - 1

end

end A238222.P17319921584257840167

/-! ## A238222.P11201408816470905110

`sqrt(A075577(1+n))-1`
-/

namespace A238222.P11201408816470905110
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075577 (1 + n) : ℝ) - 1

end

end A238222.P11201408816470905110

/-! ## A238222.P8404820155990027084

`root(A075577(n+1), 2)-1`
-/

namespace A238222.P8404820155990027084
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A075577 (n + 1) : ℝ) ^ (1 / (2 : ℝ)) - 1

end

end A238222.P8404820155990027084

/-! ## A238222.P11751944530510109929

`∩[A027861(n+1)-1, A027861(n+1)]`
-/

namespace A238222.P11751944530510109929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027861 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027861 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238222.P11751944530510109929

/-! ## A238222.P12820255682317171467

`A027861(eq[1, A027861(n+2)-A027861(n+1)]+1)`
-/

namespace A238222.P12820255682317171467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027861 (n + 2) - A027861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027861 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A238222.P12820255682317171467

/-! ## A238222.P236476097639706629

`A023443(A109306(n+1))`
-/

namespace A238222.P236476097639706629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A109306 (n + 1)).toNat

end

end A238222.P236476097639706629

/-! ## A238222.P17173705901949306193

`eq[A278244(n+1)², A028949(n+2)]`
-/

namespace A238222.P17173705901949306193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278244 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028949 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238222.P17173705901949306193

/-! ## A238222.P14867670121339148295

`A027861(A176796(n+1))`
-/

namespace A238222.P14867670121339148295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027861 (A176796 (n + 1)).toNat

end

end A238222.P14867670121339148295

/-!
# A238226: Numbers k such that if x = sigma(k) + tau(k) - k then k = sigma(x) + tau(x) - x.

The programs for A238226, there is no canonical definition to state claims against.
-/

/-! ## A238226.P9230916557855557483

`and(A007522(A151253(n)), A083874(n+1))`
-/

namespace A238226.P9230916557855557483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007522 (A151253 n).toNat) (A083874 (n + 1))

end

end A238226.P9230916557855557483

/-!
# A238228: Numbers n such that if x=sigma(n)+phi(n)-tau(n)-n then n=sigma(x)+phi(x)-tau(x)-x.

The programs for A238228, there is no canonical definition to state claims against.
-/

/-! ## A238228.P13073954559050593152

`A187572(A173900(n+2))`
-/

namespace A238228.P13073954559050593152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187572 (A173900 (n + 2)).toNat

end

end A238228.P13073954559050593152

/-!
# A238229: Numbers n such that if x = sigma(n)-phi(n)+tau(n)-n then n = sigma(x)-phi(x)+tau(x)-x.

The programs for A238229, there is no canonical definition to state claims against.
-/

/-! ## A238229.P18408052683563975686

`A157936(A389373(n+1))`
-/

namespace A238229.P18408052683563975686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157936 (A389373 (n + 1)).toNat

end

end A238229.P18408052683563975686

/-!
# A238234: Decimal expansion of the alternating sum 1/p(1) - 1/(p(2)*p(3)) + 1/(p(4)*p(5)*p(6)) - 1/(p(7)*p(8)*p(9)*p(10)) + ..., where p(n) is the n-th prime.

The programs for A238234, there is no canonical definition to state claims against.
-/

/-! ## A238234.P39613470395972595

`9-A139396(n)`
-/

namespace A238234.P39613470395972595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A139396 n

end

end A238234.P39613470395972595

/-!
# A238235: Numerators of Euler twin numbers Et(n).

The programs for A238235, there is no canonical definition to state claims against.
-/

/-! ## A238235.P15926876759427886386

`(-1)^n*A326485(C(n, 2))`
-/

namespace A238235.P15926876759427886386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A326485 (Nat.choose n 2)

end

end A238235.P15926876759427886386

/-! ## A238235.P11322476671318095881

`A227577(∑[comp[2*5^n]])`
-/

namespace A238235.P11322476671318095881
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * 5 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227577 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A238235.P11322476671318095881

/-!
# A238236: Expansion of (1-x-x^2)/((x-1)*(x^3+3*x^2+2*x-1)).

The programs for A238236, the canonical program `A238236.P1283638884859121636` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238236 has offset 0).

The definition of A238236 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^2)/(1-3x-x^2+2x^3+x^4))` (program `A238236.P1283638884859121636`, by `A238236.P1283638884859121636.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238236.P1283638884859121636

`ogf((1-x-x^2)/(1-3x-x^2+2x^3+x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238236

/-- `ogf((1-x-x^2)/(1-3x-x^2+2x^3+x^4))` -/
def P1283638884859121636.Spec : Prop :=
  ∀ n, P1283638884859121636.a n = A238236 n

theorem P1283638884859121636.correct : P1283638884859121636.Spec := by
  intro n
  simp only [A238236]

end A238236

/-! ## A238236.P16793881245254951690

`3*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=18`
-/

namespace A238236.P16793881245254951690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6, 18] fun n a =>
  3 * a (n - 1) + a (n - 2) - 2 * a (n - 3) - a (n - 4)

end

end A238236.P16793881245254951690

namespace A238236

/-- `3*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` -/
def P16793881245254951690.Spec : Prop :=
  ∀ n, P16793881245254951690.a n = A238236 n

/-- Found by the tactic `generating_function`. -/
theorem P16793881245254951690.correct : P16793881245254951690.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238236, Nat.add_sub_cancel, A238236.P16793881245254951690.a, A238236.P1283638884859121636.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238236

/-! ## A238236.P10005588932044668388

`A060945(2*n)`
-/

namespace A238236.P10005588932044668388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060945 (2 * n)

end

end A238236.P10005588932044668388

namespace A238236

/-- `A060945(2*n)` -/
def P10005588932044668388.Spec : Prop :=
  ∀ n, P10005588932044668388.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10005588932044668388.correct : P10005588932044668388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P10005588932044668388.a, A238236.P1283638884859121636.a] [A060945, A060945.P2960536356123340732.a]

end A238236

/-! ## A238236.P17586662444639499851

`∑[ogf((-1+x+x^2)/(-1+2x+3x^2+x^3))]`
-/

namespace A238236.P17586662444639499851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -2, -3, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P17586662444639499851

namespace A238236

/-- `∑[ogf((-1+x+x^2)/(-1+2x+3x^2+x^3))]` -/
def P17586662444639499851.Spec : Prop :=
  ∀ n, P17586662444639499851.a n = A238236 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17586662444639499851.correct : P17586662444639499851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238236, Nat.add_sub_cancel, A238236.P17586662444639499851.f1, A238236.P17586662444639499851.a, A238236.P1283638884859121636.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -1] [1, -3, -1, 2, 1] [1] [1, -3, -1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -1] [1, -2, -3, -1] [1] [1, -2, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238236

/-! ## A238236.P340274923872223632

`∑[A099098(n)]`
-/

namespace A238236.P340274923872223632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099098 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P340274923872223632

namespace A238236

/-- `∑[A099098(n)]` -/
def P340274923872223632.Spec : Prop :=
  ∀ n, P340274923872223632.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P340274923872223632.correct : P340274923872223632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P340274923872223632.f1, A238236.P340274923872223632.a, A238236.P1283638884859121636.a] [A099098, A099098.P4713977623303336351.a]

end A238236

/-! ## A238236.P12042254905507968650

`A181532(Δ[n²])`
-/

namespace A238236.P12042254905507968650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181532 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A238236.P12042254905507968650

namespace A238236

/-- `A181532(Δ[n²])` -/
def P12042254905507968650.Spec : Prop :=
  ∀ n, P12042254905507968650.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12042254905507968650.correct : P12042254905507968650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P12042254905507968650.f1, A238236.P12042254905507968650.a, A238236.P1283638884859121636.a] [A181532, A181532.P8256754799338210500.a]

end A238236

/-! ## A238236.P5313881203375890092

`∑[A182097(4*n)]`
-/

namespace A238236.P5313881203375890092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P5313881203375890092

namespace A238236

/-- `∑[A182097(4*n)]` -/
def P5313881203375890092.Spec : Prop :=
  ∀ n, P5313881203375890092.a n = A238236 n

end A238236

/-! ## A238236.P15993114422154695455

`∑[A005251(Δ[n²])]`
-/

namespace A238236.P15993114422154695455
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P15993114422154695455

namespace A238236

/-- `∑[A005251(Δ[n²])]` -/
def P15993114422154695455.Spec : Prop :=
  ∀ n, P15993114422154695455.a n = A238236 n

end A238236

/-! ## A238236.P12343721366142105689

`A017818(4*n+3)`
-/

namespace A238236.P12343721366142105689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017818 (4 * n + 3)

end

end A238236.P12343721366142105689

namespace A238236

/-- `A017818(4*n+3)` -/
def P12343721366142105689.Spec : Prop :=
  ∀ n, P12343721366142105689.a n = A238236 n

end A238236

/-! ## A238236.P11315809754012207513

`∑[A000931(record[xor(3, n)])]`
-/

namespace A238236.P11315809754012207513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P11315809754012207513

namespace A238236

/-- `∑[A000931(record[xor(3, n)])]` -/
def P11315809754012207513.Spec : Prop :=
  ∀ n, P11315809754012207513.a n = A238236 n

end A238236

/-! ## A238236.P15094236265125391579

`∑[A000931(4*n+3)]`
-/

namespace A238236.P15094236265125391579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (4 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P15094236265125391579

namespace A238236

/-- `∑[A000931(4*n+3)]` -/
def P15094236265125391579.Spec : Prop :=
  ∀ n, P15094236265125391579.a n = A238236 n

end A238236

/-! ## A238236.P5233256443175058359

`∑[A114775(2*(4*n+1))]`
-/

namespace A238236.P5233256443175058359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (2 * (4 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P5233256443175058359

namespace A238236

/-- `∑[A114775(2*(4*n+1))]` -/
def P5233256443175058359.Spec : Prop :=
  ∀ n, P5233256443175058359.a n = A238236 n

end A238236

/-! ## A238236.P14622499166424728070

`A347493(2*n)+A181532(2*n)`
-/

namespace A238236.P14622499166424728070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347493 (2 * n) + A181532 (2 * n)

end

end A238236.P14622499166424728070

namespace A238236

/-- `A347493(2*n)+A181532(2*n)` -/
def P14622499166424728070.Spec : Prop :=
  ∀ n, P14622499166424728070.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14622499166424728070.correct : P14622499166424728070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P14622499166424728070.a, A238236.P1283638884859121636.a] [A181532, A181532.P8256754799338210500.a, A347493, A347493.P6980433483272239298.a]

end A238236

/-! ## A238236.P2764956274595692255

`∑[A134816(A004278(2*(n+1))-1)]`
-/

namespace A238236.P2764956274595692255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (A004278 (2 * (n + 1)) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P2764956274595692255

namespace A238236

/-- `∑[A134816(A004278(2*(n+1))-1)]` -/
def P2764956274595692255.Spec : Prop :=
  ∀ n, P2764956274595692255.a n = A238236 n

end A238236

/-! ## A238236.P16737176959956967563

`A347493(2*n)+∑[A005251(2*n)]`
-/

namespace A238236.P16737176959956967563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347493 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P16737176959956967563

namespace A238236

/-- `A347493(2*n)+∑[A005251(2*n)]` -/
def P16737176959956967563.Spec : Prop :=
  ∀ n, P16737176959956967563.a n = A238236 n

end A238236

/-! ## A238236.P11263466466602811097

`∑[A049853(2*n)-A005251(2*n)]`
-/

namespace A238236.P11263466466602811097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049853 (2 * n) - A005251 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238236.P11263466466602811097

namespace A238236

/-- `∑[A049853(2*n)-A005251(2*n)]` -/
def P11263466466602811097.Spec : Prop :=
  ∀ n, P11263466466602811097.a n = A238236 n

end A238236

/-! ## A238236.P18329065649646790756

`A334293(n+2)-A097472(n)`
-/

namespace A238236.P18329065649646790756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334293 (n + 2) - A097472 n

end

end A238236.P18329065649646790756

namespace A238236

/-- `A334293(n+2)-A097472(n)` -/
def P18329065649646790756.Spec : Prop :=
  ∀ n, P18329065649646790756.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18329065649646790756.correct : P18329065649646790756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P18329065649646790756.a, A238236.P1283638884859121636.a] [A097472, A097472.P5819455639628559726.a, A334293, A334293.P872667395545975742.a]

end A238236

/-! ## A238236.P1168608210525598066

`A005314(2*(n+1))-A097472(n)`
-/

namespace A238236.P1168608210525598066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005314 (2 * (n + 1)) - A097472 n

end

end A238236.P1168608210525598066

namespace A238236

/-- `A005314(2*(n+1))-A097472(n)` -/
def P1168608210525598066.Spec : Prop :=
  ∀ n, P1168608210525598066.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1168608210525598066.correct : P1168608210525598066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P1168608210525598066.a, A238236.P1283638884859121636.a] [A005314, A005314.P13927224431633830111.a, A097472, A097472.P5819455639628559726.a]

end A238236

/-! ## A238236.P4644719462503928582

`A097472(n)-A347493(2*n+1)`
-/

namespace A238236.P4644719462503928582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097472 n - A347493 (2 * n + 1)

end

end A238236.P4644719462503928582

namespace A238236

/-- `A097472(n)-A347493(2*n+1)` -/
def P4644719462503928582.Spec : Prop :=
  ∀ n, P4644719462503928582.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4644719462503928582.correct : P4644719462503928582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P4644719462503928582.a, A238236.P1283638884859121636.a] [A097472, A097472.P5819455639628559726.a, A347493, A347493.P6980433483272239298.a]

end A238236

/-! ## A238236.P5049905791230019147

`A005314(2*n+1)-A181532(2*n)`
-/

namespace A238236.P5049905791230019147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005314 (2 * n + 1) - A181532 (2 * n)

end

end A238236.P5049905791230019147

namespace A238236

/-- `A005314(2*n+1)-A181532(2*n)` -/
def P5049905791230019147.Spec : Prop :=
  ∀ n, P5049905791230019147.a n = A238236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5049905791230019147.correct : P5049905791230019147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238236] [A238236.P5049905791230019147.a, A238236.P1283638884859121636.a] [A005314, A005314.P13927224431633830111.a, A181532, A181532.P8256754799338210500.a]

end A238236

/-!
# A238237: Numbers which when chopped into two parts with equal length, added and squared result in the same number.

The programs for A238237, there is no canonical definition to state claims against.
-/

/-! ## A238237.P2829680789278530739

`A290449(n+1)²`
-/

namespace A238237.P2829680789278530739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290449 (n + 1) ^ 2

end

end A238237.P2829680789278530739

/-! ## A238237.P13462658347089754353

`A290449(n+1)*A290449(A000027(n+1))`
-/

namespace A238237.P13462658347089754353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290449 (n + 1) * A290449 (A000027 (n + 1)).toNat

end

end A238237.P13462658347089754353

/-! ## A238237.P15128697318283106978

`A290449(lcm(n+1, A020639(n+1)))*A290449(n+1)`
-/

namespace A238237.P15128697318283106978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290449 (Int.lcm (n + 1 : ℤ) (A020639 (n + 1))) * A290449 (n + 1)

end

end A238237.P15128697318283106978

/-! ## A238237.P14274136752908498331

`A290449(A008619(2*n))*A290449(n+1)`
-/

namespace A238237.P14274136752908498331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290449 (A008619 (2 * n)).toNat * A290449 (n + 1)

end

end A238237.P14274136752908498331

/-! ## A238237.P5462752515200596842

`A000290(A290449(A000290(n+1)/(n+1)))`
-/

namespace A238237.P5462752515200596842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A290449 (SequenceMachineLib.roundAway ((A000290 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat).toNat

end

end A238237.P5462752515200596842

/-!
# A238241: Riordan array (1/(1-x-x^2)^2, x/(1-x-x^2)^2).

The programs for A238241, the canonical program `A238241.P1124644623741396013` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238241 has offset 0).

The definition of A238241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238241.P1124644623741396013

`T(n-1,k-1)+2*T(n-1,k)+T(n-2,k)-2*T(row(n)-3, col(n))-T(row(n)-4, col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238241

/-- `T(n-1,k-1)+2*T(n-1,k)+T(n-2,k)-2*T(row(n)-3, col(n))-T(row(n)-4, col(n))` -/
def P1124644623741396013.Spec : Prop :=
  ∀ n, P1124644623741396013.a n = A238241 n

theorem P1124644623741396013.correct : P1124644623741396013.Spec := by
  intro n
  simp only [A238241]

end A238241

/-! ## A238241.P14788996500472605756

`A037027(C(row(n)+col(n)+2, 2)+2*col(n)+1)`
-/

namespace A238241.P14788996500472605756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 (Nat.choose (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 2) 2 + (2 * SequenceMachineLib.triCol n + 1))

end

end A238241.P14788996500472605756

namespace A238241

/-- `A037027(C(row(n)+col(n)+2, 2)+2*col(n)+1)` -/
def P14788996500472605756.Spec : Prop :=
  ∀ n, P14788996500472605756.a n = A238241 n

end A238241

/-!
# A238242: Primes p such that p^2+p+41 is also prime.

The programs for A238242, there is no canonical definition to state claims against.
-/

/-! ## A238242.P15992129690502427373

`p?[A268513(n+1)]`
-/

namespace A238242.P15992129690502427373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238242.P15992129690502427373

/-! ## A238242.P2814842969084898871

`∩[A000040(n+1), A268513(n+1)]`
-/

namespace A238242.P2814842969084898871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P2814842969084898871

/-! ## A238242.P1090920858171863145

`∩[A008578(n+1), A268513(n+1)]`
-/

namespace A238242.P1090920858171863145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P1090920858171863145

/-! ## A238242.P13349052410587656789

`∩[A046022(n+1), A268513(n+1)]`
-/

namespace A238242.P13349052410587656789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P13349052410587656789

/-! ## A238242.P17079197093950218711

`∩[A051948(n+1), A268513(n+1)]`
-/

namespace A238242.P17079197093950218711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P17079197093950218711

/-! ## A238242.P8860146721801228969

`∩[A053813(n+1), A268513(n+1)]`
-/

namespace A238242.P8860146721801228969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P8860146721801228969

/-! ## A238242.P14404552960434200873

`∩[A055977(n+1), A268513(n+1)]`
-/

namespace A238242.P14404552960434200873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P14404552960434200873

/-! ## A238242.P9134275799381411254

`∩[A058853(n+1), A268513(n+1)]`
-/

namespace A238242.P9134275799381411254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P9134275799381411254

/-! ## A238242.P9575531489363620805

`∩[A067126(n+1), A268513(n+1)]`
-/

namespace A238242.P9575531489363620805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P9575531489363620805

/-! ## A238242.P17121334204608929574

`∩[A174090(n+1), A268513(n+1)]`
-/

namespace A238242.P17121334204608929574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P17121334204608929574

/-! ## A238242.P13884731722629032532

`∩[A084111(n+1), A268513(n+1)]`
-/

namespace A238242.P13884731722629032532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238242.P13884731722629032532

/-! ## A238242.P322718639207171249

`filter[A268513(n+1), A010051(#)]`
-/

namespace A238242.P322718639207171249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A238242.P322718639207171249

/-! ## A238242.P13833117396808173732

`filter[A268513(n+1), A323152(#)]`
-/

namespace A238242.P13833117396808173732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A238242.P13833117396808173732

/-! ## A238242.P7110502440788576839

`filter[A268513(n+1), A323153(#)]`
-/

namespace A238242.P7110502440788576839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A238242.P7110502440788576839

/-! ## A238242.P1919737950492843572

`filter[A268513(n+1), A351957(#)]`
-/

namespace A238242.P1919737950492843572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A238242.P1919737950492843572

/-! ## A238242.P9158228719004104001

`filter[A268513(n+1), A353787(#)]`
-/

namespace A238242.P9158228719004104001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353787 (f1 j).toNat = 1) n)

end

end A238242.P9158228719004104001

/-! ## A238242.P4116036809894468042

`filter[A268513(n+1), A353817(#)]`
-/

namespace A238242.P4116036809894468042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A238242.P4116036809894468042

/-! ## A238242.P5066163604956359374

`p?[A056561(n+1)]`
-/

namespace A238242.P5066163604956359374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238242.P5066163604956359374

/-! ## A238242.P11830607353003946043

`p?[A002837(n+1)-1]`
-/

namespace A238242.P11830607353003946043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238242.P11830607353003946043

/-! ## A238242.P2150883539874982334

`record[A020639(A056561(n+3))]`
-/

namespace A238242.P2150883539874982334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A056561 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238242.P2150883539874982334

/-!
# A238243: A recursive sequence: a(n) = Fibonacci(n)*a(n-1) + 2.

The programs for A238243, the canonical program `A238243.P8923424290796915053` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238243 has offset 1).

The definition of A238243 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+1)*a(n-1)+2` (program `A238243.P8923424290796915053`, by `A238243.P8923424290796915053.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238243.P8923424290796915053

`A000045(n+1)*a(n-1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238243

/-- `A000045(n+1)*a(n-1)+2` -/
def P8923424290796915053.Spec : Prop :=
  ∀ n, P8923424290796915053.a n = A238243 (n + 1)

theorem P8923424290796915053.correct : P8923424290796915053.Spec := by
  intro n
  simp only [A238243, Nat.add_sub_cancel]

end A238243

/-! ## A238243.P7710461553352485902

`a(n-1)*A054450(∑[n])+2` with `a(0)=1`
-/

namespace A238243.P7710461553352485902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A054450 (∑ j ∈ Finset.range (n + 1), f1 j) + 2

end

end A238243.P7710461553352485902

namespace A238243

/-- `a(n-1)*A054450(∑[n])+2` -/
def P7710461553352485902.Spec : Prop :=
  ∀ n, P7710461553352485902.a n = A238243 (n + 1)

end A238243

/-! ## A238243.P16715619659178042187

`2+∑[A212804(n)]*a(n-1)` with `a(0)=1`
-/

namespace A238243.P16715619659178042187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 + (∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 1)

end

end A238243.P16715619659178042187

namespace A238243

/-- `2+∑[A212804(n)]*a(n-1)` -/
def P16715619659178042187.Spec : Prop :=
  ∀ n, P16715619659178042187.a n = A238243 (n + 1)

end A238243

/-!
# A238244: A recursive sequence: a(n) = Fibonacci(n)*a(n-1) + 3.

The programs for A238244, the canonical program `A238244.P9574069303076667538` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238244 has offset 1).

The definition of A238244 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+1)*a(n-1)+3` (program `A238244.P9574069303076667538`, by `A238244.P9574069303076667538.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238244.P9574069303076667538

`A000045(n+1)*a(n-1)+3` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238244

/-- `A000045(n+1)*a(n-1)+3` -/
def P9574069303076667538.Spec : Prop :=
  ∀ n, P9574069303076667538.a n = A238244 (n + 1)

theorem P9574069303076667538.correct : P9574069303076667538.Spec := by
  intro n
  simp only [A238244, Nat.add_sub_cancel]

end A238244

/-! ## A238244.P15845257866579968885

`a(n-1)*A037027(∑[n])+3` with `a(0)=1`
-/

namespace A238244.P15845257866579968885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A037027 (∑ j ∈ Finset.range (n + 1), f1 j) + 3

end

end A238244.P15845257866579968885

namespace A238244

/-- `a(n-1)*A037027(∑[n])+3` -/
def P15845257866579968885.Spec : Prop :=
  ∀ n, P15845257866579968885.a n = A238244 (n + 1)

end A238244

/-! ## A238244.P1122823920808523222

`3+∑[A212804(n)]*a(n-1)` with `a(0)=1`
-/

namespace A238244.P1122823920808523222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 + (∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 1)

end

end A238244.P1122823920808523222

namespace A238244

/-- `3+∑[A212804(n)]*a(n-1)` -/
def P1122823920808523222.Spec : Prop :=
  ∀ n, P1122823920808523222.a n = A238244 (n + 1)

end A238244

/-!
# A238246: Numbers m such that A072219(m) = 3.

The programs for A238246, there is no canonical definition to state claims against.
-/

/-! ## A238246.P9100516931542815769

`A043687(1+n)+1`
-/

namespace A238246.P9100516931542815769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043687 (1 + n) + 1

end

end A238246.P9100516931542815769

/-! ## A238246.P1499149308120724802

`A087118(2+n)+1`
-/

namespace A238246.P1499149308120724802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087118 (2 + n) + 1

end

end A238246.P1499149308120724802

/-! ## A238246.P10680567586939113888

`ceil(A043570(1+n)/2)`
-/

namespace A238246.P10680567586939113888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A043570 (1 + n) : ℚ) / 2⌉

end

end A238246.P10680567586939113888

/-! ## A238246.P2875706728874377734

`round(A043570(n+1)/2)`
-/

namespace A238246.P2875706728874377734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A043570 (n + 1) : ℚ) / 2)

end

end A238246.P2875706728874377734

/-! ## A238246.P14622980720525129694

`∪[A043569(n+1), A043570(n+1)]+1`
-/

namespace A238246.P14622980720525129694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043570 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A238246.P14622980720525129694

/-! ## A238246.P16296655159326989420

`filter[A171987(n+1), A347523(#)]`
-/

namespace A238246.P16296655159326989420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A238246.P16296655159326989420

/-! ## A238246.P17414381950959355079

`eq[a(n-1-and(n, 2*n))+1, n%2]+1` with `a(0)=-2`
-/

namespace A238246.P17414381950959355079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  f1 ((n : ℤ) - 1 - (Nat.land n (2 * n) : ℤ)).toNat + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n + 1

end

end A238246.P17414381950959355079

/-! ## A238246.P1601320042222407683

`eq[A209639(n), A209639(A209639(n))]+1`
-/

namespace A238246.P1601320042222407683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209639 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209639 (A209639 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238246.P1601320042222407683

/-! ## A238246.P12321447995471575716

`eq[A087734(n), A135534(n+1)]+1`
-/

namespace A238246.P12321447995471575716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087734 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135534 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238246.P12321447995471575716

/-! ## A238246.P5793201220786794368

`eq[1, A033264(n+1)]+2`
-/

namespace A238246.P5793201220786794368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A238246.P5793201220786794368

/-! ## A238246.P903829012360052449

`eq[1, A087116(n+1)]+2`
-/

namespace A238246.P903829012360052449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A238246.P903829012360052449

/-! ## A238246.P7466212217860661162

`A020725(A043687(n+1))`
-/

namespace A238246.P7466212217860661162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A043687 (n + 1)).toNat

end

end A238246.P7466212217860661162

/-! ## A238246.P10332138944375953308

`eq[A125644(n), A285097(n)]`
-/

namespace A238246.P10332138944375953308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125644 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238246.P10332138944375953308

/-! ## A238246.P6768314447595134412

`lt[A049502(n), A285099(n)]`
-/

namespace A238246.P6768314447595134412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285099 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A238246.P6768314447595134412

/-! ## A238246.P13378097050426917672

`eq[1, A011371(A005811(n))]+1`
-/

namespace A238246.P13378097050426917672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (A005811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238246.P13378097050426917672

/-! ## A238246.P6703513629194008279

`eq[1, A069010(A025480(n))]+1`
-/

namespace A238246.P6703513629194008279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A025480 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238246.P6703513629194008279

/-! ## A238246.P13495054996581450993

`eq[1, A032741(A090079(n))]+1`
-/

namespace A238246.P13495054996581450993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A090079 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238246.P13495054996581450993

/-! ## A238246.P11581414229347106661

`filter[A171987(n+2), A267579(#)]`
-/

namespace A238246.P11581414229347106661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267579 (f1 j).toNat = 1) n)

end

end A238246.P11581414229347106661

/-! ## A238246.P7334645146008063798

`eq[A005811(n), A010693(n)]+1`
-/

namespace A238246.P7334645146008063798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238246.P7334645146008063798

/-! ## A238246.P5186262991174314828

`∩[A057716(n), A171987(n+1)]`
-/

namespace A238246.P5186262991174314828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238246.P5186262991174314828

/-!
# A238247: Numbers m such that A072219(m) = 5.

The programs for A238247, there is no canonical definition to state claims against.
-/

/-! ## A238247.P2450180549738232368

`1+A043688(1+n)`
-/

namespace A238247.P2450180549738232368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A043688 (1 + n)

end

end A238247.P2450180549738232368

/-! ## A238247.P3087457507323998994

`ceil(A043572(n+1)/2)`
-/

namespace A238247.P3087457507323998994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A043572 (n + 1) : ℚ) / 2⌉

end

end A238247.P3087457507323998994

/-! ## A238247.P12547865048050327675

`∪[A043571(n+1), A043572(n+1)]+1`
-/

namespace A238247.P12547865048050327675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043571 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A238247.P12547865048050327675

/-! ## A238247.P5681889687208662655

`ceil(eq[3, a(n-1-and(n, 2*n))+1]/2)` with `a(0)=-2`
-/

namespace A238247.P5681889687208662655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f2 =>
  f2 ((n : ℤ) - 1 - (Nat.land n (2 * n) : ℤ)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2⌉

end

end A238247.P5681889687208662655

/-! ## A238247.P546307104903742731

`round(eq[3, a(n-1-and(n, 2*n))+1]/2)` with `a(0)=-2`
-/

namespace A238247.P546307104903742731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f2 =>
  f2 ((n : ℤ) - 1 - (Nat.land n (2 * n) : ℤ)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2)

end

end A238247.P546307104903742731

/-! ## A238247.P17745877160336373587

`eq[5, A072219(n+1)]+1`
-/

namespace A238247.P17745877160336373587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072219 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P17745877160336373587

/-! ## A238247.P6047548096807799442

`eq[A069010(n), A141310(A141310(n))]+1`
-/

namespace A238247.P6047548096807799442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A141310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P6047548096807799442

/-! ## A238247.P14860200508886326000

`eq[2, A033264(n)]+1`
-/

namespace A238247.P14860200508886326000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P14860200508886326000

/-! ## A238247.P9476079047505559601

`eq[2, A087116(n)]+1`
-/

namespace A238247.P9476079047505559601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P9476079047505559601

/-! ## A238247.P3878301550551141234

`eq[n%2+4, A005811(n)]+1`
-/

namespace A238247.P3878301550551141234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P3878301550551141234

/-! ## A238247.P17934441424211728889

`A020725(A043688(n+1))`
-/

namespace A238247.P17934441424211728889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A043688 (n + 1)).toNat

end

end A238247.P17934441424211728889

/-! ## A238247.P13940036265047515472

`eq[2, A008667(A005811(n))]+1`
-/

namespace A238247.P13940036265047515472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008667 (A005811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P13940036265047515472

/-! ## A238247.P3142704975903737808

`eq[2, A069010(A025480(n))]+1`
-/

namespace A238247.P3142704975903737808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A025480 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238247.P3142704975903737808

/-! ## A238247.P4776222782144634802

`eq[A005811(n), A010710(n)]+1`
-/

namespace A238247.P4776222782144634802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010710 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P4776222782144634802

/-! ## A238247.P16440236603220347961

`eq[A000034(n), A037800(n)]+1`
-/

namespace A238247.P16440236603220347961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P16440236603220347961

/-! ## A238247.P1340687397020862427

`eq[A010693(n), A069010(n)]+1`
-/

namespace A238247.P1340687397020862427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P1340687397020862427

/-! ## A238247.P18313513706243292128

`eq[A010717(n), A088748(n)]+1`
-/

namespace A238247.P18313513706243292128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010717 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088748 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P18313513706243292128

/-! ## A238247.P7543607399659698840

`eq[A037800(n), A084642(n)]+1`
-/

namespace A238247.P7543607399659698840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P7543607399659698840

/-! ## A238247.P18383400569715097990

`eq[A037800(n), A105500(n)]+1`
-/

namespace A238247.P18383400569715097990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105500 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P18383400569715097990

/-! ## A238247.P9076614240470489688

`eq[A010732(n), A136004(n)]+1`
-/

namespace A238247.P9076614240470489688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010732 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136004 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238247.P9076614240470489688

/-!
# A238248: Numbers m such that A072219(m) = 7.

The programs for A238248, the canonical program `A238248.P1355985387263530831` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238248 has offset 1).

The definition of A238248 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238248.P1355985387263530831

`1+A043689(1+n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A238248

/-- `1+A043689(1+n)` -/
def P1355985387263530831.Spec : Prop :=
  ∀ n, P1355985387263530831.a n = A238248 (n + 1)

theorem P1355985387263530831.correct : P1355985387263530831.Spec := by
  intro n
  simp only [A238248, Nat.add_sub_cancel]

end A238248

/-! ## A238248.P7015819450928976443

`ceil(A043574(1+n)/2)`
-/

namespace A238248.P7015819450928976443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A043574 (1 + n) : ℚ) / 2⌉

end

end A238248.P7015819450928976443

namespace A238248

/-- `ceil(A043574(1+n)/2)` -/
def P7015819450928976443.Spec : Prop :=
  ∀ n, P7015819450928976443.a n = A238248 (n + 1)

end A238248

/-! ## A238248.P4576335967767881453

`round(A043574(n+1)/2)`
-/

namespace A238248.P4576335967767881453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A043574 (n + 1) : ℚ) / 2)

end

end A238248.P4576335967767881453

namespace A238248

/-- `round(A043574(n+1)/2)` -/
def P4576335967767881453.Spec : Prop :=
  ∀ n, P4576335967767881453.a n = A238248 (n + 1)

end A238248

/-! ## A238248.P14347676722743407835

`∪[A043573(n+1), A043574(n+1)]+1`
-/

namespace A238248.P14347676722743407835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A238248.P14347676722743407835

namespace A238248

/-- `∪[A043573(n+1), A043574(n+1)]+1` -/
def P14347676722743407835.Spec : Prop :=
  ∀ n, (P14347676722743407835.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P16421621107015356064

`∪[A043573(n+1), A043761(n+1)]+1`
-/

namespace A238248.P16421621107015356064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A238248.P16421621107015356064

namespace A238248

/-- `∪[A043573(n+1), A043761(n+1)]+1` -/
def P16421621107015356064.Spec : Prop :=
  ∀ n, (P16421621107015356064.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P11151060746558149779

`∪[A043574(n+1), A043769(n+1)]+1`
-/

namespace A238248.P11151060746558149779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A238248.P11151060746558149779

namespace A238248

/-- `∪[A043574(n+1), A043769(n+1)]+1` -/
def P11151060746558149779.Spec : Prop :=
  ∀ n, (P11151060746558149779.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P2802492033211342481

`eq[7, A072219(n+1)]+1`
-/

namespace A238248.P2802492033211342481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072219 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238248.P2802492033211342481

namespace A238248

/-- `eq[7, A072219(n+1)]+1` -/
def P2802492033211342481.Spec : Prop :=
  ∀ n, (P2802492033211342481.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P10515389017078597403

`eq[3, A087116(n)]+1`
-/

namespace A238248.P10515389017078597403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238248.P10515389017078597403

namespace A238248

/-- `eq[3, A087116(n)]+1` -/
def P10515389017078597403.Spec : Prop :=
  ∀ n, (P10515389017078597403.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P1304909450337744608

`eq[3, A033264(n+2)]+3`
-/

namespace A238248.P1304909450337744608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 3

end

end A238248.P1304909450337744608

namespace A238248

/-- `eq[3, A033264(n+2)]+3` -/
def P1304909450337744608.Spec : Prop :=
  ∀ n, (P1304909450337744608.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P12417766851914834696

`A011760(A043689(n+1))`
-/

namespace A238248.P12417766851914834696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A043689 (n + 1)).toNat

end

end A238248.P12417766851914834696

namespace A238248

/-- `A011760(A043689(n+1))` -/
def P12417766851914834696.Spec : Prop :=
  ∀ n, P12417766851914834696.a n = A238248 (n + 1)

end A238248

/-! ## A238248.P2020526428367097158

`eq[2, A050605(A005811(n))]+1`
-/

namespace A238248.P2020526428367097158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 (A005811 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238248.P2020526428367097158

namespace A238248

/-- `eq[2, A050605(A005811(n))]+1` -/
def P2020526428367097158.Spec : Prop :=
  ∀ n, (P2020526428367097158.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P2908919287698671694

`eq[2, A037800(A025480(n))]+1`
-/

namespace A238248.P2908919287698671694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 (A025480 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238248.P2908919287698671694

namespace A238248

/-- `eq[2, A037800(A025480(n))]+1` -/
def P2908919287698671694.Spec : Prop :=
  ∀ n, (P2908919287698671694.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P14543982068893667962

`eq[A010702(n), A069010(n)]+1`
-/

namespace A238248.P14543982068893667962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010702 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P14543982068893667962

namespace A238248

/-- `eq[A010702(n), A069010(n)]+1` -/
def P14543982068893667962.Spec : Prop :=
  ∀ n, (P14543982068893667962.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P5942452041357419053

`eq[A037800(n), A141310(A141310(n))]+1`
-/

namespace A238248.P5942452041357419053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A141310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P5942452041357419053

namespace A238248

/-- `eq[A037800(n), A141310(A141310(n))]+1` -/
def P5942452041357419053.Spec : Prop :=
  ∀ n, (P5942452041357419053.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P2288056603212820491

`eq[2, A178049(A136004(n))]+1`
-/

namespace A238248.P2288056603212820491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178049 ((A136004 n).toNat + 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A238248.P2288056603212820491

namespace A238248

/-- `eq[2, A178049(A136004(n))]+1` -/
def P2288056603212820491.Spec : Prop :=
  ∀ n, (P2288056603212820491.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P11053747476593372428

`eq[A005811(n), A010723(n)]+1`
-/

namespace A238248.P11053747476593372428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010723 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P11053747476593372428

namespace A238248

/-- `eq[A005811(n), A010723(n)]+1` -/
def P11053747476593372428.Spec : Prop :=
  ∀ n, (P11053747476593372428.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P2217571667814983586

`eq[A010693(n), A037800(n)]+1`
-/

namespace A238248.P2217571667814983586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P2217571667814983586

namespace A238248

/-- `eq[A010693(n), A037800(n)]+1` -/
def P2217571667814983586.Spec : Prop :=
  ∀ n, (P2217571667814983586.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P4644586849272074641

`eq[A010728(n), A088748(n)]+1`
-/

namespace A238248.P4644586849272074641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010728 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088748 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P4644586849272074641

namespace A238248

/-- `eq[A010728(n), A088748(n)]+1` -/
def P4644586849272074641.Spec : Prop :=
  ∀ n, (P4644586849272074641.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P452138057788534266

`eq[A069010(n), A103947(n)]+1`
-/

namespace A238248.P452138057788534266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103947 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P452138057788534266

namespace A238248

/-- `eq[A069010(n), A103947(n)]+1` -/
def P452138057788534266.Spec : Prop :=
  ∀ n, (P452138057788534266.a n : ℤ) = A238248 (n + 1)

end A238248

/-! ## A238248.P7337382639684070468

`eq[A069010(n), A105500(n)]+1`
-/

namespace A238248.P7337382639684070468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105500 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A238248.P7337382639684070468

namespace A238248

/-- `eq[A069010(n), A105500(n)]+1` -/
def P7337382639684070468.Spec : Prop :=
  ∀ n, (P7337382639684070468.a n : ℤ) = A238248 (n + 1)

end A238248

/-!
# A238249: Number of (n+1)X(2+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238249, there is no canonical definition to state claims against.
-/

/-! ## A238249.P14731311291438915496

`A238255(∑[n+1]+2)`
-/

namespace A238249.P14731311291438915496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238249.P14731311291438915496

/-! ## A238249.P3241339039078116962

`record[A238255(A286157(n+1)+2)]`
-/

namespace A238249.P3241339039078116962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (A286157 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238249.P3241339039078116962

/-! ## A238249.P16086672032398707463

`record[root(A238255(n+3), A238241(n))]`
-/

namespace A238249.P16086672032398707463
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238255 (n + 3) : ℝ) ^ (1 / (A238241 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238249.P16086672032398707463

/-! ## A238249.P3011299362121995251

`record[gcd(A025581(n), A238255(n+3))]`
-/

namespace A238249.P3011299362121995251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A238255 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238249.P3011299362121995251

/-! ## A238249.P15553503301882427992

`record[A238255(Δ[A003453(n+5)])]`
-/

namespace A238249.P15553503301882427992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238249.P15553503301882427992

/-!
# A238250: Number of (n+1)X(3+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238250, there is no canonical definition to state claims against.
-/

/-! ## A238250.P9969828444622702319

`A238255(∑[n+2]+4)`
-/

namespace A238250.P9969828444622702319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238250.P9969828444622702319

/-! ## A238250.P13627024469828296200

`record[gcd(A025581(n), A238255(n+4))]`
-/

namespace A238250.P13627024469828296200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A238255 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238250.P13627024469828296200

/-!
# A238251: Number of (n+1)X(4+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238251, there is no canonical definition to state claims against.
-/

/-! ## A238251.P1597467477200835397

`A238255(∑[n+3]+7)`
-/

namespace A238251.P1597467477200835397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A238251.P1597467477200835397

/-!
# A238252: Number of (n+1)X(5+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238252, there is no canonical definition to state claims against.
-/

/-! ## A238252.P14400615096624958974

`A238255(A374005(n+1))`
-/

namespace A238252.P14400615096624958974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (A374005 (n + 1)).toNat

end

end A238252.P14400615096624958974

/-!
# A238253: Number of (n+1)X(6+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238253, there is no canonical definition to state claims against.
-/

/-! ## A238253.P13431521773078929710

`A238255(A374007(n+1))`
-/

namespace A238253.P13431521773078929710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (A374007 (n + 1)).toNat

end

end A238253.P13431521773078929710

/-!
# A238254: Number of (n+1)X(7+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238254, there is no canonical definition to state claims against.
-/

/-! ## A238254.P18288198881540245214

`A238255(A374008(n+1))`
-/

namespace A238254.P18288198881540245214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238255 (A374008 (n + 1)).toNat

end

end A238254.P18288198881540245214

/-!
# A238255: T(n,k)=Number of (n+1)X(k+1) 0..1 arrays with 2X2 subblock sums lexicographically nondecreasing columnwise and rowwise.

The programs for A238255, there is no canonical definition to state claims against.
-/

/-! ## A238255.P10260428027947279640

`A253326(n+1)+A036869(A257617(n))`
-/

namespace A238255.P10260428027947279640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253326 (n + 1) + A036869 (A257617 n).toNat

end

end A238255.P10260428027947279640

/-! ## A238255.P13978059512381855801

`or(A126696(A257617(n))², A204039(n+1))`
-/

namespace A238255.P13978059512381855801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A126696 (A257617 n).toNat ^ 2) (A204039 (n + 1))

end

end A238255.P13978059512381855801

/-! ## A238255.P7538999224987333073

`A303933(A001263(n+1))+A235413(n+1)`
-/

namespace A238255.P7538999224987333073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303933 (A001263 (n + 1)).toNat + A235413 (n + 1)

end

end A238255.P7538999224987333073

/-!
# A238256: A060308 begins with one 2, one 3, one 5, two 7's, one 11, two 13's, i.e., d(n) = 1, 1, 1, 2, 1, 2, 1, 2, 3, 1,... times the primes (A000040). a(n) uses this distribution with noncomposites (A008578).

The programs for A238256, there is no canonical definition to state claims against.
-/

/-! ## A238256.P15531173957539413182

`fp[fp[A064216(n+1)]]`
-/

namespace A238256.P15531173957539413182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P15531173957539413182

/-! ## A238256.P8172858117901826941

`fp[fp[A250472(n+1)]]`
-/

namespace A238256.P8172858117901826941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250472 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P8172858117901826941

/-! ## A238256.P880848784693353570

`fp[fp[A064989(2*n+1)]]`
-/

namespace A238256.P880848784693353570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P880848784693353570

/-! ## A238256.P17011713509488989626

`fp[fp[A079068(2*n+1)]]`
-/

namespace A238256.P17011713509488989626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P17011713509488989626

/-! ## A238256.P7191769429484734833

`fp[fp[A079707(2*n+1)]]`
-/

namespace A238256.P7191769429484734833
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079707 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P7191769429484734833

/-! ## A238256.P3958668284332690646

`fp[fp[A117364(2*n+1)]]`
-/

namespace A238256.P3958668284332690646
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117364 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P3958668284332690646

/-! ## A238256.P217440334474704718

`fp[fp[A117365(2*n+1)]]`
-/

namespace A238256.P217440334474704718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117365 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P217440334474704718

/-! ## A238256.P699305946517682846

`fp[fp[A250470(2*n+1)]]`
-/

namespace A238256.P699305946517682846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250470 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P699305946517682846

/-! ## A238256.P9669368470787790327

`fp[fp[A250479(2*n+1)]]`
-/

namespace A238256.P9669368470787790327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250479 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P9669368470787790327

/-! ## A238256.P6704345341455832806

`fp[fp[A252463(2*n+1)]]`
-/

namespace A238256.P6704345341455832806
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A238256.P6704345341455832806

/-!
# A238257: Numbers n such that n and 2n+1 use only odd decimal digits.

The programs for A238257, there is no canonical definition to state claims against.
-/

/-! ## A238257.P6357872459006473756

`∩[floor(A014261(n+1)/2), A014261(n+1)]`
-/

namespace A238257.P6357872459006473756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A014261 (n + 1) : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238257.P6357872459006473756

/-! ## A238257.P3742734117472286486

`record[A327539(A014261(2+n)-1)]`
-/

namespace A238257.P3742734117472286486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327539 (A014261 (2 + n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238257.P3742734117472286486

/-! ## A238257.P15228064006581211462

`record[A327539(A327539(n+5)-1)]`
-/

namespace A238257.P15228064006581211462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327539 (A327539 (n + 5) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238257.P15228064006581211462

/-! ## A238257.P12890841805233915767

`record[A327539(lcm(2, 1-A327539(n)))]`
-/

namespace A238257.P12890841805233915767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327539 (Int.lcm 2 (1 - A327539 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238257.P12890841805233915767

/-! ## A238257.P14499209023387489510

`eq[A045843(n), A196563(2*n+1)]`
-/

namespace A238257.P14499209023387489510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045843 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238257.P14499209023387489510

/-! ## A238257.P3882603847963817447

`record[A327539(A004442(A327539(n)))]`
-/

namespace A238257.P3882603847963817447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327539 (A004442 (A327539 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238257.P3882603847963817447

/-! ## A238257.P12664437906400270220

`record[A121759(A004525(A014261(n+1)))]`
-/

namespace A238257.P12664437906400270220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121759 (A004525 (A014261 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238257.P12664437906400270220

/-!
# A238259: Area of smallest square containing n dominoes with short side lengths 1, 2, ..., n.

The programs for A238259, there is no canonical definition to state claims against.
-/

/-! ## A238259.P1515043849284167170

`A237886(n)²`
-/

namespace A238259.P1515043849284167170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237886 n ^ 2

end

end A238259.P1515043849284167170

/-! ## A238259.P7967418936857516492

`floor(∑[sqrt(3/(2*acot(n)))])²`
-/

namespace A238259.P7967418936857516492
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 / (2 * SequenceMachineLib.acot (n : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ ^ 2

end

end A238259.P7967418936857516492

/-! ## A238259.P12288405715314184168

`ceil(sqrt(∑[2*n/acot(n)]))²`
-/

namespace A238259.P12288405715314184168
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℝ) / SequenceMachineLib.acot (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (∑ j ∈ Finset.range (n + 1), f1 j)⌉ ^ 2

end

end A238259.P12288405715314184168

/-! ## A238259.P15297537374504777465

`ceil(sqrt(∑[2*n/acot(n)]))^2`
-/

namespace A238259.P15297537374504777465
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℝ) / SequenceMachineLib.acot (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (∑ j ∈ Finset.range (n + 1), f1 j)⌉ ^ 2

end

end A238259.P15297537374504777465

/-! ## A238259.P13316294002843510172

`ceil(sqrt(2*(∑[n²]+sqrt(n))))²`
-/

namespace A238259.P13316294002843510172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + Real.sqrt (n : ℝ)))⌉ ^ 2

end

end A238259.P13316294002843510172

/-!
# A238263: a(n) is the number of ways n can be written in the form n=2^k1*p1^k2+2^k3*p2^k4, where p1 and p2 are odd prime numbers, and k1, k2, k3, k4 are nonnegative integers.

The programs for A238263, there is no canonical definition to state claims against.
-/

/-! ## A238263.P3649170070116221835

`A182220(2*n+3)-∑[∑{p}[n+1, gcd(n, #)]]`
-/

namespace A238263.P3649170070116221835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182220 (2 * n + 3) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A238263.P3649170070116221835

/-! ## A238263.P16861255444206038003

`A182220(2*n+3)-∑[A001221(n+1)]`
-/

namespace A238263.P16861255444206038003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182220 (2 * n + 3) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238263.P16861255444206038003

/-! ## A238263.P12320538470842087630

`∑[A131743(((n+1)*∑{e}[n+1, #]!/∏{e}[n+1, #!])²)]`
-/

namespace A238263.P12320538470842087630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131743 (SequenceMachineLib.roundAway (((n + 1 : ℚ) * ((Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), Nat.factorial (Nat.factorization (f3 n) p) : ℕ) : ℚ))) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238263.P12320538470842087630

/-! ## A238263.P8015322387116939357

`∑[A096268(A133900(n+1))]`
-/

namespace A238263.P8015322387116939357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A133900 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238263.P8015322387116939357

/-! ## A238263.P270004777145180347

`∑[A245656(A078599(n+1))]`
-/

namespace A238263.P270004777145180347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245656 (A078599 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238263.P270004777145180347

/-!
# A238264: Smallest number that can be written in the form 2^k1 * p1^k2 + 2^k3 * p2^k4 in exactly n distinct ways, where p1 and p2 are odd prime numbers and k1,k2,k3,k4 are nonnegative integers.

The programs for A238264, there is no canonical definition to state claims against.
-/

/-! ## A238264.P5218066708284545251

`fo[A238263(n+2)-1]+2`
-/

namespace A238264.P5218066708284545251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238263 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A238264.P5218066708284545251

/-! ## A238264.P12514791594664322964

`∑[A309120(A029707(A054168(n)))]`
-/

namespace A238264.P12514791594664322964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309120 (A029707 (A054168 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238264.P12514791594664322964

/-! ## A238264.P2308624356556756325

`record[A060267(A040098(n+1))]`
-/

namespace A238264.P2308624356556756325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060267 (A040098 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238264.P2308624356556756325

/-! ## A238264.P10948475668970864218

`∑[A144078(A239933(A276086(n)))]`
-/

namespace A238264.P10948475668970864218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144078 (A239933 (A276086 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238264.P10948475668970864218

/-! ## A238264.P16959813125411531982

`lt[A340714(A225530(n)), A142150(n)]`
-/

namespace A238264.P16959813125411531982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340714 (A225530 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A238264.P16959813125411531982

/-!
# A238265: Primes p such that p + 1 or p - 1 is in A055462.

The programs for A238265, there is no canonical definition to state claims against.
-/

/-! ## A238265.P16338808343746238756

`record[A112865(n)+∏[∏[n!]]]`
-/

namespace A238265.P16338808343746238756
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112865 n + ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238265.P16338808343746238756

/-!
# A238266: a(n) is the largest number that can be written in the form a(n) = 2^k1 * p1^k2 + 2^k3 * p2^k4 in n distinct ways, where p1 and p2 are odd prime numbers and k1, k2, k3, and k4 are nonnegative integers.

The programs for A238266, there is no canonical definition to state claims against.
-/

/-! ## A238266.P17655037642027905705

`A061345(record[A249036(A238884(n+1))])`
-/

namespace A238266.P17655037642027905705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249036 (A238884 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061345 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A238266.P17655037642027905705

/-! ## A238266.P13066384048987493660

`eq[A322354(n+1), A330886(A066882(n))]`
-/

namespace A238266.P13066384048987493660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322354 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330886 (A066882 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238266.P13066384048987493660

/-! ## A238266.P14179265668215242167

`eq[A259936(n+1), A297155(A271060(n))]`
-/

namespace A238266.P14179265668215242167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (A271060 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238266.P14179265668215242167

/-! ## A238266.P7284616699908957674

`eq[A293810(n+1), A297155(A271060(n))]`
-/

namespace A238266.P7284616699908957674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293810 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (A271060 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238266.P7284616699908957674

/-! ## A238266.P3140583257293468507

`eq[A297155(A271060(n)), A333175(n+1)]`
-/

namespace A238266.P3140583257293468507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (A271060 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333175 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A238266.P3140583257293468507

/-!
# A238275: a(n) = (4*7^n - 1)/3.

The programs for A238275, the canonical program `A238275.P6328807643074952866` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238275 has offset 0).

The definition of A238275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*7^n-1)/3` (program `A238275.P12962919538591333792`, by `A238275.P12962919538591333792.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238275.P7490757423040839578

`ogf((1+x)/(1-8x+7x^2))`
-/

namespace A238275.P7490757423040839578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -8, 7] n

end

end A238275.P7490757423040839578

namespace A238275

/-- `ogf((1+x)/(1-8x+7x^2))` -/
def P7490757423040839578.Spec : Prop :=
  ∀ n, P7490757423040839578.a n = A238275 n

/-- Found by the tactic `generating_function`. -/
theorem P7490757423040839578.correct : P7490757423040839578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238275, Nat.add_sub_cancel, A238275.P7490757423040839578.a, A238275.P6328807643074952866.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238275

/-! ## A238275.P6328807643074952866

`7*a(n-1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238275

/-- `7*a(n-1)+2` -/
def P6328807643074952866.Spec : Prop :=
  ∀ n, (P6328807643074952866.a n : ℤ) = A238275 n

theorem P6328807643074952866.correct : P6328807643074952866.Spec := by
  intro n
  simp only [A238275]

end A238275

/-! ## A238275.P12962919538591333792

`(4*7^n-1)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A238275.P12962919538591333792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 7 ^ n : ℤ) - 1 : ℚ) / 3

end

end A238275.P12962919538591333792

namespace A238275

/-- `(4*7^n-1)/3` -/
def P12962919538591333792.Spec : Prop :=
  ∀ n, P12962919538591333792.a n = (A238275 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12962919538591333792.correct : P12962919538591333792.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A238275, Nat.add_sub_cancel, A238275.P12962919538591333792.a, A238275.P6328807643074952866.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A238275, Nat.add_sub_cancel, A238275.P12962919538591333792.a, A238275.P6328807643074952866.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A238275

/-! ## A238275.P4812171370326866590

`∑{#}[n, A112468(C(n+1, 2)+#)*8^#]`
-/

namespace A238275.P4812171370326866590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112468 (Nat.choose (n + 1) 2 + k) * (8 ^ k : ℤ)

end

end A238275.P4812171370326866590

namespace A238275

/-- `∑{#}[n, A112468(C(n+1, 2)+#)*8^#]` -/
def P4812171370326866590.Spec : Prop :=
  ∀ n, P4812171370326866590.a n = A238275 n

end A238275

/-! ## A238275.P15078255678082357908

`record[2+7*T(n-1,k)]` with `a(0)=1`
-/

namespace A238275.P15078255678082357908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 + 7 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238275.P15078255678082357908

namespace A238275

/-- `record[2+7*T(n-1,k)]` -/
def P15078255678082357908.Spec : Prop :=
  ∀ n, (P15078255678082357908.a n : ℤ) = A238275 n

end A238275

/-! ## A238275.P9225251024736993706

`lcm(7, a(n-1))+2` with `a(0)=1`
-/

namespace A238275.P9225251024736993706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 7 (a (n - 1)) + 2

end

end A238275.P9225251024736993706

namespace A238275

/-- `lcm(7, a(n-1))+2` -/
def P9225251024736993706.Spec : Prop :=
  ∀ n, (P9225251024736993706.a n : ℤ) = A238275 n

end A238275

/-! ## A238275.P7486712445335875292

`∑[7*a(n-1)]` with `a(0)=1, a(1)=8`
-/

namespace A238275.P7486712445335875292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238275.P7486712445335875292

namespace A238275

/-- `∑[7*a(n-1)]` -/
def P7486712445335875292.Spec : Prop :=
  ∀ n, (P7486712445335875292.a n : ℤ) = A238275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7486712445335875292.correct : P7486712445335875292.Spec := by
  sequence_tactic Tactics.keepers_merged [A238275] [A238275.P7486712445335875292.f1, A238275.P7486712445335875292.a, A238275.P6328807643074952866.a] []

end A238275

/-! ## A238275.P13161607313347948732

`9-7*(1-a(n-1))` with `a(0)=1`
-/

namespace A238275.P13161607313347948732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  9 - 7 * (1 - a (n - 1))

end

end A238275.P13161607313347948732

namespace A238275

/-- `9-7*(1-a(n-1))` -/
def P13161607313347948732.Spec : Prop :=
  ∀ n, P13161607313347948732.a n = A238275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13161607313347948732.correct : P13161607313347948732.Spec := by
  sequence_tactic Tactics.keepers_merged [A238275] [A238275.P13161607313347948732.a, A238275.P6328807643074952866.a] []

end A238275

/-! ## A238275.P8628940157170727051

`∑[A003950(n)]`
-/

namespace A238275.P8628940157170727051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003950 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238275.P8628940157170727051

namespace A238275

/-- `∑[A003950(n)]` -/
def P8628940157170727051.Spec : Prop :=
  ∀ n, P8628940157170727051.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8628940157170727051.correct : P8628940157170727051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P8628940157170727051.f1, A238275.P8628940157170727051.a, A238275.P6328807643074952866.a] [A003950, A003950.P13067891081820521271.a]

end A238275

/-! ## A238275.P17435344048013953000

`2-A165759(n)`
-/

namespace A238275.P17435344048013953000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A165759 n

end

end A238275.P17435344048013953000

namespace A238275

/-- `2-A165759(n)` -/
def P17435344048013953000.Spec : Prop :=
  ∀ n, P17435344048013953000.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17435344048013953000.correct : P17435344048013953000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P17435344048013953000.a, A238275.P6328807643074952866.a] [A165759, A165759.P16346398038910171855.a]

end A238275

/-! ## A238275.P3442158507487542678

`2*A083076(n)-1`
-/

namespace A238275.P3442158507487542678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083076 n - 1

end

end A238275.P3442158507487542678

namespace A238275

/-- `2*A083076(n)-1` -/
def P3442158507487542678.Spec : Prop :=
  ∀ n, P3442158507487542678.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3442158507487542678.correct : P3442158507487542678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P3442158507487542678.a, A238275.P6328807643074952866.a] [A083076, A083076.P6993246293120151656.a]

end A238275

/-! ## A238275.P1576943051763878842

`8*A023000(n)+1`
-/

namespace A238275.P1576943051763878842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A023000 n + 1

end

end A238275.P1576943051763878842

namespace A238275

/-- `8*A023000(n)+1` -/
def P1576943051763878842.Spec : Prop :=
  ∀ n, P1576943051763878842.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1576943051763878842.correct : P1576943051763878842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P1576943051763878842.a, A238275.P6328807643074952866.a] [A023000, A023000.P211291010459174643.a]

end A238275

/-! ## A238275.P18290733378170728517

`∑[2*A270471(n)]-1`
-/

namespace A238275.P18290733378170728517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270471 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A238275.P18290733378170728517

namespace A238275

/-- `∑[2*A270471(n)]-1` -/
def P18290733378170728517.Spec : Prop :=
  ∀ n, P18290733378170728517.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18290733378170728517.correct : P18290733378170728517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P18290733378170728517.f1, A238275.P18290733378170728517.a, A238275.P6328807643074952866.a] [A270471, A270471.P17034592278229232650.a]

end A238275

/-! ## A238275.P12737726551725439873

`2*A125823(n+1)+1`
-/

namespace A238275.P12737726551725439873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125823 (n + 1) + 1

end

end A238275.P12737726551725439873

namespace A238275

/-- `2*A125823(n+1)+1` -/
def P12737726551725439873.Spec : Prop :=
  ∀ n, P12737726551725439873.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12737726551725439873.correct : P12737726551725439873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P12737726551725439873.a, A238275.P6328807643074952866.a] [A125823, A125823.P2020533486064689850.a]

end A238275

/-! ## A238275.P14204572871781688523

`4*A125725(n+1)+1`
-/

namespace A238275.P14204572871781688523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A125725 (n + 1) + 1

end

end A238275.P14204572871781688523

namespace A238275

/-- `4*A125725(n+1)+1` -/
def P14204572871781688523.Spec : Prop :=
  ∀ n, P14204572871781688523.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14204572871781688523.correct : P14204572871781688523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P14204572871781688523.a, A238275.P6328807643074952866.a] [A125725, A125725.P5826183713211194758.a]

end A238275

/-! ## A238275.P15304964134342619856

`∑{#}[n, C(n, #)*A270576(#)]`
-/

namespace A238275.P15304964134342619856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A270576 k

end

end A238275.P15304964134342619856

namespace A238275

/-- `∑{#}[n, C(n, #)*A270576(#)]` -/
def P15304964134342619856.Spec : Prop :=
  ∀ n, P15304964134342619856.a n = A238275 n

end A238275

/-! ## A238275.P8348862190631550644

`∑[A040000(n)*A270471(n)]`
-/

namespace A238275.P8348862190631550644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A270471 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238275.P8348862190631550644

namespace A238275

/-- `∑[A040000(n)*A270471(n)]` -/
def P8348862190631550644.Spec : Prop :=
  ∀ n, P8348862190631550644.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8348862190631550644.correct : P8348862190631550644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P8348862190631550644.f1, A238275.P8348862190631550644.a, A238275.P6328807643074952866.a] [A040000, A040000.P13981935369101830614.a, A270471, A270471.P17034592278229232650.a]

end A238275

/-! ## A238275.P13441848677585839925

`A023000(n+1)+A023000(n)`
-/

namespace A238275.P13441848677585839925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 (n + 1) + A023000 n

end

end A238275.P13441848677585839925

namespace A238275

/-- `A023000(n+1)+A023000(n)` -/
def P13441848677585839925.Spec : Prop :=
  ∀ n, P13441848677585839925.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13441848677585839925.correct : P13441848677585839925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P13441848677585839925.a, A238275.P6328807643074952866.a] [A023000, A023000.P211291010459174643.a]

end A238275

/-! ## A238275.P18055497934245496334

`A034494(n)+A083067(n)-1`
-/

namespace A238275.P18055497934245496334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 n + (A083067 n - 1)

end

end A238275.P18055497934245496334

namespace A238275

/-- `A034494(n)+A083067(n)-1` -/
def P18055497934245496334.Spec : Prop :=
  ∀ n, P18055497934245496334.a n = A238275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18055497934245496334.correct : P18055497934245496334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238275] [A238275.P18055497934245496334.a, A238275.P6328807643074952866.a] [A034494, A034494.P6152540667453221608.a, A083067, A083067.P5740607754180906809.a]

end A238275

/-!
# A238276: a(n) = (9*8^n - 2)/7.

The programs for A238276, the canonical program `A238276.P918627816755112348` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238276 has offset 0).

The definition of A238276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9*8^n-2)/7` (program `A238276.P5840151754709688763`, by `A238276.P5840151754709688763.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238276.P14673042731664511772

`ogf((1+x)/(1-9x+8x^2))`
-/

namespace A238276.P14673042731664511772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -9, 8] n

end

end A238276.P14673042731664511772

namespace A238276

/-- `ogf((1+x)/(1-9x+8x^2))` -/
def P14673042731664511772.Spec : Prop :=
  ∀ n, P14673042731664511772.a n = A238276 n

/-- Found by the tactic `generating_function`. -/
theorem P14673042731664511772.correct : P14673042731664511772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238276, Nat.add_sub_cancel, A238276.P14673042731664511772.a, A238276.P918627816755112348.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238276

/-! ## A238276.P918627816755112348

`8*a(n-1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238276

/-- `8*a(n-1)+2` -/
def P918627816755112348.Spec : Prop :=
  ∀ n, (P918627816755112348.a n : ℤ) = A238276 n

theorem P918627816755112348.correct : P918627816755112348.Spec := by
  intro n
  simp only [A238276]

end A238276

/-! ## A238276.P5840151754709688763

`(9*8^n-2)/7`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A238276.P5840151754709688763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 8 ^ n : ℤ) - 2 : ℚ) / 7

end

end A238276.P5840151754709688763

namespace A238276

/-- `(9*8^n-2)/7` -/
def P5840151754709688763.Spec : Prop :=
  ∀ n, P5840151754709688763.a n = (A238276 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5840151754709688763.correct : P5840151754709688763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A238276, Nat.add_sub_cancel, A238276.P5840151754709688763.a, A238276.P918627816755112348.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A238276, Nat.add_sub_cancel, A238276.P5840151754709688763.a, A238276.P918627816755112348.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A238276

/-! ## A238276.P13847279896638540118

`∑{#}[n, A112468(C(n+1, 2)+#)*9^#]`
-/

namespace A238276.P13847279896638540118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112468 (Nat.choose (n + 1) 2 + k) * (9 ^ k : ℤ)

end

end A238276.P13847279896638540118

namespace A238276

/-- `∑{#}[n, A112468(C(n+1, 2)+#)*9^#]` -/
def P13847279896638540118.Spec : Prop :=
  ∀ n, P13847279896638540118.a n = A238276 n

end A238276

/-! ## A238276.P417102965646128530

`record[2+8*T(n-1,k)]` with `a(0)=1`
-/

namespace A238276.P417102965646128530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 + 8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238276.P417102965646128530

namespace A238276

/-- `record[2+8*T(n-1,k)]` -/
def P417102965646128530.Spec : Prop :=
  ∀ n, (P417102965646128530.a n : ℤ) = A238276 n

end A238276

/-! ## A238276.P6141101292526891629

`record[xor(2, 8*T(n-1,k))]` with `a(0)=1`
-/

namespace A238276.P6141101292526891629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.xor 2 (8 * SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238276.P6141101292526891629

namespace A238276

/-- `record[xor(2, 8*T(n-1,k))]` -/
def P6141101292526891629.Spec : Prop :=
  ∀ n, (P6141101292526891629.a n : ℤ) = A238276 n

end A238276

/-! ## A238276.P12592201963602680424

`or(2, 8*a(n-1))` with `a(0)=1`
-/

namespace A238276.P12592201963602680424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 (8 * a (n - 1))

end

end A238276.P12592201963602680424

namespace A238276

/-- `or(2, 8*a(n-1))` -/
def P12592201963602680424.Spec : Prop :=
  ∀ n, (P12592201963602680424.a n : ℤ) = A238276 n

end A238276

/-! ## A238276.P1860926573191061330

`xor(2, 8*a(n-1))` with `a(0)=1`
-/

namespace A238276.P1860926573191061330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 2 (8 * a (n - 1))

end

end A238276.P1860926573191061330

namespace A238276

/-- `xor(2, 8*a(n-1))` -/
def P1860926573191061330.Spec : Prop :=
  ∀ n, (P1860926573191061330.a n : ℤ) = A238276 n

end A238276

/-! ## A238276.P10841257236876409484

`∑[8*a(n-1)]` with `a(0)=1, a(1)=9`
-/

namespace A238276.P10841257236876409484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238276.P10841257236876409484

namespace A238276

/-- `∑[8*a(n-1)]` -/
def P10841257236876409484.Spec : Prop :=
  ∀ n, (P10841257236876409484.a n : ℤ) = A238276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10841257236876409484.correct : P10841257236876409484.Spec := by
  sequence_tactic Tactics.keepers_merged [A238276] [A238276.P10841257236876409484.f1, A238276.P10841257236876409484.a, A238276.P918627816755112348.a] []

end A238276

/-! ## A238276.P8006594382900168856

`10-8*(1-a(n-1))` with `a(0)=1`
-/

namespace A238276.P8006594382900168856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 - 8 * (1 - a (n - 1))

end

end A238276.P8006594382900168856

namespace A238276

/-- `10-8*(1-a(n-1))` -/
def P8006594382900168856.Spec : Prop :=
  ∀ n, P8006594382900168856.a n = A238276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8006594382900168856.correct : P8006594382900168856.Spec := by
  sequence_tactic Tactics.keepers_merged [A238276] [A238276.P8006594382900168856.a, A238276.P918627816755112348.a] []

end A238276

/-! ## A238276.P10183216448249608009

`a(n-1)/(1/2)^3+2` with `a(0)=1`
-/

namespace A238276.P10183216448249608009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 3 + 2

end

end A238276.P10183216448249608009

namespace A238276

/-- `a(n-1)/(1/2)^3+2` -/
def P10183216448249608009.Spec : Prop :=
  ∀ n, P10183216448249608009.a n = (A238276 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10183216448249608009.correct : P10183216448249608009.Spec := by
  sequence_tactic Tactics.offset_window_closers [A238276] [A238276.P10183216448249608009.a, A238276.P918627816755112348.a] []

end A238276

/-! ## A238276.P1395217658934787222

`∑[a(n-1)+lcm(7, a(n-1))]` with `a(0)=1, a(1)=9`
-/

namespace A238276.P1395217658934787222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f1 =>
  f1 (n - 1) + Nat.lcm 7 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238276.P1395217658934787222

namespace A238276

/-- `∑[a(n-1)+lcm(7, a(n-1))]` -/
def P1395217658934787222.Spec : Prop :=
  ∀ n, (P1395217658934787222.a n : ℤ) = A238276 n

end A238276

/-! ## A238276.P1071478911886978878

`∑[A003951(n)]`
-/

namespace A238276.P1071478911886978878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238276.P1071478911886978878

namespace A238276

/-- `∑[A003951(n)]` -/
def P1071478911886978878.Spec : Prop :=
  ∀ n, P1071478911886978878.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1071478911886978878.correct : P1071478911886978878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P1071478911886978878.f1, A238276.P1071478911886978878.a, A238276.P918627816755112348.a] [A003951, A003951.P6918298292104625168.a]

end A238276

/-! ## A238276.P16231880439862381793

`2-A165760(n)`
-/

namespace A238276.P16231880439862381793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A165760 n

end

end A238276.P16231880439862381793

namespace A238276

/-- `2-A165760(n)` -/
def P16231880439862381793.Spec : Prop :=
  ∀ n, P16231880439862381793.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16231880439862381793.correct : P16231880439862381793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P16231880439862381793.a, A238276.P918627816755112348.a] [A165760, A165760.P7576848393789180957.a]

end A238276

/-! ## A238276.P16709512657598057374

`3*A083713(n)+1`
-/

namespace A238276.P16709512657598057374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A083713 n + 1

end

end A238276.P16709512657598057374

namespace A238276

/-- `3*A083713(n)+1` -/
def P16709512657598057374.Spec : Prop :=
  ∀ n, P16709512657598057374.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16709512657598057374.correct : P16709512657598057374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P16709512657598057374.a, A238276.P918627816755112348.a] [A083713, A083713.P456893015698176146.a]

end A238276

/-! ## A238276.P9484849347160815434

`9*A023001(n)+1`
-/

namespace A238276.P9484849347160815434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A023001 n + 1

end

end A238276.P9484849347160815434

namespace A238276

/-- `9*A023001(n)+1` -/
def P9484849347160815434.Spec : Prop :=
  ∀ n, P9484849347160815434.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9484849347160815434.correct : P9484849347160815434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P9484849347160815434.a, A238276.P918627816755112348.a] [A023001, A023001.P9482498461707251472.a]

end A238276

/-! ## A238276.P411437876811460936

`ceil((∑[A003945(n)^3]+1)/3)`
-/

namespace A238276.P411437876811460936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 3⌉

end

end A238276.P411437876811460936

namespace A238276

/-- `ceil((∑[A003945(n)^3]+1)/3)` -/
def P411437876811460936.Spec : Prop :=
  ∀ n, P411437876811460936.a n = A238276 n

end A238276

/-! ## A238276.P10643793572331246482

`A083713(n)+A083068(n)`
-/

namespace A238276.P10643793572331246482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083713 n + A083068 n

end

end A238276.P10643793572331246482

namespace A238276

/-- `A083713(n)+A083068(n)` -/
def P10643793572331246482.Spec : Prop :=
  ∀ n, P10643793572331246482.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10643793572331246482.correct : P10643793572331246482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P10643793572331246482.a, A238276.P918627816755112348.a] [A083068, A083068.P6305258557678750166.a, A083713, A083713.P456893015698176146.a]

end A238276

/-! ## A238276.P5962928015345100911

`∑[A013730(n)]-A001018(n)`
-/

namespace A238276.P5962928015345100911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001018 n

end

end A238276.P5962928015345100911

namespace A238276

/-- `∑[A013730(n)]-A001018(n)` -/
def P5962928015345100911.Spec : Prop :=
  ∀ n, P5962928015345100911.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5962928015345100911.correct : P5962928015345100911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P5962928015345100911.f1, A238276.P5962928015345100911.a, A238276.P918627816755112348.a] [A001018, A001018.P5588564631493008987.a, A013730, A013730.P2917030097575924018.a]

end A238276

/-! ## A238276.P15151368966913614206

`A023001(n+1)+A023001(n)`
-/

namespace A238276.P15151368966913614206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 (n + 1) + A023001 n

end

end A238276.P15151368966913614206

namespace A238276

/-- `A023001(n+1)+A023001(n)` -/
def P15151368966913614206.Spec : Prop :=
  ∀ n, P15151368966913614206.a n = A238276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15151368966913614206.correct : P15151368966913614206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238276] [A238276.P15151368966913614206.a, A238276.P918627816755112348.a] [A023001, A023001.P9482498461707251472.a]

end A238276

/-!
# A238277: a(n) = |{0 <= k < n: the number of primes in the interval (k*n, (k+1)*n] is a square}|.

The programs for A238277, there is no canonical definition to state claims against.
-/

/-! ## A238277.P1039139001677224662

`A001221(A241743(3*(n+1))+A119034(n+1))`
-/

namespace A238277.P1039139001677224662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A241743 (3 * (n + 1)) + A119034 (n + 1)).toNat

end

end A238277.P1039139001677224662

/-!
# A238279: Triangle read by rows: T(n,k) is the number of compositions of n into nonzero parts with k parts directly followed by a different part, n>=0, 0<=k<=A004523(n-1).

The programs for A238279, there is no canonical definition to state claims against.
-/

/-! ## A238279.P9410445426835370134

`A238130(lt[0, A238130(n)])`
-/

namespace A238279.P9410445426835370134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238130 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A238279.P9410445426835370134

/-! ## A238279.P2398620395063593496

`filter[A238130(n), A054977(#)]`
-/

namespace A238279.P2398620395063593496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A054977 (f1 j).toNat = 1) n)

end

end A238279.P2398620395063593496

/-! ## A238279.P1806633740099505450

`filter[A238130(n), A057427(#)]`
-/

namespace A238279.P1806633740099505450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057427 (f1 j).toNat = 1) n)

end

end A238279.P1806633740099505450

/-!
# A238280: Irregular triangle read by rows, T(n,k) = Sum_{i = 1..n} k mod i, k = 1..m where m = lcm(1..n).

The programs for A238280, there is no canonical definition to state claims against.
-/

/-! ## A238280.P1569834729881952411

`A022101(A062279(n))%A002024(n+1)`
-/

namespace A238280.P1569834729881952411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022101 (A062279 n).toNat) (A002024 (n + 1))

end

end A238280.P1569834729881952411

/-!
# A238282: Number of (n+1)X(2+1) 0..3 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238282, there is no canonical definition to state claims against.
-/

/-! ## A238282.P14265002855034125889

`A238287(∑[n+1]+2)`
-/

namespace A238282.P14265002855034125889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238282.P14265002855034125889

/-! ## A238282.P2614554632454538729

`record[root(A238287(n+2), A194959(n+1))]`
-/

namespace A238282.P2614554632454538729
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238287 (n + 2) : ℝ) ^ (1 / (A194959 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238282.P2614554632454538729

/-! ## A238282.P10406668513068823091

`record[A238287(Δ[A003453(n+5)])]`
-/

namespace A238282.P10406668513068823091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238282.P10406668513068823091

/-!
# A238283: Number of (n+1) X (3+1) 0..3 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238283, there is no canonical definition to state claims against.
-/

/-! ## A238283.P6308941226867185263

`A238287(∑[n+2]+4)`
-/

namespace A238283.P6308941226867185263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238283.P6308941226867185263

/-!
# A238284: Number of (n+1)X(4+1) 0..3 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238284, there is no canonical definition to state claims against.
-/

/-! ## A238284.P2075051159325360963

`A238287(A055999(n)+10)`
-/

namespace A238284.P2075051159325360963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (A055999 n + 10).toNat

end

end A238284.P2075051159325360963

/-! ## A238284.P11930994410341246576

`A238287(A141214(n+1))`
-/

namespace A238284.P11930994410341246576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (A141214 (n + 1)).toNat

end

end A238284.P11930994410341246576

/-!
# A238285: Number of (n+1)X(5+1) 0..3 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238285, there is no canonical definition to state claims against.
-/

/-! ## A238285.P9141713875945860120

`A238287(A167499(n+3))`
-/

namespace A238285.P9141713875945860120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (A167499 (n + 3)).toNat

end

end A238285.P9141713875945860120

/-! ## A238285.P10885921224690105689

`A238287(Δ[A264443(n)])`
-/

namespace A238285.P10885921224690105689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (f1 (n + 1) - f1 n).toNat

end

end A238285.P10885921224690105689

/-!
# A238286: Number of (n+1)X(6+1) 0..3 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238286, there is no canonical definition to state claims against.
-/

/-! ## A238286.P11990536222704072720

`A238287(A374007(n+1))`
-/

namespace A238286.P11990536222704072720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238287 (A374007 (n + 1)).toNat

end

end A238286.P11990536222704072720

/-!
# A238288: Triangle read by rows T(n,k), n>=1, k>=1, in which column k lists the positive integers interleaved with k-1 zeros, but starting from 2*k at row k^2.

The programs for A238288, there is no canonical definition to state claims against.
-/

/-! ## A238288.P6399788664438288092

`(3-A212119(n+1))*A237273(n+1)`
-/

namespace A238288.P6399788664438288092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A212119 (n + 1)) * A237273 (n + 1)

end

end A238288.P6399788664438288092

/-! ## A238288.P17675396556974922604

`A237273(n+1)+A037213(A294721(n+1))`
-/

namespace A238288.P17675396556974922604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237273 (n + 1) + A037213 (A294721 (n + 1)).toNat

end

end A238288.P17675396556974922604

/-!
# A238290: a(n+1) = a(n) + 6 + 2*(n - 2*floor(n/2)) for n > 0, a(0) = 0.

The programs for A238290, the canonical program `A238290.P3277656587537839344` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238290 has offset 0).

The definition of A238290 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238290.P3277656587537839344

`ogf((8x+6x^2)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238290

/-- `ogf((8x+6x^2)/(1-x-x^2+x^3))` -/
def P3277656587537839344.Spec : Prop :=
  ∀ n, P3277656587537839344.a n = A238290 n

theorem P3277656587537839344.correct : P3277656587537839344.Spec := by
  intro n
  simp only [A238290]

end A238290

/-! ## A238290.P3679174401209293486

`(14*n-(-1)^n+1)/2`
-/

namespace A238290.P3679174401209293486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((14 * n : ℤ) - (-1) ^ n + 1 : ℚ) / 2

end

end A238290.P3679174401209293486

namespace A238290

/-- `(14*n-(-1)^n+1)/2` -/
def P3679174401209293486.Spec : Prop :=
  ∀ n, P3679174401209293486.a n = (A238290 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3679174401209293486.correct : P3679174401209293486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238290, Nat.add_sub_cancel, A238290.P3679174401209293486.a, A238290.P3277656587537839344.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238290

/-! ## A238290.P12753826677873807260

`2*A047345(n+1)`
-/

namespace A238290.P12753826677873807260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047345 (n + 1)

end

end A238290.P12753826677873807260

namespace A238290

/-- `2*A047345(n+1)` -/
def P12753826677873807260.Spec : Prop :=
  ∀ n, P12753826677873807260.a n = A238290 n

end A238290

/-! ## A238290.P16724969086874760030

`fp[or(1, n)/7]`
-/

namespace A238290.P16724969086874760030
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℚ) / 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A238290.P16724969086874760030

namespace A238290

/-- `fp[or(1, n)/7]` -/
def P16724969086874760030.Spec : Prop :=
  ∀ n, (P16724969086874760030.a n : ℤ) = A238290 n

end A238290

/-! ## A238290.P4885116130258695016

`fp[xor(1, n)/7]`
-/

namespace A238290.P4885116130258695016
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n : ℚ) / 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A238290.P4885116130258695016

namespace A238290

/-- `fp[xor(1, n)/7]` -/
def P4885116130258695016.Spec : Prop :=
  ∀ n, (P4885116130258695016.a n : ℤ) = A238290 n

end A238290

/-! ## A238290.P5610582034337799055

`7*n+n%2`
-/

namespace A238290.P5610582034337799055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n + n % 2

end

end A238290.P5610582034337799055

namespace A238290

/-- `7*n+n%2` -/
def P5610582034337799055.Spec : Prop :=
  ∀ n, (P5610582034337799055.a n : ℤ) = A238290 n

/-- Found by the tactic `generating_function`. -/
theorem P5610582034337799055.correct : P5610582034337799055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238290, Nat.add_sub_cancel, A238290.P5610582034337799055.a, A238290.P3277656587537839344.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238290

/-! ## A238290.P18158125420396306232

`and(1, n)+7*n`
-/

namespace A238290.P18158125420396306232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 7 * n

end

end A238290.P18158125420396306232

namespace A238290

/-- `and(1, n)+7*n` -/
def P18158125420396306232.Spec : Prop :=
  ∀ n, (P18158125420396306232.a n : ℤ) = A238290 n

end A238290

/-! ## A238290.P6687257918462690523

`8*n-and(n, -2)`
-/

namespace A238290.P6687257918462690523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) - Int.land (n : ℤ) (-2)

end

end A238290.P6687257918462690523

namespace A238290

/-- `8*n-and(n, -2)` -/
def P6687257918462690523.Spec : Prop :=
  ∀ n, P6687257918462690523.a n = A238290 n

end A238290

/-! ## A238290.P17859265522629488238

`a(n-2)+14` with `a(0)=0, a(1)=8`
-/

namespace A238290.P17859265522629488238
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n a =>
  a (n - 2) + 14

end

end A238290.P17859265522629488238

namespace A238290

/-- `a(n-2)+14` -/
def P17859265522629488238.Spec : Prop :=
  ∀ n, (P17859265522629488238.a n : ℤ) = A238290 n

/-- Found by the tactic `generating_function`. -/
theorem P17859265522629488238.correct : P17859265522629488238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238290, Nat.add_sub_cancel, A238290.P17859265522629488238.a, A238290.P3277656587537839344.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238290

/-! ## A238290.P2317744788085415556

`1-or(1, -(7*n))`
-/

namespace A238290.P2317744788085415556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.lor 1 (-(7 * n : ℤ))

end

end A238290.P2317744788085415556

namespace A238290

/-- `1-or(1, -(7*n))` -/
def P2317744788085415556.Spec : Prop :=
  ∀ n, P2317744788085415556.a n = A238290 n

end A238290

/-! ## A238290.P1608874400677809486

`filter[2*n, (#%7)!]`
-/

namespace A238290.P1608874400677809486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.factorial (f1 j % 7) = 1) n)

end

end A238290.P1608874400677809486

namespace A238290

/-- `filter[2*n, (#%7)!]` -/
def P1608874400677809486.Spec : Prop :=
  ∀ n, (P1608874400677809486.a n : ℤ) = A238290 n

end A238290

/-! ## A238290.P10368256498839675250

`or(1, 7*(n+1))-7`
-/

namespace A238290.P10368256498839675250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (7 * (n + 1)) : ℤ) - 7

end

end A238290.P10368256498839675250

namespace A238290

/-- `or(1, 7*(n+1))-7` -/
def P10368256498839675250.Spec : Prop :=
  ∀ n, P10368256498839675250.a n = A238290 n

end A238290

/-! ## A238290.P2431215645136085448

`∑[abs(a(n-2))]` with `a(0)=0, a(1)=8, a(2)=6`
-/

namespace A238290.P2431215645136085448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 8, 6] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238290.P2431215645136085448

namespace A238290

/-- `∑[abs(a(n-2))]` -/
def P2431215645136085448.Spec : Prop :=
  ∀ n, (P2431215645136085448.a n : ℤ) = A238290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2431215645136085448.correct : P2431215645136085448.Spec := by
  sequence_tactic Tactics.keepers_merged [A238290] [A238290.P2431215645136085448.f1, A238290.P2431215645136085448.a, A238290.P3277656587537839344.a] []

end A238290

/-! ## A238290.P350723423492395061

`∑[14-a(n-1)]` with `a(0)=0, a(1)=8`
-/

namespace A238290.P350723423492395061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  14 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238290.P350723423492395061

namespace A238290

/-- `∑[14-a(n-1)]` -/
def P350723423492395061.Spec : Prop :=
  ∀ n, P350723423492395061.a n = A238290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P350723423492395061.correct : P350723423492395061.Spec := by
  sequence_tactic Tactics.keepers_merged [A238290] [A238290.P350723423492395061.f1, A238290.P350723423492395061.a, A238290.P3277656587537839344.a] []

end A238290

/-! ## A238290.P2059839236757875336

`∑[∑[ogf((8x+6x^2)/(1+x))]]`
-/

namespace A238290.P2059839236757875336
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 6] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238290.P2059839236757875336

namespace A238290

/-- `∑[∑[ogf((8x+6x^2)/(1+x))]]` -/
def P2059839236757875336.Spec : Prop :=
  ∀ n, P2059839236757875336.a n = A238290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2059839236757875336.correct : P2059839236757875336.Spec := by
  sequence_tactic Tactics.keepers_merged [A238290] [A238290.P2059839236757875336.f2, A238290.P2059839236757875336.f1, A238290.P2059839236757875336.a, A238290.P3277656587537839344.a] []

end A238290

/-! ## A238290.P7617265458395443040

`A113803(n+1)-3`
-/

namespace A238290.P7617265458395443040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113803 (n + 1) - 3

end

end A238290.P7617265458395443040

namespace A238290

/-- `A113803(n+1)-3` -/
def P7617265458395443040.Spec : Prop :=
  ∀ n, P7617265458395443040.a n = A238290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7617265458395443040.correct : P7617265458395443040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238290] [A238290.P7617265458395443040.a, A238290.P3277656587537839344.a] [A113803, A113803.P12102167889894836236.a]

end A238290

/-! ## A238290.P6498438743365118563

`A272975(n+1)+n`
-/

namespace A238290.P6498438743365118563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272975 (n + 1) + (n : ℤ)

end

end A238290.P6498438743365118563

namespace A238290

/-- `A272975(n+1)+n` -/
def P6498438743365118563.Spec : Prop :=
  ∀ n, P6498438743365118563.a n = A238290 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6498438743365118563.correct : P6498438743365118563.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238290, Nat.add_sub_cancel, A238290.P6498438743365118563.a, A238290.P3277656587537839344.a, A272975, A272975.P16352445828115714520.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 8, 6] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238290

/-! ## A238290.P7254938707216677579

`A146951(n)+2*n`
-/

namespace A238290.P7254938707216677579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146951 n + (2 * n : ℤ)

end

end A238290.P7254938707216677579

namespace A238290

/-- `A146951(n)+2*n` -/
def P7254938707216677579.Spec : Prop :=
  ∀ n, P7254938707216677579.a n = A238290 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7254938707216677579.correct : P7254938707216677579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238290, Nat.add_sub_cancel, A238290.P7254938707216677579.a, A238290.P3277656587537839344.a, A146951, A146951.P14736667745214330705.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 8, 6] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 6, 4] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238290

/-! ## A238290.P9917558383726106708

`A173512(n)-(n+4)`
-/

namespace A238290.P9917558383726106708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173512 n - (n + 4 : ℤ)

end

end A238290.P9917558383726106708

namespace A238290

/-- `A173512(n)-(n+4)` -/
def P9917558383726106708.Spec : Prop :=
  ∀ n, P9917558383726106708.a n = A238290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9917558383726106708.correct : P9917558383726106708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238290] [A238290.P9917558383726106708.a, A238290.P3277656587537839344.a] [A173512, A173512.P11120696902860728187.a]

end A238290

/-! ## A238290.P13166400672214451973

`7*n+A000035(n)`
-/

namespace A238290.P13166400672214451973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) + A000035 n

end

end A238290.P13166400672214451973

namespace A238290

/-- `7*n+A000035(n)` -/
def P13166400672214451973.Spec : Prop :=
  ∀ n, P13166400672214451973.a n = A238290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13166400672214451973.correct : P13166400672214451973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238290] [A238290.P13166400672214451973.a, A238290.P3277656587537839344.a] [A000035, A000035.P2023072528413494694.a]

end A238290

/-!
# A238293: Number of (n+1) X (1+1) 0..3 arrays with the maximum plus the upper median minus the lower median of every 2 X 2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238293, there is no canonical definition to state claims against.
-/

/-! ## A238293.P4202825885098135965

`A238298(∑[n]+1)`
-/

namespace A238293.P4202825885098135965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A238293.P4202825885098135965

/-! ## A238293.P2541642436926590775

`record[A238298(A286234(n+1))]`
-/

namespace A238293.P2541642436926590775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (A286234 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238293.P2541642436926590775

/-! ## A238293.P5637766171403062988

`record[A238298(A000124(∑{digits}[n, #]))]`
-/

namespace A238293.P5637766171403062988
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (A000124 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238293.P5637766171403062988

/-! ## A238293.P7650855495677668368

`record[A010054(n)*A238298(n+1)]`
-/

namespace A238293.P7650855495677668368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A238298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238293.P7650855495677668368

/-!
# A238294: Number of (n+1)X(2+1) 0..3 arrays with the maximum plus the upper median minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238294, there is no canonical definition to state claims against.
-/

/-! ## A238294.P17789740077376248583

`A238298(∑[n+1]+2)`
-/

namespace A238294.P17789740077376248583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238294.P17789740077376248583

/-! ## A238294.P16942783133016826990

`record[root(A238298(n+2), A200370(n+1))]`
-/

namespace A238294.P16942783133016826990
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238298 (n + 2) : ℝ) ^ (1 / (A200370 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238294.P16942783133016826990

/-! ## A238294.P10339911908146336968

`record[gcd(A211399(n+1), A238298(n+3))]`
-/

namespace A238294.P10339911908146336968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A211399 (n + 1)) (A238298 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238294.P10339911908146336968

/-! ## A238294.P816637277398794143

`record[A238298(Δ[A003453(n+5)])]`
-/

namespace A238294.P816637277398794143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238294.P816637277398794143

/-! ## A238294.P719377610300302844

`record[root(A238298(n+2), A033185(n+2))]`
-/

namespace A238294.P719377610300302844
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238298 (n + 2) : ℝ) ^ (1 / (A033185 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238294.P719377610300302844

/-!
# A238295: Number of (n+1)X(3+1) 0..3 arrays with the maximum plus the upper median minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238295, there is no canonical definition to state claims against.
-/

/-! ## A238295.P15445377928329357220

`A238298(∑[n+2]+4)`
-/

namespace A238295.P15445377928329357220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238295.P15445377928329357220

/-!
# A238296: Number of (n+1)X(4+1) 0..3 arrays with the maximum plus the upper median minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238296, there is no canonical definition to state claims against.
-/

/-! ## A238296.P15912850033534593735

`A238298(∑[n+3]+7)`
-/

namespace A238296.P15912850033534593735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A238296.P15912850033534593735

/-!
# A238297: Number of (n+1)X(5+1) 0..3 arrays with the maximum plus the upper median minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238297, there is no canonical definition to state claims against.
-/

/-! ## A238297.P5786990426414673873

`A238298(A374005(n+1))`
-/

namespace A238297.P5786990426414673873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238298 (A374005 (n + 1)).toNat

end

end A238297.P5786990426414673873

/-!
# A238299: Second convolution of A107841.

The programs for A238299, the canonical program `A238299.P9906723637157957430` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238299 has offset 0).

The definition of A238299 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238299.P9906723637157957430

`(A107841(n+1)+A107841(n))/3`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A238299

/-- `(A107841(n+1)+A107841(n))/3` -/
def P9906723637157957430.Spec : Prop :=
  ∀ n, P9906723637157957430.a n = (A238299 n : ℚ)

end A238299

