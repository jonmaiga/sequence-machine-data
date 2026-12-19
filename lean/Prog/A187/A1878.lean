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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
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
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A187801: Pascal's triangle construction method applied to {1,1,2} as an initial term.

The programs for A187801, the canonical program `A187801.P9725530492111839525` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187801 has offset 2).

The definition of A187801 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187801.P9725530492111839525

`A087698(n+3)+A071919(n+2)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A187801

/-- `A087698(n+3)+A071919(n+2)` -/
def P9725530492111839525.Spec : Prop :=
  ∀ n, P9725530492111839525.a n = A187801 (n + 2)

theorem P9725530492111839525.correct : P9725530492111839525.Spec := by
  intro n
  simp only [A187801, Nat.add_sub_cancel]

end A187801

/-! ## A187801.P527896550397930061

`A097805(n+3)+A087698(n+3)`
-/

namespace A187801.P527896550397930061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 3) + A087698 (n + 3)

end

end A187801.P527896550397930061

namespace A187801

/-- `A097805(n+3)+A087698(n+3)` -/
def P527896550397930061.Spec : Prop :=
  ∀ n, P527896550397930061.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P10660303646181401342

`Δ[A072405(n+2)]+A007318(n+2)`
-/

namespace A187801.P10660303646181401342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072405 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A007318 (n + 2)

end

end A187801.P10660303646181401342

namespace A187801

/-- `Δ[A072405(n+2)]+A007318(n+2)` -/
def P10660303646181401342.Spec : Prop :=
  ∀ n, P10660303646181401342.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P5079210282961846286

`Δ[A102363(n+2)+A072405(n+2)]`
-/

namespace A187801.P5079210282961846286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 2) + A072405 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187801.P5079210282961846286

namespace A187801

/-- `Δ[A102363(n+2)+A072405(n+2)]` -/
def P5079210282961846286.Spec : Prop :=
  ∀ n, P5079210282961846286.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P7103207103160719355

`A014473(n+3)+∑[A182533(n+3)]`
-/

namespace A187801.P7103207103160719355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182533 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 (n + 3) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187801.P7103207103160719355

namespace A187801

/-- `A014473(n+3)+∑[A182533(n+3)]` -/
def P7103207103160719355.Spec : Prop :=
  ∀ n, P7103207103160719355.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P5568268276694532868

`Δ[A102363(n+3)-A323211(n+2)]`
-/

namespace A187801.P5568268276694532868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (n + 3) - A323211 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187801.P5568268276694532868

namespace A187801

/-- `Δ[A102363(n+3)-A323211(n+2)]` -/
def P5568268276694532868.Spec : Prop :=
  ∀ n, P5568268276694532868.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P7863064080957912528

`A028275(n+2)+A072405(n+3)-A028262(n+2)`
-/

namespace A187801.P7863064080957912528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028275 (n + 2) + (A072405 (n + 3) - A028262 (n + 2))

end

end A187801.P7863064080957912528

namespace A187801

/-- `A028275(n+2)+A072405(n+3)-A028262(n+2)` -/
def P7863064080957912528.Spec : Prop :=
  ∀ n, P7863064080957912528.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P6630696261710971129

`A005843(A072405(n+3))-A071919(n+3)`
-/

namespace A187801.P6630696261710971129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A072405 (n + 3)).toNat - A071919 (n + 3)

end

end A187801.P6630696261710971129

namespace A187801

/-- `A005843(A072405(n+3))-A071919(n+3)` -/
def P6630696261710971129.Spec : Prop :=
  ∀ n, P6630696261710971129.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P323790481175366642

`A071919(n+2)+abs(A118400(n+3))`
-/

namespace A187801.P323790481175366642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 (n + 2) + |A118400 (n + 3)|

end

end A187801.P323790481175366642

namespace A187801

/-- `A071919(n+2)+abs(A118400(n+3))` -/
def P323790481175366642.Spec : Prop :=
  ∀ n, P323790481175366642.a n = A187801 (n + 2)

end A187801

/-! ## A187801.P16970874645983881136

`A097805(n+3)+abs(A118400(n+3))`
-/

namespace A187801.P16970874645983881136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (n + 3) + |A118400 (n + 3)|

end

end A187801.P16970874645983881136

namespace A187801

/-- `A097805(n+3)+abs(A118400(n+3))` -/
def P16970874645983881136.Spec : Prop :=
  ∀ n, P16970874645983881136.a n = A187801 (n + 2)

end A187801

/-!
# A187805: Numbers n such that (7^n + 6^n)/13 is prime.

The programs for A187805, there is no canonical definition to state claims against.
-/

/-! ## A187805.P10071778596104127488

`record[p?[A145102(2*n)]]`
-/

namespace A187805.P10071778596104127488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145102 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187805.P10071778596104127488

/-!
# A187806: G.f.: 1/(1-x) = Sum_{n>=0} a(n)*x^n * Product_{k=1..n+1} (1-k*x).

The programs for A187806, there is no canonical definition to state claims against.
-/

/-! ## A187806.P14993809506912397623

`A364019(A368927(n))`
-/

namespace A187806.P14993809506912397623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364019 (A368927 n).toNat

end

end A187806.P14993809506912397623

/-! ## A187806.P9042670009976213027

`∑[A055938(A135746(n))-1]`
-/

namespace A187806.P9042670009976213027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055938 (A135746 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187806.P9042670009976213027

/-!
# A187808: a(n) = |{0<=k<n: 2k+3, n(n-k)-1, n(n+k)-1 are all prime}|.

The programs for A187808, there is no canonical definition to state claims against.
-/

/-! ## A187808.P14246505288249314940

`A001222((6^n+8^n+1)%((n+1)*floor(2^(n+1)/(n+1))))`
-/

namespace A187808.P14246505288249314940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.tmod (6 ^ n + (8 ^ n + 1) : ℤ) ((n + 1 : ℤ) * ⌊(2 ^ (n + 1) : ℚ) / (n + 1 : ℚ)⌋)).toNat

end

end A187808.P14246505288249314940

/-! ## A187808.P11037184012488368191

`A001221(∑[A034699(A134522(n))])`
-/

namespace A187808.P11037184012488368191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A134522 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A187808.P11037184012488368191

/-! ## A187808.P6834474984880616158

`A076558(A287788(n))`
-/

namespace A187808.P6834474984880616158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076558 (A287788 n).toNat

end

end A187808.P6834474984880616158

/-! ## A187808.P10793787992612216458

`A331591(A005985(n+1))`
-/

namespace A187808.P10793787992612216458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331591 (A005985 (n + 1)).toNat

end

end A187808.P10793787992612216458

/-! ## A187808.P7724419486026891842

`A133565(A248526(n))`
-/

namespace A187808.P7724419486026891842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133565 (A248526 n).toNat

end

end A187808.P7724419486026891842

/-!
# A187811: Numbers having at least one prime factor of form 4*k+3.

The programs for A187811, the canonical program `A187811.P10596766044350093657` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187811 has offset 1).

The definition of A187811 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187811.P10596766044350093657

`lt[A091379(n+1), 1]+1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187811

/-- `lt[A091379(n+1), 1]+1` -/
def P10596766044350093657.Spec : Prop :=
  ∀ n, (P10596766044350093657.a n : ℤ) = A187811 (n + 1)

theorem P10596766044350093657.correct : P10596766044350093657.Spec := by
  intro n
  simp only [A187811, Nat.add_sub_cancel]

end A187811

/-! ## A187811.P2254292658509193785

`lt[1, A140211(n+1)]+1`
-/

namespace A187811.P2254292658509193785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140211 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P2254292658509193785

namespace A187811

/-- `lt[1, A140211(n+1)]+1` -/
def P2254292658509193785.Spec : Prop :=
  ∀ n, (P2254292658509193785.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P14034933168895096321

`lt[A326052(n+1), n]+1`
-/

namespace A187811.P14034933168895096321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326052 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A187811.P14034933168895096321

namespace A187811

/-- `lt[A326052(n+1), n]+1` -/
def P14034933168895096321.Spec : Prop :=
  ∀ n, (P14034933168895096321.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P15428766058112075898

`comp[A072437(n+1)-1]+1`
-/

namespace A187811.P15428766058112075898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187811.P15428766058112075898

namespace A187811

/-- `comp[A072437(n+1)-1]+1` -/
def P15428766058112075898.Spec : Prop :=
  ∀ n, (P15428766058112075898.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P15511699800835595294

`∪[A022544(n+1), A177733(n+1)]`
-/

namespace A187811.P15511699800835595294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187811.P15511699800835595294

namespace A187811

/-- `∪[A022544(n+1), A177733(n+1)]` -/
def P15511699800835595294.Spec : Prop :=
  ∀ n, (P15511699800835595294.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P15691422895279229350

`∪[A071822(n+1), A177733(n+1)]`
-/

namespace A187811.P15691422895279229350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187811.P15691422895279229350

namespace A187811

/-- `∪[A071822(n+1), A177733(n+1)]` -/
def P15691422895279229350.Spec : Prop :=
  ∀ n, (P15691422895279229350.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P11904437121805679050

`∪[A091067(n+1), A177733(n+1)]`
-/

namespace A187811.P11904437121805679050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091067 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187811.P11904437121805679050

namespace A187811

/-- `∪[A091067(n+1), A177733(n+1)]` -/
def P11904437121805679050.Spec : Prop :=
  ∀ n, (P11904437121805679050.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P8965901832622336614

`∪[A177733(n+1), A221264(n+1)]`
-/

namespace A187811.P8965901832622336614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187811.P8965901832622336614

namespace A187811

/-- `∪[A177733(n+1), A221264(n+1)]` -/
def P8965901832622336614.Spec : Prop :=
  ∀ n, (P8965901832622336614.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P5253503212079845278

`∩[A192450(n+1), A285510(n+1)]`
-/

namespace A187811.P5253503212079845278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285510 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187811.P5253503212079845278

namespace A187811

/-- `∩[A192450(n+1), A285510(n+1)]` -/
def P5253503212079845278.Spec : Prop :=
  ∀ n, (P5253503212079845278.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P7605593281285435883

`lt[0, A001842(n)]`
-/

namespace A187811.P7605593281285435883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A187811.P7605593281285435883

namespace A187811

/-- `lt[0, A001842(n)]` -/
def P7605593281285435883.Spec : Prop :=
  ∀ n, (P7605593281285435883.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P14958255347413279300

`lt[0, A260728(n)]`
-/

namespace A187811.P14958255347413279300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A187811.P14958255347413279300

namespace A187811

/-- `lt[0, A260728(n)]` -/
def P14958255347413279300.Spec : Prop :=
  ∀ n, (P14958255347413279300.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P16109645595584048641

`eq[0, A091400(n+1)]+1`
-/

namespace A187811.P16109645595584048641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091400 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A187811.P16109645595584048641

namespace A187811

/-- `eq[0, A091400(n+1)]+1` -/
def P16109645595584048641.Spec : Prop :=
  ∀ n, (P16109645595584048641.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P10193946094154643721

`lt[0, A005082(n+1)]+1`
-/

namespace A187811.P10193946094154643721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005082 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P10193946094154643721

namespace A187811

/-- `lt[0, A005082(n+1)]+1` -/
def P10193946094154643721.Spec : Prop :=
  ∀ n, (P10193946094154643721.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P240997883549167307

`lt[0, A005083(n+1)]+1`
-/

namespace A187811.P240997883549167307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005083 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P240997883549167307

namespace A187811

/-- `lt[0, A005083(n+1)]+1` -/
def P240997883549167307.Spec : Prop :=
  ∀ n, (P240997883549167307.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P7505094204196515372

`lt[0, A005085(n+1)]+1`
-/

namespace A187811.P7505094204196515372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005085 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P7505094204196515372

namespace A187811

/-- `lt[0, A005085(n+1)]+1` -/
def P7505094204196515372.Spec : Prop :=
  ∀ n, (P7505094204196515372.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P9940868777724392160

`lt[0, A005091(n+1)]+1`
-/

namespace A187811.P9940868777724392160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005091 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P9940868777724392160

namespace A187811

/-- `lt[0, A005091(n+1)]+1` -/
def P9940868777724392160.Spec : Prop :=
  ∀ n, (P9940868777724392160.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P7444474032390667945

`lt[0, A050452(n+1)]+1`
-/

namespace A187811.P7444474032390667945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050452 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P7444474032390667945

namespace A187811

/-- `lt[0, A050452(n+1)]+1` -/
def P7444474032390667945.Spec : Prop :=
  ∀ n, (P7444474032390667945.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P17134375005359958049

`lt[0, A050453(n+1)]+1`
-/

namespace A187811.P17134375005359958049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050453 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P17134375005359958049

namespace A187811

/-- `lt[0, A050453(n+1)]+1` -/
def P17134375005359958049.Spec : Prop :=
  ∀ n, (P17134375005359958049.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P13699924859312635622

`lt[0, A050455(n+1)]+1`
-/

namespace A187811.P13699924859312635622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050455 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P13699924859312635622

namespace A187811

/-- `lt[0, A050455(n+1)]+1` -/
def P13699924859312635622.Spec : Prop :=
  ∀ n, (P13699924859312635622.a n : ℤ) = A187811 (n + 1)

end A187811

/-! ## A187811.P11313774560253505586

`lt[1, A097706(n+1)]+1`
-/

namespace A187811.P11313774560253505586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187811.P11313774560253505586

namespace A187811

/-- `lt[1, A097706(n+1)]+1` -/
def P11313774560253505586.Spec : Prop :=
  ∀ n, (P11313774560253505586.a n : ℤ) = A187811 (n + 1)

end A187811

/-!
# A187813: Numbers n whose base-b digit sum is not b for all bases b >= 2.

The programs for A187813, there is no canonical definition to state claims against.
-/

/-! ## A187813.P54350166748123707

`eq[0, A239703(n)]`
-/

namespace A187813.P54350166748123707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A187813.P54350166748123707

/-! ## A187813.P9459374187211000597

`lt[A239703(n), acot(A007953(n))]`
-/

namespace A187813.P9459374187211000597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A007953 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A187813.P9459374187211000597

/-! ## A187813.P15635390484394138799

`record[n/A005117(A239703(n)+1)]`
-/

namespace A187813.P15635390484394138799
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A005117 (A239703 n + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P15635390484394138799

/-! ## A187813.P8907016459913094909

`record[n/A018252(A239703(n)+1)]`
-/

namespace A187813.P8907016459913094909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A018252 (A239703 n + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P8907016459913094909

/-! ## A187813.P9378569077293693754

`lt[A239703(n), acot(A002808(n+1))]`
-/

namespace A187813.P9378569077293693754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A002808 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A187813.P9378569077293693754

/-! ## A187813.P8912740554804553886

`lt[A239703(n), acot(A072668(n+1))]`
-/

namespace A187813.P8912740554804553886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A072668 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A187813.P8912740554804553886

/-! ## A187813.P10814300654583859894

`lt[A239703(n), acot(A079696(n+1))]`
-/

namespace A187813.P10814300654583859894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A079696 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A187813.P10814300654583859894

/-! ## A187813.P3351880042132774310

`record[n/A118567(A239703(n)²+1)]`
-/

namespace A187813.P3351880042132774310
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A118567 (A239703 n ^ 2 + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P3351880042132774310

/-! ## A187813.P5359804956872997363

`record[gcd(n, A228050(2*A239703(n)+1))]`
-/

namespace A187813.P5359804956872997363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A228050 (2 * A239703 n + 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P5359804956872997363

/-! ## A187813.P12263316094322462517

`record[n-A018252(n+1)*A239703(n)]`
-/

namespace A187813.P12263316094322462517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A018252 (n + 1) * A239703 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P12263316094322462517

/-! ## A187813.P8624286483777571567

`record[n-A118567(n+1)*A239703(n)]`
-/

namespace A187813.P8624286483777571567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A118567 (n + 1) * A239703 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187813.P8624286483777571567

/-! ## A187813.P8968402910881272743

`lt[A239703(n), tanh(A239703(2*n+3))]`
-/

namespace A187813.P8968402910881272743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tanh (A239703 (2 * n + 3) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A187813.P8968402910881272743

/-! ## A187813.P16781370398241598068

`lt[A239703(n), A014963(A008864(n+2))]`
-/

namespace A187813.P16781370398241598068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239703 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A008864 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A187813.P16781370398241598068

/-!
# A187814: G.f. A(x) satisfies: 1/A(x)^2 + 4*x*A(x)^2 = 1/A(x^2) + 2*x*A(x^2).

The programs for A187814, there is no canonical definition to state claims against.
-/

/-! ## A187814.P15195906770857295820

`A107087(Δ[n²])/2`
-/

namespace A187814.P15195906770857295820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107087 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A187814.P15195906770857295820

/-! ## A187814.P14347286420031351282

`ceil(record[A107087(n)/2])`
-/

namespace A187814.P14347286420031351282
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107087 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A187814.P14347286420031351282

/-! ## A187814.P15915648520326649341

`A107088(A005843(2*n+1))/2`
-/

namespace A187814.P15915648520326649341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107088 (A005843 (2 * n + 1)).toNat : ℚ) / 2

end

end A187814.P15915648520326649341

/-!
# A187816: Triangle read by rows in which row n lists the first 2^(n-1) terms of A006519 in nonincreasing order, n >= 1.

The programs for A187816, the canonical program `A187816.P8414459548341743626` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187816 has offset 1).

The definition of A187816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187816.P1773404524708074337

`2^A290255(n+1)`
-/

namespace A187816.P1773404524708074337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A290255 (n + 1) : ℤ)

end

end A187816.P1773404524708074337

namespace A187816

/-- `2^A290255(n+1)` -/
def P1773404524708074337.Spec : Prop :=
  ∀ n, P1773404524708074337.a n = (A187816 (n + 1) : ℚ)

end A187816

/-! ## A187816.P15109172552547963042

`2^(A065120(n+1)-1)`
-/

namespace A187816.P15109172552547963042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A065120 (n + 1) - 1 : ℤ)

end

end A187816.P15109172552547963042

namespace A187816

/-- `2^(A065120(n+1)-1)` -/
def P15109172552547963042.Spec : Prop :=
  ∀ n, P15109172552547963042.a n = (A187816 (n + 1) : ℚ)

end A187816

/-! ## A187816.P8414459548341743626

`2^(A000523(n+1)-ceil(log2(A062050(n+1))))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187816

/-- `2^(A000523(n+1)-ceil(log2(A062050(n+1))))` -/
def P8414459548341743626.Spec : Prop :=
  ∀ n, P8414459548341743626.a n = (A187816 (n + 1) : ℚ)

end A187816

/-! ## A187816.P7329849396827368823

`(char[2^n-1]+1)*a(ceil(n/2)-1)` with `a(0)=1`
-/

namespace A187816.P7329849396827368823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1) * a (⌈(n : ℚ) / 2⌉ - 1).toNat

end

end A187816.P7329849396827368823

namespace A187816

/-- `(char[2^n-1]+1)*a(ceil(n/2)-1)` -/
def P7329849396827368823.Spec : Prop :=
  ∀ n, (P7329849396827368823.a n : ℤ) = A187816 (n + 1)

end A187816

/-! ## A187816.P14697665066318763771

`gcd(64, A059893(n+1))`
-/

namespace A187816.P14697665066318763771
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 64 (A059893 (n + 1))

end

end A187816.P14697665066318763771

namespace A187816

/-- `gcd(64, A059893(n+1))` -/
def P14697665066318763771.Spec : Prop :=
  ∀ n, (P14697665066318763771.a n : ℤ) = A187816 (n + 1)

end A187816

/-! ## A187816.P13603358521266777873

`2^val(A139709(n+1), 2)`
-/

namespace A187816.P13603358521266777873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (A139709 (n + 1)).toNat 2

end

end A187816.P13603358521266777873

namespace A187816

/-- `2^val(A139709(n+1), 2)` -/
def P13603358521266777873.Spec : Prop :=
  ∀ n, (P13603358521266777873.a n : ℤ) = A187816 (n + 1)

end A187816

/-! ## A187816.P3006532860505197506

`2^val(A304624(n+1), 2)`
-/

namespace A187816.P3006532860505197506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (A304624 (n + 1)).toNat 2

end

end A187816.P3006532860505197506

namespace A187816

/-- `2^val(A304624(n+1), 2)` -/
def P3006532860505197506.Spec : Prop :=
  ∀ n, (P3006532860505197506.a n : ℤ) = A187816 (n + 1)

end A187816

/-! ## A187816.P9155465644490578434

`gcd(2*a(floor(n/2)), A030109(n+1))` with `a(0)=1`
-/

namespace A187816.P9155465644490578434
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (2 * a ⌊(n : ℚ) / 2⌋.toNat : ℤ) (A030109 (n + 1))

end

end A187816.P9155465644490578434

namespace A187816

/-- `gcd(2*a(floor(n/2)), A030109(n+1))` -/
def P9155465644490578434.Spec : Prop :=
  ∀ n, (P9155465644490578434.a n : ℤ) = A187816 (n + 1)

end A187816

/-! ## A187816.P6210532889812659422

`A006519(A059893(n+1))`
-/

namespace A187816.P6210532889812659422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A059893 (n + 1)).toNat

end

end A187816.P6210532889812659422

namespace A187816

/-- `A006519(A059893(n+1))` -/
def P6210532889812659422.Spec : Prop :=
  ∀ n, P6210532889812659422.a n = A187816 (n + 1)

end A187816

/-! ## A187816.P3380165458472318109

`A011782(A065120(n+1))`
-/

namespace A187816.P3380165458472318109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A065120 (n + 1)).toNat

end

end A187816.P3380165458472318109

namespace A187816

/-- `A011782(A065120(n+1))` -/
def P3380165458472318109.Spec : Prop :=
  ∀ n, P3380165458472318109.a n = A187816 (n + 1)

end A187816

/-!
# A187818: Triangle read by rows in which row n lists the first 2^(n-1) terms of A038712 in nonincreasing order, n >= 1.

The programs for A187818, there is no canonical definition to state claims against.
-/

/-! ## A187818.P7481071137476006783

`or(1, (char[2^n-1]+1)*a(ceil(n/2)-1))` with `a(0)=1`
-/

namespace A187818.P7481071137476006783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1) * a (⌈(n : ℚ) / 2⌉ - 1).toNat)

end

end A187818.P7481071137476006783

/-! ## A187818.P1644256184740158430

`∑{d}[(char[2^n-1]+1)*a(ceil(n/2)-1), #]` with `a(0)=1`
-/

namespace A187818.P1644256184740158430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1) * f1 (⌈(n : ℚ) / 2⌉ - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A187818.P1644256184740158430

/-! ## A187818.P17987056483550449430

`char[2^n-1]+(char[2^n-1]+1)*a(ceil(n/2)-1)` with `a(0)=1`
-/

namespace A187818.P17987056483550449430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + ((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1) * a (⌈(n : ℚ) / 2⌉ - 1).toNat

end

end A187818.P17987056483550449430

/-! ## A187818.P13875453391971921557

`∑{d}[A187816(1+n), #]`
-/

namespace A187818.P13875453391971921557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187816 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A187818.P13875453391971921557

/-! ## A187818.P13579321223905630141

`2*A187816(n+1)-1`
-/

namespace A187818.P13579321223905630141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187816 (n + 1) - 1

end

end A187818.P13579321223905630141

/-! ## A187818.P5436320962299978713

`2^A065120(n+1)-1`
-/

namespace A187818.P5436320962299978713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A065120 (n + 1) : ℤ) - 1

end

end A187818.P5436320962299978713

/-! ## A187818.P11477615253995746075

`A000225(A065120(n+1))`
-/

namespace A187818.P11477615253995746075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A065120 (n + 1)).toNat

end

end A187818.P11477615253995746075

/-! ## A187818.P64258781481592698

`A038712(A059893(n+1))`
-/

namespace A187818.P64258781481592698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038712 (A059893 (n + 1)).toNat

end

end A187818.P64258781481592698

/-! ## A187818.P10266243269273422039

`A000203(A187816(n+1))`
-/

namespace A187818.P10266243269273422039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A187816 (n + 1)).toNat

end

end A187818.P10266243269273422039

/-! ## A187818.P9300338773858427418

`A135521(A059894(n+1))`
-/

namespace A187818.P9300338773858427418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135521 (A059894 (n + 1)).toNat

end

end A187818.P9300338773858427418

/-!
# A187819: Numbers k such that (9^k + 8^k)/17 is prime.

The programs for A187819, there is no canonical definition to state claims against.
-/

/-! ## A187819.P17288747646858808443

`record[p?[A130941(A142705(n+1))]]`
-/

namespace A187819.P17288747646858808443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130941 (A142705 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187819.P17288747646858808443

/-!
# A187820: G.f. satisfies: A(x) = x + x*Sum{n>=0} x^n/n! * d^n/dx^n A(x)^(n+1).

The programs for A187820, there is no canonical definition to state claims against.
-/

/-! ## A187820.P15688434014385220169

`A028409(2*n)-n%4`
-/

namespace A187820.P15688434014385220169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028409 (2 * n) - ((n % 4 : ℕ) : ℤ)

end

end A187820.P15688434014385220169

/-! ## A187820.P14334441826107191349

`A077467(A334716(n))`
-/

namespace A187820.P14334441826107191349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077467 (A334716 n).toNat

end

end A187820.P14334441826107191349

/-!
# A187821: Number of non-squashing partitions of n into odd parts.

The programs for A187821, there is no canonical definition to state claims against.
-/

/-! ## A187821.P10318118562146542763

`A330936(A038616(n+1))+A112193(A285869(n))`
-/

namespace A187821.P10318118562146542763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330936 (A038616 (n + 1)).toNat + A112193 (A285869 n).toNat

end

end A187821.P10318118562146542763

/-! ## A187821.P4798232107894814181

`A112193(A285869(n))+A036987(A234346(n+3))`
-/

namespace A187821.P4798232107894814181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112193 (A285869 n).toNat + A036987 (A234346 (n + 3)).toNat

end

end A187821.P4798232107894814181

/-! ## A187821.P14231969534616652636

`A112193(A285869(n))+A036987((12*n+7)²)`
-/

namespace A187821.P14231969534616652636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112193 (A285869 n).toNat + A036987 ((12 * n + 7) ^ 2)

end

end A187821.P14231969534616652636

/-! ## A187821.P8124885026663181792

`A112193(A285869(n))%A000010(4*A000032(n+1))`
-/

namespace A187821.P8124885026663181792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112193 (A285869 n).toNat) (A000010 (4 * A000032 (n + 1)).toNat)

end

end A187821.P8124885026663181792

/-! ## A187821.P11598593538305609765

`A112193(A285869(n))%A006530(A022117(n))`
-/

namespace A187821.P11598593538305609765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112193 (A285869 n).toNat) (A006530 (A022117 n).toNat)

end

end A187821.P11598593538305609765

/-!
# A187822: Smallest k such that the partial sums of the divisors of k (taken in increasing order) contain exactly n primes.

The programs for A187822, there is no canonical definition to state claims against.
-/

/-! ## A187822.P4956230724714831246

`∑{d}[A054928(n+1), gcd(3, #)]`
-/

namespace A187822.P4956230724714831246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054928 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.gcd 3 d

end

end A187822.P4956230724714831246

/-! ## A187822.P11880093444380232774

`A175183(A150730(n))`
-/

namespace A187822.P11880093444380232774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175183 (A150730 n).toNat

end

end A187822.P11880093444380232774

/-!
# A187823: Primes of the form (p^x - 1)/(p^y - 1), where p is prime, y > 1, and y is the largest proper divisor of x.

The programs for A187823, there is no canonical definition to state claims against.
-/

/-! ## A187823.P17203347208445057023

`∩[A003424(n+1), A383925(n+1)]`
-/

namespace A187823.P17203347208445057023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003424 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383925 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187823.P17203347208445057023

/-!
# A187825: Smallest k such that the partial sums of the divisors of k (in decreasing order) generate n primes.

The programs for A187825, there is no canonical definition to state claims against.
-/

/-! ## A187825.P2846318676565101651

`A303954(A291265(n)-A313568(n))`
-/

namespace A187825.P2846318676565101651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303954 (A291265 n - A313568 n).toNat

end

end A187825.P2846318676565101651

/-!
# A187826: G.f. satisfies: A(x) = Sum_{n>=0} ((1 + x*A(x))^n - 1)^n / (1 + x*A(x))^(n^2).

The programs for A187826, there is no canonical definition to state claims against.
-/

/-! ## A187826.P8692887455461502822

`A189663(A362549(2*n)+A069916(n))`
-/

namespace A187826.P8692887455461502822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189663 (A362549 (2 * n) + A069916 n).toNat

end

end A187826.P8692887455461502822

/-! ## A187826.P13758563027118057436

`A078175(A001423(n))-A377007(2*(n+1))`
-/

namespace A187826.P13758563027118057436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078175 (A001423 n).toNat - A377007 (2 * (n + 1))

end

end A187826.P13758563027118057436

/-!
# A187827: G.f. satisfies: A(x) = Sum_{n>=0} (1 - (1 - x*A(x))^n)^n.

The programs for A187827, there is no canonical definition to state claims against.
-/

/-! ## A187827.P7792922105787670250

`A070321(A386209(n))-n`
-/

namespace A187827.P7792922105787670250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070321 (A386209 n).toNat - (n : ℤ)

end

end A187827.P7792922105787670250

/-! ## A187827.P13861255227431658884

`A008619(A005923(n))-A000129(n)`
-/

namespace A187827.P13861255227431658884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A005923 n).toNat - A000129 n

end

end A187827.P13861255227431658884

/-!
# A187828: Partition the sequence of consecutive primes into groups so that the absolute value of the alternating sum (-1)^n (An) with n = 0,....m in each group is prime.

The programs for A187828, there is no canonical definition to state claims against.
-/

/-! ## A187828.P10877594410871274499

`A108702(A178832(n)*A284796(n+1))`
-/

namespace A187828.P10877594410871274499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108702 (A178832 n * A284796 (n + 1)).toNat

end

end A187828.P10877594410871274499

/-! ## A187828.P5834040190291664116

`∩[A215156(n+1), A325172(n+1)]`
-/

namespace A187828.P5834040190291664116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325172 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187828.P5834040190291664116

/-!
# A187830: a(n)=2*a(n-1)+(n+3)*a(n-2)-(n+3)*a(n-3), a(0)=0, a(1)=0, a(2)=1.

The programs for A187830, the canonical program `A187830.P14140977930417967013` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187830 has offset 0).

The definition of A187830 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+(n+3)*a(n-2)-(n+3)*a(n-3)` (program `A187830.P14140977930417967013`, by `A187830.P14140977930417967013.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187830.P14140977930417967013

`2*a(n-1)+(n+3)*a(n-2)-(n+3)*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187830

/-- `2*a(n-1)+(n+3)*a(n-2)-(n+3)*a(n-3)` -/
def P14140977930417967013.Spec : Prop :=
  ∀ n, P14140977930417967013.a n = A187830 n

theorem P14140977930417967013.correct : P14140977930417967013.Spec := by
  intro n
  simp only [A187830]

end A187830

/-! ## A187830.P4361206279683725623

`a(n-1)+(n+4)*a(n-2)+1` with `a(0)=0, a(1)=0`
-/

namespace A187830.P4361206279683725623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 1) + ((n + 4) * a (n - 2) + 1)

end

end A187830.P4361206279683725623

namespace A187830

/-- `a(n-1)+(n+4)*a(n-2)+1` -/
def P4361206279683725623.Spec : Prop :=
  ∀ n, (P4361206279683725623.a n : ℤ) = A187830 n

end A187830

/-!
# A187832: Decimal expansion of integral from 1/2 to 1 of (1-x)/x dx.

The programs for A187832, there is no canonical definition to state claims against.
-/

/-! ## A187832.P12603252205787933671

`A002162(n)-A020761(n)`
-/

namespace A187832.P12603252205787933671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002162 n - A020761 n

end

end A187832.P12603252205787933671

/-! ## A187832.P14963800271734071235

`A002162(n)^log2(A040000(n))`
-/

namespace A187832.P14963800271734071235
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℝ) ^ (Real.logb 2 (A040000 n : ℝ))

end

end A187832.P14963800271734071235

/-! ## A187832.P12150929571569214208

`A002162(6*A000007(n)+n)`
-/

namespace A187832.P12150929571569214208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002162 (6 * A000007 n + (n : ℤ)).toNat

end

end A187832.P12150929571569214208

/-! ## A187832.P11648190496118512137

`A002162(n)^(1-A000007(n))`
-/

namespace A187832.P11648190496118512137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℚ) ^ (1 - A000007 n : ℤ)

end

end A187832.P11648190496118512137

/-! ## A187832.P9659823083872303758

`A002162(n)^and(1, A020946(n))`
-/

namespace A187832.P9659823083872303758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℚ) ^ (Int.land 1 (A020946 n) : ℤ)

end

end A187832.P9659823083872303758

/-! ## A187832.P7190516125300312711

`A002162(n)%(32%A016887(n))`
-/

namespace A187832.P7190516125300312711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002162 n) (Int.tmod 32 (A016887 n))

end

end A187832.P7190516125300312711

/-! ## A187832.P11392076151336724611

`A002162(n)^A001221(A001316(n))`
-/

namespace A187832.P11392076151336724611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℚ) ^ (A001221 (A001316 n).toNat : ℤ)

end

end A187832.P11392076151336724611

/-! ## A187832.P14964721335691230192

`A002162(n)^A001221(A134660(n))`
-/

namespace A187832.P14964721335691230192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℚ) ^ (A001221 (A134660 n).toNat : ℤ)

end

end A187832.P14964721335691230192

/-! ## A187832.P8618967622777141560

`gcd(A002162(n), A008683(A008574(n)))`
-/

namespace A187832.P8618967622777141560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002162 n) (A008683 (A008574 n).toNat)

end

end A187832.P8618967622777141560

/-! ## A187832.P17205275340003693146

`A002162(n)^A001222(A008578(n+1))`
-/

namespace A187832.P17205275340003693146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002162 n : ℚ) ^ (A001222 (A008578 (n + 1)).toNat : ℤ)

end

end A187832.P17205275340003693146

/-! ## A187832.P7743173805703220159

`A002162(n)+A000038(a(A000038(n)))` with `a(0)=1`
-/

namespace A187832.P7743173805703220159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002162 n + A000038 (a (A000038 n).toNat).toNat

end

end A187832.P7743173805703220159

/-! ## A187832.P9212165207949989157

`A020761(a(A020761(n)))+A002162(n)` with `a(0)=1`
-/

namespace A187832.P9212165207949989157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020761 (a (A020761 n).toNat).toNat + A002162 n

end

end A187832.P9212165207949989157

/-! ## A187832.P6974489291937984264

`A002162(A000038(n)+n)-A000038(n)`
-/

namespace A187832.P6974489291937984264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002162 (A000038 n + (n : ℤ)).toNat - A000038 n

end

end A187832.P6974489291937984264

/-! ## A187832.P13833050276059740923

`A002162(n)+A365524(n)-A016639(n+1)`
-/

namespace A187832.P13833050276059740923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002162 n + (A365524 n - A016639 (n + 1 + 1))

end

end A187832.P13833050276059740923

/-!
# A187833: Rank transform of the sequence floor(3n/2-1/2); complement of A187834.

The programs for A187833, there is no canonical definition to state claims against.
-/

/-! ## A187833.P4499848518963512818

`comp[A187225(1+n)-2]`
-/

namespace A187833.P4499848518963512818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187833.P4499848518963512818

/-! ## A187833.P2678545421248980855

`comp[A187834(1+n)-1]+1`
-/

namespace A187833.P2678545421248980855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187834 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187833.P2678545421248980855

/-! ## A187833.P3213392671318836202

`(A187835(n)+2)/a(n%gcd(4, n))` with `a(0)=1`
-/

namespace A187833.P3213392671318836202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A187835 n + 2 : ℚ) / a (n % Nat.gcd 4 n)

end

end A187833.P3213392671318836202

/-! ## A187833.P10102389358335295935

`A187224(2+n)-2`
-/

namespace A187833.P10102389358335295935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (2 + n) - 2

end

end A187833.P10102389358335295935

/-! ## A187833.P3853681523006733618

`∑[A002620(Δ[A187224(n+1)])]+n`
-/

namespace A187833.P3853681523006733618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A187833.P3853681523006733618

/-! ## A187833.P4146151034509308422

`∑[A004884(Δ[A187224(n+1)])]+n`
-/

namespace A187833.P4146151034509308422
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004884 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A187833.P4146151034509308422

/-! ## A187833.P13005644548551512705

`∑[Δ[A187224(n+1)]^(A000040(n+1)%2)]`
-/

namespace A187833.P13005644548551512705
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187833.P13005644548551512705

/-! ## A187833.P3545824253411455693

`A023444(A187224(n+2))`
-/

namespace A187833.P3545824253411455693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187224 (n + 2)).toNat

end

end A187833.P3545824253411455693

/-! ## A187833.P10820204703438743105

`A023446(A187224(n+2)+2)`
-/

namespace A187833.P10820204703438743105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A187224 (n + 2) + 2).toNat

end

end A187833.P10820204703438743105

/-!
# A187834: Complement of A187833.

The programs for A187834, there is no canonical definition to state claims against.
-/

/-! ## A187834.P17699771464702630341

`A187225(2+n)-2`
-/

namespace A187834.P17699771464702630341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (2 + n) - 2

end

end A187834.P17699771464702630341

/-! ## A187834.P9938997332032040816

`∑[abs(Δ[A187225(1+n)])]`
-/

namespace A187834.P9938997332032040816
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P9938997332032040816

/-! ## A187834.P345573376385220500

`∑[A000041(Δ[A187225(n+1)])]`
-/

namespace A187834.P345573376385220500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P345573376385220500

/-! ## A187834.P16335329834010716167

`∑[A001096(Δ[A187225(n+1)])]`
-/

namespace A187834.P16335329834010716167
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001096 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P16335329834010716167

/-! ## A187834.P5607619390602342183

`∑[A002998(Δ[A187225(n+1)])]`
-/

namespace A187834.P5607619390602342183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002998 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P5607619390602342183

/-! ## A187834.P17486623643473611953

`∑[A005117(Δ[A187225(n+1)])]`
-/

namespace A187834.P17486623643473611953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P17486623643473611953

/-! ## A187834.P17854746944859857928

`∑[A006530(Δ[A187225(n+1)])]`
-/

namespace A187834.P17854746944859857928
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P17854746944859857928

/-! ## A187834.P6611143819611399666

`∑[A014963(Δ[A187225(n+1)])]`
-/

namespace A187834.P6611143819611399666
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P6611143819611399666

/-! ## A187834.P9234159589611875847

`∑[A020639(Δ[A187225(n+1)])]`
-/

namespace A187834.P9234159589611875847
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187834.P9234159589611875847

/-! ## A187834.P4300402263833167800

`comp[A187835(n+1)]+2`
-/

namespace A187834.P4300402263833167800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187835 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A187834.P4300402263833167800

/-! ## A187834.P3455985652895629613

`comp[A187224(n+1)-3]+1`
-/

namespace A187834.P3455985652895629613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (n + 1) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187834.P3455985652895629613

/-! ## A187834.P6094087430225400841

`A004396(A187224(n+2))+n`
-/

namespace A187834.P6094087430225400841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A187224 (n + 2)).toNat + (n : ℤ)

end

end A187834.P6094087430225400841

/-! ## A187834.P12603732279669735199

`A023444(A187225(n+2))`
-/

namespace A187834.P12603732279669735199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187225 (n + 2)).toNat

end

end A187834.P12603732279669735199

/-!
# A187835: Rank transform of the sequence floor(3n/2-2/3); complement of A187836.

The programs for A187835, there is no canonical definition to state claims against.
-/

/-! ## A187835.P13668834916902184601

`comp[A187834(n+1)-2]`
-/

namespace A187835.P13668834916902184601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187834 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187835.P13668834916902184601

/-! ## A187835.P12382816738384765437

`comp[A187225(1+n)-4]`
-/

namespace A187835.P12382816738384765437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (1 + n) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187835.P12382816738384765437

/-! ## A187835.P5164507211974312004

`comp[A187836(1+n)-1]+1`
-/

namespace A187835.P5164507211974312004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187836 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187835.P5164507211974312004

/-! ## A187835.P7612672489432288876

`A187833(n+2)-2`
-/

namespace A187835.P7612672489432288876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187833 (n + 2) - 2

end

end A187835.P7612672489432288876

/-! ## A187835.P2937825066885036356

`∑[A004913(Δ[A187833(n+1)])]+n`
-/

namespace A187835.P2937825066885036356
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187833 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004913 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A187835.P2937825066885036356

/-! ## A187835.P16558263739834820859

`∑[A295731(Δ[A187833(n+1)])]+2*n+1`
-/

namespace A187835.P16558263739834820859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187833 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1 : ℤ)

end

end A187835.P16558263739834820859

/-! ## A187835.P4828661700249435930

`A295731(Δ[A187833(n+1)])+A187833(n+1)`
-/

namespace A187835.P4828661700249435930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187833 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (f1 (n + 1) - f1 n).toNat + A187833 (n + 1)

end

end A187835.P4828661700249435930

/-! ## A187835.P1291153973731179480

`A187224(n+3)-4`
-/

namespace A187835.P1291153973731179480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187224 (n + 3) - 4

end

end A187835.P1291153973731179480

/-! ## A187835.P4126929308864190056

`A023444(A187833(n+2))`
-/

namespace A187835.P4126929308864190056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187833 (n + 2)).toNat

end

end A187835.P4126929308864190056

/-! ## A187835.P16942007185114701811

`A023446(A187224(n+3))`
-/

namespace A187835.P16942007185114701811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A187224 (n + 3)).toNat

end

end A187835.P16942007185114701811

/-!
# A187836: Complement of A187835.

The programs for A187836, there is no canonical definition to state claims against.
-/

/-! ## A187836.P8190532196726267858

`A187834(2+n)-2`
-/

namespace A187836.P8190532196726267858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187834 (2 + n) - 2

end

end A187836.P8190532196726267858

/-! ## A187836.P2560421192940891564

`∑[abs(Δ[A187834(1+n)])]`
-/

namespace A187836.P2560421192940891564
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187834 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P2560421192940891564

/-! ## A187836.P8174130296564388630

`A187225(3+n)-4`
-/

namespace A187836.P8174130296564388630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (3 + n) - 4

end

end A187836.P8174130296564388630

/-! ## A187836.P16180941263786451150

`∑[abs(Δ[A187225(2+n)])]`
-/

namespace A187836.P16180941263786451150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P16180941263786451150

/-! ## A187836.P18368892656146312540

`∑[A000041(Δ[A187225(n+2)])]`
-/

namespace A187836.P18368892656146312540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P18368892656146312540

/-! ## A187836.P6118188552431024279

`∑[A001096(Δ[A187225(n+2)])]`
-/

namespace A187836.P6118188552431024279
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001096 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P6118188552431024279

/-! ## A187836.P12027396280799506576

`∑[A002998(Δ[A187225(n+2)])]`
-/

namespace A187836.P12027396280799506576
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002998 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P12027396280799506576

/-! ## A187836.P2786782624083125657

`∑[A005117(Δ[A187225(n+2)])]`
-/

namespace A187836.P2786782624083125657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P2786782624083125657

/-! ## A187836.P5723654263465348649

`∑[A006530(Δ[A187225(n+2)])]`
-/

namespace A187836.P5723654263465348649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P5723654263465348649

/-! ## A187836.P5108428692337214984

`∑[A014963(Δ[A187225(n+2)])]`
-/

namespace A187836.P5108428692337214984
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P5108428692337214984

/-! ## A187836.P3603425326925767214

`∑[A020639(Δ[A187225(n+2)])]`
-/

namespace A187836.P3603425326925767214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187225 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187836.P3603425326925767214

/-! ## A187836.P13752955568186163261

`comp[A187476(n+1)]+2`
-/

namespace A187836.P13752955568186163261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A187836.P13752955568186163261

/-! ## A187836.P8022908948014913028

`A023444(A187834(n+2))`
-/

namespace A187836.P8022908948014913028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A187834 (n + 2)).toNat

end

end A187836.P8022908948014913028

/-!
# A187837: Rank transform of the sequence floor(rn/2-1/2), where r=(1+sqrt(5))/2 (the golden ratio); complement of A187838.

The programs for A187837, there is no canonical definition to state claims against.
-/

/-! ## A187837.P14781065165961362348

`comp[A187838(1+n)-1]+1`
-/

namespace A187837.P14781065165961362348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187838 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187837.P14781065165961362348

/-! ## A187837.P17278643262146770300

`comp[∪[A187838(n+1), A187852(n+1)]]`
-/

namespace A187837.P17278643262146770300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187838 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187852 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187837.P17278643262146770300

/-! ## A187837.P2278505366141682934

`A233795(A313045(n+1))`
-/

namespace A187837.P2278505366141682934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233795 (A313045 (n + 1)).toNat

end

end A187837.P2278505366141682934

/-!
# A187838: Complement of A187837.

The programs for A187838, there is no canonical definition to state claims against.
-/

/-! ## A187838.P13981262173261037201

`eq[char[A187837(n+1)], A151933(n)]`
-/

namespace A187838.P13981262173261037201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187837 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187838.P13981262173261037201

/-! ## A187838.P1724001445182832715

`eq[char[A187837(n+1)], A151622(n)]`
-/

namespace A187838.P1724001445182832715
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187837 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151622 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187838.P1724001445182832715

/-! ## A187838.P18196221463722672293

`A329791(n+1)-n%A293949(2*n)`
-/

namespace A187838.P18196221463722672293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329791 (n + 1) - Int.tmod (n : ℤ) (A293949 (2 * n))

end

end A187838.P18196221463722672293

/-! ## A187838.P5128985478680669674

`A189361(n+1)-A048691(2^n)`
-/

namespace A187838.P5128985478680669674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189361 (n + 1) - A048691 (2 ^ n)

end

end A187838.P5128985478680669674

/-! ## A187838.P9679424013535971197

`A003151(n+1)-A001878(A000079(n))`
-/

namespace A187838.P9679424013535971197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 1) - A001878 (A000079 n).toNat

end

end A187838.P9679424013535971197

/-!
# A187839: Rank transform of the sequence floor(n*sqrt(2)-1/2); complement of A187840.

The programs for A187839, there is no canonical definition to state claims against.
-/

/-! ## A187839.P10527140772477340957

`comp[A187840(1+n)-1]+1`
-/

namespace A187839.P10527140772477340957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187840 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187839.P10527140772477340957

/-! ## A187839.P5518801419663907052

`eq[char[A187840(n+1)], A000007(n)]`
-/

namespace A187839.P5518801419663907052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187840 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187839.P5518801419663907052

/-! ## A187839.P9653067115999491730

`eq[char[A187840(n+1)], A000038(n)]`
-/

namespace A187839.P9653067115999491730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187840 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187839.P9653067115999491730

/-! ## A187839.P15144967419776972445

`eq[char[A187840(n+1)], A036987(2*n)]`
-/

namespace A187839.P15144967419776972445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187840 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187839.P15144967419776972445

/-! ## A187839.P8145885821038160745

`eq[A028310(n)-n, char[A187840(n+1)]]`
-/

namespace A187839.P8145885821038160745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187840 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A187839.P8145885821038160745

/-!
# A187840: Complement of A187839.

The programs for A187840, there is no canonical definition to state claims against.
-/

/-! ## A187840.P17709494227471538545

`eq[char[A187839(n+1)], A000007(n)]`
-/

namespace A187840.P17709494227471538545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187839 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187840.P17709494227471538545

/-! ## A187840.P1555538173742395381

`eq[char[A187839(n+1)], A000038(n)]`
-/

namespace A187840.P1555538173742395381
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187839 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187840.P1555538173742395381

/-! ## A187840.P4850400657472774778

`eq[n, A028310(n)-char[A187839(n+1)]]`
-/

namespace A187840.P4850400657472774778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187839 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A187840.P4850400657472774778

/-! ## A187840.P12724210135147643109

`eq[char[A187839(n+1)], A264739(2*n+1)]`
-/

namespace A187840.P12724210135147643109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187839 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264739 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187840.P12724210135147643109

/-! ## A187840.P6318888629340009383

`eq[char[A187839(n+1)], A151933(n)]`
-/

namespace A187840.P6318888629340009383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187839 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187840.P6318888629340009383

/-!
# A187841: Rank transform of the sequence floor(n*sqrt(2)+1/2); complement of A187842.

The programs for A187841, there is no canonical definition to state claims against.
-/

/-! ## A187841.P1754956865654194349

`comp[A187842(1+n)-1]+1`
-/

namespace A187841.P1754956865654194349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187842 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187841.P1754956865654194349

/-! ## A187841.P11823662922417402443

`eq[char[A187842(n+1)], A000007(n)]`
-/

namespace A187841.P11823662922417402443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187842 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187841.P11823662922417402443

/-! ## A187841.P15638958286019668079

`eq[char[A187842(n+1)], A000038(n)]`
-/

namespace A187841.P15638958286019668079
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187842 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187841.P15638958286019668079

/-! ## A187841.P9975263540795740141

`lt[char[A187842(n+1)], A001222(n+1)/210]`
-/

namespace A187841.P9975263540795740141
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187842 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (n + 1) : ℚ) / 210

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f3 j) n

end

end A187841.P9975263540795740141

/-! ## A187841.P5890696960350017372

`eq[char[A187842(n+1)], A151933(n)]`
-/

namespace A187841.P5890696960350017372
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187842 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187841.P5890696960350017372

/-!
# A187842: Complement of A187841.

The programs for A187842, there is no canonical definition to state claims against.
-/

/-! ## A187842.P8664737740743128348

`eq[char[A187841(n+1)], A000007(n)]`
-/

namespace A187842.P8664737740743128348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187841 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187842.P8664737740743128348

/-! ## A187842.P7169065757751556735

`A326695(A326676(n))+A326662(3*n+2)`
-/

namespace A187842.P7169065757751556735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326695 (A326676 n).toNat + A326662 (3 * n + 2)

end

end A187842.P7169065757751556735

/-! ## A187842.P9100608704969913004

`eq[char[A187841(n+1)], A151622(n)]`
-/

namespace A187842.P9100608704969913004
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187841 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151622 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187842.P9100608704969913004

/-!
# A187843: Stanley Sequence S(0,5).

The programs for A187843, there is no canonical definition to state claims against.
-/

/-! ## A187843.P1586779774345654010

`∑[A231990(A028310(n))]-5`
-/

namespace A187843.P1586779774345654010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231990 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 5

end

end A187843.P1586779774345654010

/-! ## A187843.P10573445520137939263

`∑[A231990(n-a(A000038(n)))]` with `a(0)=0`
-/

namespace A187843.P10573445520137939263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A231990 ((n : ℤ) - f1 (A000038 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187843.P10573445520137939263

/-! ## A187843.P4869133328297292188

`∑[A231990(n+1)]-A231990(n+1)`
-/

namespace A187843.P4869133328297292188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A231990 (n + 1)

end

end A187843.P4869133328297292188

/-! ## A187843.P576683422034012455

`∑[A231990(n*(a(A000038(n))+1))]` with `a(0)=0`
-/

namespace A187843.P576683422034012455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A231990 ((n : ℤ) * (f1 (A000038 n).toNat + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187843.P576683422034012455

/-! ## A187843.P4494277406312920083

`∑[A231990(A123108(2*n))]-5`
-/

namespace A187843.P4494277406312920083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231990 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 5

end

end A187843.P4494277406312920083

/-! ## A187843.P13833224095238209753

`∑[A057427(n)*A231990(A123108(2*n))]`
-/

namespace A187843.P13833224095238209753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A231990 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187843.P13833224095238209753

/-! ## A187843.P11603359158888792710

`∑[A231990(A123108(2*n))%A008458(n)]`
-/

namespace A187843.P11603359158888792710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231990 (A123108 (2 * n)).toNat) (A008458 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187843.P11603359158888792710

/-!
# A187844: Product of negated digits of n.

The programs for A187844, the canonical program `A187844.P2226367484960758357` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187844 has offset 0).

The definition of A187844 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187844.P2226367484960758357

`∏{digits}[n, -#]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187844

/-- `∏{digits}[n, -#]` -/
def P2226367484960758357.Spec : Prop :=
  ∀ n, P2226367484960758357.a n = A187844 n

theorem P2226367484960758357.correct : P2226367484960758357.Spec := by
  intro n
  simp only [A187844]

end A187844

/-! ## A187844.P12089579323497394988

`round(∏{digits}[n, 1/(n+3)-#])`
-/

namespace A187844.P12089579323497394988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 1 / (n + 3 : ℚ) - (x : ℚ)).prod

end

end A187844.P12089579323497394988

namespace A187844

/-- `round(∏{digits}[n, 1/(n+3)-#])` -/
def P12089579323497394988.Spec : Prop :=
  ∀ n, P12089579323497394988.a n = A187844 n

end A187844

/-! ## A187844.P14367525338986163071

`A007954(n)-2*A007954(A051022(n))`
-/

namespace A187844.P14367525338986163071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 n - 2 * A007954 (A051022 n).toNat

end

end A187844.P14367525338986163071

namespace A187844

/-- `A007954(n)-2*A007954(A051022(n))` -/
def P14367525338986163071.Spec : Prop :=
  ∀ n, P14367525338986163071.a n = A187844 n

end A187844

/-!
# A187845: Partial sums of A187844.

The programs for A187845, the canonical program `A187845.P8152691327204587136` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187845 has offset 0).

The definition of A187845 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187845.P8152691327204587136

`∑[∏{digits}[n, -#]]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187845

/-- `∑[∏{digits}[n, -#]]` -/
def P8152691327204587136.Spec : Prop :=
  ∀ n, P8152691327204587136.a n = A187845 n

theorem P8152691327204587136.correct : P8152691327204587136.Spec := by
  intro n
  simp only [A187845]

end A187845

/-! ## A187845.P6791479070312763195

`∏{digits}[n, -#]+a(n-1)` with `a(0)=0`
-/

namespace A187845.P6791479070312763195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => -(x : ℤ)).prod + a (n - 1)

end

end A187845.P6791479070312763195

namespace A187845

/-- `∏{digits}[n, -#]+a(n-1)` -/
def P6791479070312763195.Spec : Prop :=
  ∀ n, P6791479070312763195.a n = A187845 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6791479070312763195.correct : P6791479070312763195.Spec := by
  sequence_tactic Tactics.keepers_merged [A187845] [A187845.P6791479070312763195.f1, A187845.P6791479070312763195.a, A187845.P8152691327204587136.f2, A187845.P8152691327204587136.f1, A187845.P8152691327204587136.a] []

end A187845

/-! ## A187845.P1091386215224585513

`∑[A187844(n)]`
-/

namespace A187845.P1091386215224585513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187845.P1091386215224585513

namespace A187845

/-- `∑[A187844(n)]` -/
def P1091386215224585513.Spec : Prop :=
  ∀ n, P1091386215224585513.a n = A187845 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1091386215224585513.correct : P1091386215224585513.Spec := by
  sequence_tactic Tactics.offset_window_closers [A187845] [A187845.P1091386215224585513.f1, A187845.P1091386215224585513.a, A187845.P8152691327204587136.f2, A187845.P8152691327204587136.f1, A187845.P8152691327204587136.a] []

end A187845

/-! ## A187845.P17756314589381845704

`a(n-1)-A187844(A017281(n))` with `a(0)=0`
-/

namespace A187845.P17756314589381845704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - A187844 (A017281 n).toNat

end

end A187845.P17756314589381845704

namespace A187845

/-- `a(n-1)-A187844(A017281(n))` -/
def P17756314589381845704.Spec : Prop :=
  ∀ n, P17756314589381845704.a n = A187845 n

end A187845

/-!
# A187847: Number of permutations p of [n] with p(i) <> i^2.

The programs for A187847, the canonical program `A187847.P143815884167690208` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187847 has offset 0).

The definition of A187847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187847.P143815884167690208

`∑{#}[floor(sqrt(n)), (-1)^#*C(floor(sqrt(n)), #)*(n-#)!]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187847

/-- `∑{#}[floor(sqrt(n)), (-1)^#*C(floor(sqrt(n)), #)*(n-#)!]` -/
def P143815884167690208.Spec : Prop :=
  ∀ n, P143815884167690208.a n = A187847 n

theorem P143815884167690208.correct : P143815884167690208.Spec := by
  intro n
  simp only [A187847]

end A187847

/-! ## A187847.P1447247958181774030

`A047920(∑[n]+A000196(n))`
-/

namespace A187847.P1447247958181774030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A000196 n).toNat

end

end A187847.P1447247958181774030

namespace A187847

/-- `A047920(∑[n]+A000196(n))` -/
def P1447247958181774030.Spec : Prop :=
  ∀ n, P1447247958181774030.a n = A187847 n

end A187847

/-! ## A187847.P14753275317779907044

`A068106(A028391(n)+A000217(n))`
-/

namespace A187847.P14753275317779907044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068106 (A028391 n + A000217 n).toNat

end

end A187847.P14753275317779907044

namespace A187847

/-- `A068106(A028391(n)+A000217(n))` -/
def P14753275317779907044.Spec : Prop :=
  ∀ n, P14753275317779907044.a n = A187847 n

end A187847

/-!
# A187848: a(n) is the moment of order n for the probability density function defined by rho(x)=exp(x-1)/((Ei(x-1))^2+Pi^2) over the interval 1..infinity, with Ei the exponential integral.

The programs for A187848, there is no canonical definition to state claims against.
-/

/-! ## A187848.P1562022776636801227

`A056173(10^n)+∑{d}[n+1, #]`
-/

namespace A187848.P1562022776636801227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056173 (10 ^ n) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A187848.P1562022776636801227

/-!
# A187850: T(n,k) is the number of n-step king-knight's tours (piece capable of both kinds of moves) on a k X k board summed over all starting positions.

The programs for A187850, there is no canonical definition to state claims against.
-/

/-! ## A187850.P12663742468738312016

`A187027(n+1)+A181831(A185254(n))`
-/

namespace A187850.P12663742468738312016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187027 (n + 1) + A181831 (A185254 n).toNat

end

end A187850.P12663742468738312016

/-! ## A187850.P8138501164449699447

`A187027(A043317(n+1))`
-/

namespace A187850.P8138501164449699447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187027 (A043317 (n + 1)).toNat

end

end A187850.P8138501164449699447

/-!
# A187851: Number of 3-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187851, the canonical program `A187851.P5844894619976908263` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187851 has offset 1).

The definition of A187851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187851.P5844894619976908263

`ogf((24x+232x^2+216x^3+32x^4-24x^5)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187851

/-- `ogf((24x+232x^2+216x^3+32x^4-24x^5)/(1-3x+3x^2-x^3))` -/
def P5844894619976908263.Spec : Prop :=
  ∀ n, P5844894619976908263.a n = A187851 (n + 1)

theorem P5844894619976908263.correct : P5844894619976908263.Spec := by
  intro n
  simp only [A187851, Nat.add_sub_cancel]

end A187851

/-! ## A187851.P11603342663317952833

`A187850(∑[n+2]+4)`
-/

namespace A187851.P11603342663317952833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187851.P11603342663317952833

namespace A187851

/-- `A187850(∑[n+2]+4)` -/
def P11603342663317952833.Spec : Prop :=
  ∀ n, P11603342663317952833.a n = A187851 (n + 1)

end A187851

/-!
# A187852: Number of 4-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187852, there is no canonical definition to state claims against.
-/

/-! ## A187852.P11381778254757939340

`A187850(A141214(n)+7)`
-/

namespace A187852.P11381778254757939340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (A141214 n + 7).toNat

end

end A187852.P11381778254757939340

/-!
# A187853: Number of 5-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187853, there is no canonical definition to state claims against.
-/

/-! ## A187853.P9237883072276748226

`A187850(A167499(n+3))`
-/

namespace A187853.P9237883072276748226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (A167499 (n + 3)).toNat

end

end A187853.P9237883072276748226

/-!
# A187854: Number of 6-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187854, there is no canonical definition to state claims against.
-/

/-! ## A187854.P7536848684851860021

`A187850(A166136(n+4))`
-/

namespace A187854.P7536848684851860021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (A166136 (n + 4)).toNat

end

end A187854.P7536848684851860021

/-!
# A187855: Number of 7-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187855, there is no canonical definition to state claims against.
-/

/-! ## A187855.P15693410833679709585

`A187850(A056119(n)+28)`
-/

namespace A187855.P15693410833679709585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (A056119 n + 28).toNat

end

end A187855.P15693410833679709585

/-!
# A187856: Number of 8-step king-knight's tours (piece capable of both kinds of moves) on an n X n board summed over all starting positions.

The programs for A187856, there is no canonical definition to state claims against.
-/

/-! ## A187856.P14597485084245202430

`A187850(eq[13, A066657(n)])`
-/

namespace A187856.P14597485084245202430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187850 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187856.P14597485084245202430

/-!
# A187858: Number of 3-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187858, the canonical program `A187858.P9487082366918217034` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187858 has offset 1).

The definition of A187858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187858.P9487082366918217034

`ogf((2x+75x^2+17x^3+57x^4-23x^5)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187858

/-- `ogf((2x+75x^2+17x^3+57x^4-23x^5)/(1-3x+3x^2-x^3))` -/
def P9487082366918217034.Spec : Prop :=
  ∀ n, P9487082366918217034.a n = A187858 (n + 1)

theorem P9487082366918217034.correct : P9487082366918217034.Spec := by
  intro n
  simp only [A187858, Nat.add_sub_cancel]

end A187858

/-! ## A187858.P6804958050067219663

`A187857(∑[n+2]+4)`
-/

namespace A187858.P6804958050067219663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187858.P6804958050067219663

namespace A187858

/-- `A187857(∑[n+2]+4)` -/
def P6804958050067219663.Spec : Prop :=
  ∀ n, P6804958050067219663.a n = A187858 (n + 1)

end A187858

/-!
# A187859: Number of 4-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187859, the canonical program `A187859.P14089755462888991649` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187859 has offset 1).

The definition of A187859 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187859.P14089755462888991649

`ogf((216x^2+320x^3+498x^4-146x^5+247x^6-141x^7)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187859

/-- `ogf((216x^2+320x^3+498x^4-146x^5+247x^6-141x^7)/(1-3x+3x^2-x^3))` -/
def P14089755462888991649.Spec : Prop :=
  ∀ n, P14089755462888991649.a n = A187859 (n + 1)

theorem P14089755462888991649.correct : P14089755462888991649.Spec := by
  intro n
  simp only [A187859, Nat.add_sub_cancel]

end A187859

/-! ## A187859.P1970929085117887813

`A187857(∑[n+3]+7)`
-/

namespace A187859.P1970929085117887813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187859.P1970929085117887813

namespace A187859

/-- `A187857(∑[n+3]+7)` -/
def P1970929085117887813.Spec : Prop :=
  ∀ n, P1970929085117887813.a n = A187859 (n + 1)

end A187859

/-!
# A187860: Number of 5-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187860, there is no canonical definition to state claims against.
-/

/-! ## A187860.P2674381031240417823

`A187857(∑[n+4]+11)`
-/

namespace A187860.P2674381031240417823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A187860.P2674381031240417823

/-!
# A187861: Number of 6-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187861, there is no canonical definition to state claims against.
-/

/-! ## A187861.P8638774132820322753

`A187857(A166136(n+4))`
-/

namespace A187861.P8638774132820322753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (A166136 (n + 4)).toNat

end

end A187861.P8638774132820322753

/-!
# A187862: Number of 7-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187862, there is no canonical definition to state claims against.
-/

/-! ## A187862.P3677674483398831978

`A187857(A056119(n)+28)`
-/

namespace A187862.P3677674483398831978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (A056119 n + 28).toNat

end

end A187862.P3677674483398831978

/-!
# A187863: Number of 8-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187863, there is no canonical definition to state claims against.
-/

/-! ## A187863.P16690601227979663166

`A187857(eq[13, A066657(n)])`
-/

namespace A187863.P16690601227979663166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187863.P16690601227979663166

/-!
# A187864: Number of 9-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187864, there is no canonical definition to state claims against.
-/

/-! ## A187864.P9474958574077608067

`A187857(eq[17, A066657(n)])`
-/

namespace A187864.P9474958574077608067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187864.P9474958574077608067

/-!
# A187865: Number of 10-step one space for components leftwards or up, two space for components rightwards or down asymmetric quasi-queen's tours (antidiagonal moves become knight moves) on an n X n board summed over all starting positions.

The programs for A187865, there is no canonical definition to state claims against.
-/

/-! ## A187865.P4626855264397766103

`A187857(eq[11, A131818(n+1)])`
-/

namespace A187865.P4626855264397766103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187857 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187865.P4626855264397766103

/-!
# A187867: Near-repdigit primes that are also deletable primes.

The programs for A187867, there is no canonical definition to state claims against.
-/

/-! ## A187867.P2744421421978298305

`∩[A164937(n+1), A059806(A305352(n+1))]`
-/

namespace A187867.P2744421421978298305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (A305352 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187867.P2744421421978298305

/-! ## A187867.P8378122521638628885

`∩[A210666(n+1), A059806(A305352(n+1))]`
-/

namespace A187867.P8378122521638628885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210666 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (A305352 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187867.P8378122521638628885

/-! ## A187867.P15098656186226098185

`∩[A073064(n+1), A347864(n+1)]`
-/

namespace A187867.P15098656186226098185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073064 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187867.P15098656186226098185

/-! ## A187867.P13160044386677335799

`∩[A109303(n+1), A347864(n+1)]`
-/

namespace A187867.P13160044386677335799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187867.P13160044386677335799

/-! ## A187867.P17804606923306322573

`∩[A155075(n+1), A347864(n+1)]`
-/

namespace A187867.P17804606923306322573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155075 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187867.P17804606923306322573

/-!
# A187869: a(n) is the concatenation of the numbers appearing in row n of the lexicographically earliest prime pyramid (A051237).

The programs for A187869, there is no canonical definition to state claims against.
-/

/-! ## A187869.P15612672057776692502

`A000027(A187871(n+1))`
-/

namespace A187869.P15612672057776692502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A187871 (n + 1)).toNat

end

end A187869.P15612672057776692502

/-! ## A187869.P16587449871293025414

`A187871(C(A018350(n+1), n))`
-/

namespace A187869.P16587449871293025414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187871 (Nat.choose (A018350 (n + 1)).toNat n)

end

end A187869.P16587449871293025414

/-!
# A187870: Numerator of the coefficient of x^(2n) in the expansion of 1/x^4 - 1/(3*x^2) - 1/(x^3*arctanh(x)).

The programs for A187870, there is no canonical definition to state claims against.
-/

/-! ## A187870.P717622135688900896

`abs(A216272(n+2))`
-/

namespace A187870.P717622135688900896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A216272 (n + 2)|

end

end A187870.P717622135688900896

/-! ## A187870.P2616017869524025585

`∏[-ratio[A216272(n+1)]]`
-/

namespace A187870.P2616017869524025585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216272 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((f2 (n + 1) : ℚ) / (f2 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A187870.P2616017869524025585

/-! ## A187870.P14158831417824355862

`lcm(2, A216272(A020725(n+1)))`
-/

namespace A187870.P14158831417824355862
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A216272 (A020725 (n + 1)).toNat)

end

end A187870.P14158831417824355862

/-! ## A187870.P2777661467079702827

`lcm(4, A216272(A065475(n+1)))`
-/

namespace A187870.P2777661467079702827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A216272 (A065475 (n + 1)).toNat)

end

end A187870.P2777661467079702827

/-! ## A187870.P10483505929160815715

`-(A034947(n²+5)*A216272(n+2))`
-/

namespace A187870.P10483505929160815715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A034947 (n ^ 2 + 5) * A216272 (n + 2))

end

end A187870.P10483505929160815715

/-!
# A187872: Second smallest prime after 2^n.

The programs for A187872, there is no canonical definition to state claims against.
-/

/-! ## A187872.P2068491813779161386

`A055670(A007053(n)+2)-1`
-/

namespace A187872.P2068491813779161386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A007053 n + 2).toNat - 1

end

end A187872.P2068491813779161386

/-! ## A187872.P9501177797641085183

`A151800(A014210(n))`
-/

namespace A187872.P9501177797641085183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A014210 n).toNat

end

end A187872.P9501177797641085183

/-! ## A187872.P1750521059892910154

`A065091(1+A007053(n))`
-/

namespace A187872.P1750521059892910154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + A007053 n).toNat

end

end A187872.P1750521059892910154

/-! ## A187872.P16191840614602696177

`A000040(2+A007053(n))`
-/

namespace A187872.P16191840614602696177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 + A007053 n).toNat

end

end A187872.P16191840614602696177

/-! ## A187872.P6625182304004729975

`A101300(2^n)`
-/

namespace A187872.P6625182304004729975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101300 (2 ^ n)

end

end A187872.P6625182304004729975

/-!
# A187873: Second smallest prime after n^2.

The programs for A187873, the canonical program `A187873.P9292529575938143401` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187873 has offset 0).

The definition of A187873 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 317 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187873.P11290730868828327614

`A065091(A038107(n)+1)`
-/

namespace A187873.P11290730868828327614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A038107 n + 1).toNat

end

end A187873.P11290730868828327614

namespace A187873

/-- `A065091(A038107(n)+1)` -/
def P11290730868828327614.Spec : Prop :=
  ∀ n, P11290730868828327614.a n = A187873 n

end A187873

/-! ## A187873.P10124068420862221284

`A000040(2+A038107(n))`
-/

namespace A187873.P10124068420862221284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 + A038107 n).toNat

end

end A187873.P10124068420862221284

namespace A187873

/-- `A000040(2+A038107(n))` -/
def P10124068420862221284.Spec : Prop :=
  ∀ n, P10124068420862221284.a n = A187873 n

end A187873

/-! ## A187873.P10404164681626024605

`A006005(A038107(n)+2)`
-/

namespace A187873.P10404164681626024605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A038107 n + 2).toNat

end

end A187873.P10404164681626024605

namespace A187873

/-- `A006005(A038107(n)+2)` -/
def P10404164681626024605.Spec : Prop :=
  ∀ n, P10404164681626024605.a n = A187873 n

end A187873

/-! ## A187873.P8513231427695860526

`A008578(3+A038107(n))`
-/

namespace A187873.P8513231427695860526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 + A038107 n).toNat

end

end A187873.P8513231427695860526

namespace A187873

/-- `A008578(3+A038107(n))` -/
def P8513231427695860526.Spec : Prop :=
  ∀ n, P8513231427695860526.a n = A187873 n

end A187873

/-! ## A187873.P14439238562173265131

`A006093(A038107(n)+2)+1`
-/

namespace A187873.P14439238562173265131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A038107 n + 2).toNat + 1

end

end A187873.P14439238562173265131

namespace A187873

/-- `A006093(A038107(n)+2)+1` -/
def P14439238562173265131.Spec : Prop :=
  ∀ n, P14439238562173265131.a n = A187873 n

end A187873

/-! ## A187873.P9292529575938143401

`A151800(A151800(n²))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A187873

/-- `A151800(A151800(n²))` -/
def P9292529575938143401.Spec : Prop :=
  ∀ n, P9292529575938143401.a n = A187873 n

theorem P9292529575938143401.correct : P9292529575938143401.Spec := by
  intro n
  simp only [A187873]

end A187873

/-! ## A187873.P1166136344447903935

`A207790(2*(A038107(n)+2))`
-/

namespace A187873.P1166136344447903935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207790 (2 * (A038107 n + 2)).toNat

end

end A187873.P1166136344447903935

namespace A187873

/-- `A207790(2*(A038107(n)+2))` -/
def P1166136344447903935.Spec : Prop :=
  ∀ n, P1166136344447903935.a n = A187873 n

end A187873

/-! ## A187873.P15427601935136725286

`A101300(n²)`
-/

namespace A187873.P15427601935136725286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101300 (n ^ 2)

end

end A187873.P15427601935136725286

namespace A187873

/-- `A101300(n²)` -/
def P15427601935136725286.Spec : Prop :=
  ∀ n, P15427601935136725286.a n = A187873 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15427601935136725286.correct : P15427601935136725286.Spec := by
  sequence_tactic Tactics.offset_window_closers [A187873] [A187873.P15427601935136725286.a, A187873.P9292529575938143401.a] []

end A187873

/-! ## A187873.P11187060873244899427

`A105161(n²)+n²`
-/

namespace A187873.P11187060873244899427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105161 (n ^ 2) + (n ^ 2 : ℤ)

end

end A187873.P11187060873244899427

namespace A187873

/-- `A105161(n²)+n²` -/
def P11187060873244899427.Spec : Prop :=
  ∀ n, P11187060873244899427.a n = A187873 n

end A187873

/-! ## A187873.P4201682592251581029

`A067792(A007918(n²))`
-/

namespace A187873.P4201682592251581029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (A007918 (n ^ 2)).toNat

end

end A187873.P4201682592251581029

namespace A187873

/-- `A067792(A007918(n²))` -/
def P4201682592251581029.Spec : Prop :=
  ∀ n, P4201682592251581029.a n = A187873 n

end A187873

/-! ## A187873.P9005755164559409018

`A066169(A007918(n²))`
-/

namespace A187873.P9005755164559409018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066169 (A007918 (n ^ 2)).toNat

end

end A187873.P9005755164559409018

namespace A187873

/-- `A066169(A007918(n²))` -/
def P9005755164559409018.Spec : Prop :=
  ∀ n, P9005755164559409018.a n = A187873 n

end A187873

/-! ## A187873.P13056727241481245756

`A003961(A151800(n²))`
-/

namespace A187873.P13056727241481245756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A151800 (n ^ 2)).toNat

end

end A187873.P13056727241481245756

namespace A187873

/-- `A003961(A151800(n²))` -/
def P13056727241481245756.Spec : Prop :=
  ∀ n, P13056727241481245756.a n = A187873 n

end A187873

/-! ## A187873.P8038550862062379420

`A007918(A007918(n²)+1)`
-/

namespace A187873.P8038550862062379420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A007918 (n ^ 2) + 1).toNat

end

end A187873.P8038550862062379420

namespace A187873

/-- `A007918(A007918(n²)+1)` -/
def P8038550862062379420.Spec : Prop :=
  ∀ n, P8038550862062379420.a n = A187873 n

end A187873

/-!
# A187874: Second smallest prime after n!.

The programs for A187874, there is no canonical definition to state claims against.
-/

/-! ## A187874.P15356050269046075838

`A275272(A028310(n))+n!`
-/

namespace A187874.P15356050269046075838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275272 (A028310 n).toNat + (Nat.factorial n : ℤ)

end

end A187874.P15356050269046075838

/-! ## A187874.P4051339139401077387

`A275272(A028310(n))+A000142(n)`
-/

namespace A187874.P4051339139401077387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275272 (A028310 n).toNat + A000142 n

end

end A187874.P4051339139401077387

/-! ## A187874.P1062627094612538227

`A275272(A028310(n))+Δ[A003422(n)]`
-/

namespace A187874.P1062627094612538227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275272 (A028310 n).toNat + (f1 (n + 1) - f1 n)

end

end A187874.P1062627094612538227

/-! ## A187874.P6586809473562846783

`A275272(A000007(n)+n)+A000142(n)`
-/

namespace A187874.P6586809473562846783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275272 (A000007 n + (n : ℤ)).toNat + A000142 n

end

end A187874.P6586809473562846783

/-!
# A187877: Numbers k such that sopfr(k + bigomega(k)) = sopfr(k).

The programs for A187877, there is no canonical definition to state claims against.
-/

/-! ## A187877.P4797849432918549895

`A104356(n)*A358371(A083378(n+1))`
-/

namespace A187877.P4797849432918549895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104356 n * A358371 (A083378 (n + 1)).toNat

end

end A187877.P4797849432918549895

/-!
# A187878: Numbers k such that sopfr(k + omega(k)) = sopfr(k), where sopfr(i) = A001414(i) and omega(i) = A001221(i).

The programs for A187878, there is no canonical definition to state claims against.
-/

/-! ## A187878.P14467602047262033420

`A136149(A006378(n+1))+A091219(n+5)`
-/

namespace A187878.P14467602047262033420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136149 (A006378 (n + 1)).toNat + A091219 (n + 5)

end

end A187878.P14467602047262033420

/-!
# A187879: a(n) = 3^(n^3).

The programs for A187879, there is no canonical definition to state claims against.
-/

/-! ## A187879.P12530920706635948677

`3^n^3`
-/

namespace A187879.P12530920706635948677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n ^ 3

end

end A187879.P12530920706635948677

/-!
# A187881: Triangle read by rows: the n-th column consists of n n's followed by 0's.

The programs for A187881, the canonical program `A187881.P17144407328644083593` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187881 has offset 1).

The definition of A187881 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187881.P2084776097141696887

`A101688(n)*A002260(n+1)`
-/

namespace A187881.P2084776097141696887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A002260 (n + 1)

end

end A187881.P2084776097141696887

namespace A187881

/-- `A101688(n)*A002260(n+1)` -/
def P2084776097141696887.Spec : Prop :=
  ∀ n, P2084776097141696887.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P17144407328644083593

`floor((2*A002260(n+1)+1)/(A003056(n)+3))*A002260(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187881

/-- `floor((2*A002260(n+1)+1)/(A003056(n)+3))*A002260(n+1)` -/
def P17144407328644083593.Spec : Prop :=
  ∀ n, P17144407328644083593.a n = A187881 (n + 1)

theorem P17144407328644083593.correct : P17144407328644083593.Spec := by
  intro n
  simp only [A187881, Nat.add_sub_cancel]

end A187881

/-! ## A187881.P10064660730463191380

`(col(n)+1)*ceil(sqrt(8*(n+1)))%2`
-/

namespace A187881.P10064660730463191380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * Int.tmod ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ 2

end

end A187881.P10064660730463191380

namespace A187881

/-- `(col(n)+1)*ceil(sqrt(8*(n+1)))%2` -/
def P10064660730463191380.Spec : Prop :=
  ∀ n, P10064660730463191380.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P14579193485245558094

`and(1, ceil(sqrt(8*(n+1))))+gcd(T(n-1,k-1), T(n-2,k-1))` with `a(0)=1`
-/

namespace A187881.P14579193485245558094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ + (Int.gcd (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2Left a n) : ℤ)

end

end A187881.P14579193485245558094

namespace A187881

/-- `and(1, ceil(sqrt(8*(n+1))))+gcd(T(n-1,k-1), T(n-2,k-1))` -/
def P14579193485245558094.Spec : Prop :=
  ∀ n, P14579193485245558094.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P13682721034192907504

`(col(n)+1)*char[2*n-n%floor(sqrt(n+1))]`
-/

namespace A187881.P13682721034192907504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n % Nat.sqrt (n + 1) : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1) * (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A187881.P13682721034192907504

namespace A187881

/-- `(col(n)+1)*char[2*n-n%floor(sqrt(n+1))]` -/
def P13682721034192907504.Spec : Prop :=
  ∀ n, (P13682721034192907504.a n : ℤ) = A187881 (n + 1)

end A187881

/-! ## A187881.P7527309965267259622

`(1+col(n))*A101688(n)`
-/

namespace A187881.P7527309965267259622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triCol n : ℤ) * A101688 n

end

end A187881.P7527309965267259622

namespace A187881

/-- `(1+col(n))*A101688(n)` -/
def P7527309965267259622.Spec : Prop :=
  ∀ n, P7527309965267259622.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P17971224726943022571

`(A002262(n)+1)*and(1, ceil(sqrt(8*(n+1))))`
-/

namespace A187881.P17971224726943022571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * Int.land 1 ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉

end

end A187881.P17971224726943022571

namespace A187881

/-- `(A002262(n)+1)*and(1, ceil(sqrt(8*(n+1))))` -/
def P17971224726943022571.Spec : Prop :=
  ∀ n, P17971224726943022571.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P15289237677590086939

`abs(A140756(n+1))*and(1, ceil(sqrt(8*(n+1))))`
-/

namespace A187881.P15289237677590086939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A140756 (n + 1)| * Int.land 1 ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉

end

end A187881.P15289237677590086939

namespace A187881

/-- `abs(A140756(n+1))*and(1, ceil(sqrt(8*(n+1))))` -/
def P15289237677590086939.Spec : Prop :=
  ∀ n, P15289237677590086939.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P8758229836894064141

`(sqrt(A143844(n))+1)*and(1, ceil(sqrt(8*(n+1))))`
-/

namespace A187881.P8758229836894064141
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sqrt (A143844 n : ℝ) + 1) * (Int.land 1 ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ : ℝ)

end

end A187881.P8758229836894064141

namespace A187881

/-- `(sqrt(A143844(n))+1)*and(1, ceil(sqrt(8*(n+1))))` -/
def P8758229836894064141.Spec : Prop :=
  ∀ n, P8758229836894064141.a n = (A187881 (n + 1) : ℝ)

end A187881

/-! ## A187881.P14291979858208882411

`(A002262(n)+1)*A101688(n)`
-/

namespace A187881.P14291979858208882411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A101688 n

end

end A187881.P14291979858208882411

namespace A187881

/-- `(A002262(n)+1)*A101688(n)` -/
def P14291979858208882411.Spec : Prop :=
  ∀ n, P14291979858208882411.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P17091670521704830589

`A051125(n+1)*A101688(n)`
-/

namespace A187881.P17091670521704830589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051125 (n + 1) * A101688 n

end

end A187881.P17091670521704830589

namespace A187881

/-- `A051125(n+1)*A101688(n)` -/
def P17091670521704830589.Spec : Prop :=
  ∀ n, P17091670521704830589.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P11913530622738299423

`A101688(n)*A123229(n+1)`
-/

namespace A187881.P11913530622738299423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A123229 (n + 1)

end

end A187881.P11913530622738299423

namespace A187881

/-- `A101688(n)*A123229(n+1)` -/
def P11913530622738299423.Spec : Prop :=
  ∀ n, P11913530622738299423.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P7188335888144433603

`A101688(n)*A131818(n+1)`
-/

namespace A187881.P7188335888144433603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A131818 (n + 1)

end

end A187881.P7188335888144433603

namespace A187881

/-- `A101688(n)*A131818(n+1)` -/
def P7188335888144433603.Spec : Prop :=
  ∀ n, P7188335888144433603.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P11758692983267147324

`A101688(n)*A134544(n+1)`
-/

namespace A187881.P11758692983267147324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A134544 (n + 1)

end

end A187881.P11758692983267147324

namespace A187881

/-- `A101688(n)*A134544(n+1)` -/
def P11758692983267147324.Spec : Prop :=
  ∀ n, P11758692983267147324.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P10819565359314246722

`A101688(n)*A134868(n+1)`
-/

namespace A187881.P10819565359314246722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A134868 (n + 1)

end

end A187881.P10819565359314246722

namespace A187881

/-- `A101688(n)*A134868(n+1)` -/
def P10819565359314246722.Spec : Prop :=
  ∀ n, P10819565359314246722.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P7029274013541952135

`A101688(n)*A135223(n+1)`
-/

namespace A187881.P7029274013541952135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A135223 (n + 1)

end

end A187881.P7029274013541952135

namespace A187881

/-- `A101688(n)*A135223(n+1)` -/
def P7029274013541952135.Spec : Prop :=
  ∀ n, P7029274013541952135.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P15974281347408143389

`A101688(n)*A143310(n+1)`
-/

namespace A187881.P15974281347408143389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A143310 (n + 1)

end

end A187881.P15974281347408143389

namespace A187881

/-- `A101688(n)*A143310(n+1)` -/
def P15974281347408143389.Spec : Prop :=
  ∀ n, P15974281347408143389.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P6155575931171222869

`A140756(n+1)*A187034(n)`
-/

namespace A187881.P6155575931171222869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140756 (n + 1) * A187034 n

end

end A187881.P6155575931171222869

namespace A187881

/-- `A140756(n+1)*A187034(n)` -/
def P6155575931171222869.Spec : Prop :=
  ∀ n, P6155575931171222869.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P11274284830310541504

`A101688(n)*A384660(n+1)`
-/

namespace A187881.P11274284830310541504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n * A384660 (n + 1)

end

end A187881.P11274284830310541504

namespace A187881

/-- `A101688(n)*A384660(n+1)` -/
def P11274284830310541504.Spec : Prop :=
  ∀ n, P11274284830310541504.a n = A187881 (n + 1)

end A187881

/-! ## A187881.P8300353022661227872

`A095833(n+1)%A102515(n)`
-/

namespace A187881.P8300353022661227872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095833 (n + 1)) (A102515 n)

end

end A187881.P8300353022661227872

namespace A187881

/-- `A095833(n+1)%A102515(n)` -/
def P8300353022661227872.Spec : Prop :=
  ∀ n, P8300353022661227872.a n = A187881 (n + 1)

end A187881

/-!
# A187882: Terms of A186102 for which A186102(n) > n + prime(n).

The programs for A187882, there is no canonical definition to state claims against.
-/

/-! ## A187882.P3037687906873758637

`A186102(lt[A014688(n+1), A186102(n+1)]+1)`
-/

namespace A187882.P3037687906873758637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186102 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186102 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A187882.P3037687906873758637

/-!
# A187883: Triangle by rows, A003983 * A000012 as infinite lower triangular matrices.

The programs for A187883, the canonical program `A187883.P3767991182313319745` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187883 has offset 1).

The definition of A187883 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187883.P3767991182313319745

`A168258(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187883

/-- `A168258(1+n)+T(n-1,k)` -/
def P3767991182313319745.Spec : Prop :=
  ∀ n, P3767991182313319745.a n = A187883 (n + 1)

theorem P3767991182313319745.correct : P3767991182313319745.Spec := by
  intro n
  simp only [A187883, Nat.add_sub_cancel]

end A187883

/-! ## A187883.P13619241274672149141

`A299230(A341725(n))`
-/

namespace A187883.P13619241274672149141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299230 (A341725 n).toNat

end

end A187883.P13619241274672149141

namespace A187883

/-- `A299230(A341725(n))` -/
def P13619241274672149141.Spec : Prop :=
  ∀ n, P13619241274672149141.a n = A187883 (n + 1)

end A187883

/-! ## A187883.P14505782732472991770

`A000523(∑{d}[A143411(n), #]+2)`
-/

namespace A187883.P14505782732472991770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (∑ d ∈ Nat.divisors (f1 n).natAbs, d + 2)

end

end A187883.P14505782732472991770

namespace A187883

/-- `A000523(∑{d}[A143411(n), #]+2)` -/
def P14505782732472991770.Spec : Prop :=
  ∀ n, P14505782732472991770.a n = A187883 (n + 1)

end A187883

/-! ## A187883.P9951216403587886689

`A070939(A109316(n)*A130321(n))`
-/

namespace A187883.P9951216403587886689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A109316 n * A130321 n).toNat

end

end A187883.P9951216403587886689

namespace A187883

/-- `A070939(A109316(n)*A130321(n))` -/
def P9951216403587886689.Spec : Prop :=
  ∀ n, P9951216403587886689.a n = A187883 (n + 1)

end A187883

/-! ## A187883.P4967658820323592078

`A029837(A027379(A280784(n+1)))-1`
-/

namespace A187883.P4967658820323592078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A027379 (A280784 (n + 1)).toNat).toNat - 1

end

end A187883.P4967658820323592078

namespace A187883

/-- `A029837(A027379(A280784(n+1)))-1` -/
def P4967658820323592078.Spec : Prop :=
  ∀ n, P4967658820323592078.a n = A187883 (n + 1)

end A187883

/-!
# A187884: Numbers n such that n*p + 1 is not a square for any prime p.

The programs for A187884, there is no canonical definition to state claims against.
-/

/-! ## A187884.P9328131376660416686

`eq[0, A187886(n+1)]+1`
-/

namespace A187884.P9328131376660416686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187886 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A187884.P9328131376660416686

/-! ## A187884.P8991917068529668299

`record[n+2-A187886(n+2)]`
-/

namespace A187884.P8991917068529668299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A187886 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187884.P8991917068529668299

/-! ## A187884.P16077577855413819236

`record[gcd(n+4, A187886(n+4))]`
-/

namespace A187884.P16077577855413819236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 4 : ℤ) (A187886 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187884.P16077577855413819236

/-! ## A187884.P7343640084788414054

`eq[0, A187886(A028310(n))]`
-/

namespace A187884.P7343640084788414054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187886 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A187884.P7343640084788414054

/-! ## A187884.P12464751234491379881

`A020725(lt[A187886(n+1), 1])`
-/

namespace A187884.P12464751234491379881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187886 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A187884.P12464751234491379881

/-!
# A187885: Numbers n such that n*p + 1 is a square for some prime p.

The programs for A187885, there is no canonical definition to state claims against.
-/

/-! ## A187885.P4338471662944961762

`comp[A187884(1+n)-1]+1`
-/

namespace A187885.P4338471662944961762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187885.P4338471662944961762

/-! ## A187885.P10777772086914163713

`comp[∪[A187884(n+1), A187859(n+2)]]`
-/

namespace A187885.P10777772086914163713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187859 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187885.P10777772086914163713

/-! ## A187885.P8655302634231218458

`comp[∪[A187884(n+1), A187861(n+2)]]`
-/

namespace A187885.P8655302634231218458
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187861 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187885.P8655302634231218458

/-! ## A187885.P3821218064483420650

`comp[∪[A187860(3*n+1), A187884(n+1)]]`
-/

namespace A187885.P3821218064483420650
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187860 (3 * n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187884 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A187885.P3821218064483420650

/-! ## A187885.P3171356775785019831

`lt[0, A187886(n+1)]+1`
-/

namespace A187885.P3171356775785019831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187886 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187885.P3171356775785019831

/-!
# A187887: Riordan matrix (1/((1-x)*sqrt(1-4*x)),x/(1-x)).

The programs for A187887, there is no canonical definition to state claims against.
-/

/-! ## A187887.P6481383694198575347

`A187888(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A187887.P6481383694198575347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A187888 n + SequenceMachineLib.triUp a n

end

end A187887.P6481383694198575347

/-! ## A187887.P3950815315889323946

`A187888(n)+A187888(n+1)%A187888(n)`
-/

namespace A187887.P3950815315889323946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187888 n + Int.tmod (A187888 (n + 1)) (A187888 n)

end

end A187887.P3950815315889323946

/-! ## A187887.P810728981674340805

`A187888(comp[∑[n]])`
-/

namespace A187887.P810728981674340805
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187888 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A187887.P810728981674340805

/-! ## A187887.P7292380082090593106

`A187888(A014132(n+1)-A000007(n))-A000007(n)`
-/

namespace A187887.P7292380082090593106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187888 (A014132 (n + 1) - A000007 n).toNat - A000007 n

end

end A187887.P7292380082090593106

/-!
# A187888: Riordan matrix (1/sqrt(1-4*x),x/(1-x)).

The programs for A187888, there is no canonical definition to state claims against.
-/

/-! ## A187888.P8021200064388153476

`A092392(n)-A332671(∑[n+3]-2)`
-/

namespace A187888.P8021200064388153476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 n - A332671 (∑ j ∈ Finset.range (n + 1), f1 j - 2)

end

end A187888.P8021200064388153476

/-! ## A187888.P12709800878772474357

`A092392(n)-A004198(A051139(n))`
-/

namespace A187888.P12709800878772474357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 n - A004198 (A051139 n).toNat

end

end A187888.P12709800878772474357

/-! ## A187888.P16447620329295853997

`A092392(n)-A014504(A093160(n))`
-/

namespace A187888.P16447620329295853997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 n - A014504 (A093160 n).toNat

end

end A187888.P16447620329295853997

/-! ## A187888.P1327274219490187318

`A092392(n)-A156660(A189389(n))`
-/

namespace A187888.P1327274219490187318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 n - A156660 (A189389 n).toNat

end

end A187888.P1327274219490187318

/-! ## A187888.P9644351462839444828

`A092392(n)-A276077(A120588(n))`
-/

namespace A187888.P9644351462839444828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 n - A276077 (A120588 n).toNat

end

end A187888.P9644351462839444828

/-!
# A187889: Riordan matrix (1/(1-x-x^2-x^3),(x+x^2+x^3)/(1-x-x^2-x^3)).

The programs for A187889, there is no canonical definition to state claims against.
-/

/-! ## A187889.P3903610009112118967

`A200139(n)-A054908(A134379(n))`
-/

namespace A187889.P3903610009112118967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200139 n - A054908 (A134379 n).toNat

end

end A187889.P3903610009112118967

/-! ## A187889.P8636461962936685696

`A353593(n)-A054908(A134379(n))`
-/

namespace A187889.P8636461962936685696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353593 n - A054908 (A134379 n).toNat

end

end A187889.P8636461962936685696

/-! ## A187889.P5490347600978530566

`A200139(n)-A284256(A321630(n))`
-/

namespace A187889.P5490347600978530566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200139 n - A284256 (A321630 n).toNat

end

end A187889.P5490347600978530566

/-! ## A187889.P8032453880777090783

`A200139(n)-A321694(A321507(n))`
-/

namespace A187889.P8032453880777090783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200139 n - A321694 (A321507 n).toNat

end

end A187889.P8032453880777090783

/-!
# A187890: a(1) = 0, a(2) = 4, a(n) = a(n-1) + a(n-2) - 1.

The programs for A187890, the canonical program `A187890.P3805988241375962523` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187890 has offset 1).

The definition of A187890 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-1` (program `A187890.P3805988241375962523`, by `A187890.P3805988241375962523.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187890.P15128074490258217459

`ogf((4x-5x^2)/(1-2x+x^3))`
-/

namespace A187890.P15128074490258217459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -5] [1, -2, 0, 1] n

end

end A187890.P15128074490258217459

namespace A187890

/-- `ogf((4x-5x^2)/(1-2x+x^3))` -/
def P15128074490258217459.Spec : Prop :=
  ∀ n, P15128074490258217459.a n = A187890 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15128074490258217459.correct : P15128074490258217459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187890, Nat.add_sub_cancel, A187890.P15128074490258217459.a, A187890.P3805988241375962523.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187890

/-! ## A187890.P3805988241375962523

`a(n-1)+a(n-2)-1` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187890

/-- `a(n-1)+a(n-2)-1` -/
def P3805988241375962523.Spec : Prop :=
  ∀ n, P3805988241375962523.a n = A187890 (n + 1)

theorem P3805988241375962523.correct : P3805988241375962523.Spec := by
  intro n
  simp only [A187890, Nat.add_sub_cancel]

end A187890

/-! ## A187890.P17666796304576565092

`a(n-1)-1+a(n-2)` with `a(0)=0, a(1)=4`
-/

namespace A187890.P17666796304576565092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 1) - 1 + a (n - 2)

end

end A187890.P17666796304576565092

namespace A187890

/-- `a(n-1)-1+a(n-2)` -/
def P17666796304576565092.Spec : Prop :=
  ∀ n, P17666796304576565092.a n = A187890 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17666796304576565092.correct : P17666796304576565092.Spec := by
  intro n
  simp only [A187890, Nat.add_sub_cancel, A187890.P17666796304576565092.a, A187890.P3805988241375962523.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187890

/-! ## A187890.P15360450082730877470

`a(n-1)-(1-a(n-2))` with `a(0)=0, a(1)=4`
-/

namespace A187890.P15360450082730877470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A187890.P15360450082730877470

namespace A187890

/-- `a(n-1)-(1-a(n-2))` -/
def P15360450082730877470.Spec : Prop :=
  ∀ n, P15360450082730877470.a n = A187890 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15360450082730877470.correct : P15360450082730877470.Spec := by
  intro n
  simp only [A187890, Nat.add_sub_cancel, A187890.P15360450082730877470.a, A187890.P3805988241375962523.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187890

/-! ## A187890.P11976009373962187440

`A001588(n)-A152163(n)`
-/

namespace A187890.P11976009373962187440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n - A152163 n

end

end A187890.P11976009373962187440

namespace A187890

/-- `A001588(n)-A152163(n)` -/
def P11976009373962187440.Spec : Prop :=
  ∀ n, P11976009373962187440.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11976009373962187440.correct : P11976009373962187440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P11976009373962187440.a, A187890.P3805988241375962523.a] [A001588, A001588.P17789746109592414280.a, A152163, A152163.P15912959983015136417.a]

end A187890

/-! ## A187890.P5771137064506877851

`A001588(n)+Δ[Δ[A000045(n)]]`
-/

namespace A187890.P5771137064506877851
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + (f1 (n + 1) - f1 n)

end

end A187890.P5771137064506877851

namespace A187890

/-- `A001588(n)+Δ[Δ[A000045(n)]]` -/
def P5771137064506877851.Spec : Prop :=
  ∀ n, P5771137064506877851.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5771137064506877851.correct : P5771137064506877851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P5771137064506877851.f2, A187890.P5771137064506877851.f1, A187890.P5771137064506877851.a, A187890.P3805988241375962523.a] [A000045, A000045.P11838749114346432762.a, A001588, A001588.P17789746109592414280.a]

end A187890

/-! ## A187890.P396787946137376780

`A001611(n+1)+Δ[A118658(n)]`
-/

namespace A187890.P396787946137376780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 1) + (f1 (n + 1) - f1 n)

end

end A187890.P396787946137376780

namespace A187890

/-- `A001611(n+1)+Δ[A118658(n)]` -/
def P396787946137376780.Spec : Prop :=
  ∀ n, P396787946137376780.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P396787946137376780.correct : P396787946137376780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P396787946137376780.f1, A187890.P396787946137376780.a, A187890.P3805988241375962523.a] [A001611, A001611.P16593652898942925329.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P9325332073382848320

`A001588(n)+A001588(n)-A001611(n+1)`
-/

namespace A187890.P9325332073382848320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + (A001588 n - A001611 (n + 1))

end

end A187890.P9325332073382848320

namespace A187890

/-- `A001588(n)+A001588(n)-A001611(n+1)` -/
def P9325332073382848320.Spec : Prop :=
  ∀ n, P9325332073382848320.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9325332073382848320.correct : P9325332073382848320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P9325332073382848320.a, A187890.P3805988241375962523.a] [A001588, A001588.P17789746109592414280.a, A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P14118710596567889568

`A006355(n+1)+A006355(n+1)-A000071(n+1)`
-/

namespace A187890.P14118710596567889568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) + (A006355 (n + 1) - A000071 (n + 1))

end

end A187890.P14118710596567889568

namespace A187890

/-- `A006355(n+1)+A006355(n+1)-A000071(n+1)` -/
def P14118710596567889568.Spec : Prop :=
  ∀ n, P14118710596567889568.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14118710596567889568.correct : P14118710596567889568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P14118710596567889568.a, A187890.P3805988241375962523.a] [A000071, A000071.P17543778731970887199.a, A006355, A006355.P1385237304681338080.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P7766781443143670015

`A118658(n+1)+A118658(n+1)-A000071(n+1)`
-/

namespace A187890.P7766781443143670015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (n + 1) + (A118658 (n + 1) - A000071 (n + 1))

end

end A187890.P7766781443143670015

namespace A187890

/-- `A118658(n+1)+A118658(n+1)-A000071(n+1)` -/
def P7766781443143670015.Spec : Prop :=
  ∀ n, P7766781443143670015.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7766781443143670015.correct : P7766781443143670015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P7766781443143670015.a, A187890.P3805988241375962523.a] [A000071, A000071.P17543778731970887199.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P12086852115763911872

`A187891(n)-A000045(n)`
-/

namespace A187890.P12086852115763911872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n - A000045 n

end

end A187890.P12086852115763911872

namespace A187890

/-- `A187891(n)-A000045(n)` -/
def P12086852115763911872.Spec : Prop :=
  ∀ n, P12086852115763911872.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12086852115763911872.correct : P12086852115763911872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P12086852115763911872.a, A187890.P3805988241375962523.a] [A000045, A000045.P11838749114346432762.a, A187891, A187891.P13631464360419839394.a]

end A187890

/-! ## A187890.P10898175322660300424

`A187893(n)-A212804(n)`
-/

namespace A187890.P10898175322660300424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - A212804 n

end

end A187890.P10898175322660300424

namespace A187890

/-- `A187893(n)-A212804(n)` -/
def P10898175322660300424.Spec : Prop :=
  ∀ n, P10898175322660300424.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10898175322660300424.correct : P10898175322660300424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P10898175322660300424.a, A187890.P3805988241375962523.a] [A187893, A187893.P11336405958645449488.a, A212804, A212804.P11720252403142705008.a]

end A187890

/-! ## A187890.P6731007811095791038

`A001611(n)+Δ[A000032(n)]`
-/

namespace A187890.P6731007811095791038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + (f1 (n + 1) - f1 n)

end

end A187890.P6731007811095791038

namespace A187890

/-- `A001611(n)+Δ[A000032(n)]` -/
def P6731007811095791038.Spec : Prop :=
  ∀ n, P6731007811095791038.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6731007811095791038.correct : P6731007811095791038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P6731007811095791038.f1, A187890.P6731007811095791038.a, A187890.P3805988241375962523.a] [A000032, A000032.P8352177345629330861.a, A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P13717127782354319011

`A001611(n)+Δ[A000211(n)]`
-/

namespace A187890.P13717127782354319011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + (f1 (n + 1) - f1 n)

end

end A187890.P13717127782354319011

namespace A187890

/-- `A001611(n)+Δ[A000211(n)]` -/
def P13717127782354319011.Spec : Prop :=
  ∀ n, P13717127782354319011.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13717127782354319011.correct : P13717127782354319011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P13717127782354319011.f1, A187890.P13717127782354319011.a, A187890.P3805988241375962523.a] [A000211, A000211.P1894842817277107205.a, A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P17325078838603586380

`A001611(n)+Δ[A001612(n)]`
-/

namespace A187890.P17325078838603586380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + (f1 (n + 1) - f1 n)

end

end A187890.P17325078838603586380

namespace A187890

/-- `A001611(n)+Δ[A001612(n)]` -/
def P17325078838603586380.Spec : Prop :=
  ∀ n, P17325078838603586380.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17325078838603586380.correct : P17325078838603586380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P17325078838603586380.f1, A187890.P17325078838603586380.a, A187890.P3805988241375962523.a] [A001611, A001611.P16593652898942925329.a, A001612, A001612.P7920110830441227794.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P2130828173099421199

`A187893(n)-Δ[A000045(n)]`
-/

namespace A187890.P2130828173099421199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - (f1 (n + 1) - f1 n)

end

end A187890.P2130828173099421199

namespace A187890

/-- `A187893(n)-Δ[A000045(n)]` -/
def P2130828173099421199.Spec : Prop :=
  ∀ n, P2130828173099421199.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2130828173099421199.correct : P2130828173099421199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P2130828173099421199.f1, A187890.P2130828173099421199.a, A187890.P3805988241375962523.a] [A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A187890

/-! ## A187890.P46582638834509429

`A187893(n)+A152163(n+1)`
-/

namespace A187890.P46582638834509429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A152163 (n + 1)

end

end A187890.P46582638834509429

namespace A187890

/-- `A187893(n)+A152163(n+1)` -/
def P46582638834509429.Spec : Prop :=
  ∀ n, P46582638834509429.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P46582638834509429.correct : P46582638834509429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P46582638834509429.a, A187890.P3805988241375962523.a] [A152163, A152163.P15912959983015136417.a, A187893, A187893.P11336405958645449488.a]

end A187890

/-! ## A187890.P17768773582748445495

`A022087(n)-A000071(n+1)`
-/

namespace A187890.P17768773582748445495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n - A000071 (n + 1)

end

end A187890.P17768773582748445495

namespace A187890

/-- `A022087(n)-A000071(n+1)` -/
def P17768773582748445495.Spec : Prop :=
  ∀ n, P17768773582748445495.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17768773582748445495.correct : P17768773582748445495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P17768773582748445495.a, A187890.P3805988241375962523.a] [A000071, A000071.P17543778731970887199.a, A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-! ## A187890.P11325054808661904911

`A001612(n+1)-A118658(n)`
-/

namespace A187890.P11325054808661904911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 (n + 1) - A118658 n

end

end A187890.P11325054808661904911

namespace A187890

/-- `A001612(n+1)-A118658(n)` -/
def P11325054808661904911.Spec : Prop :=
  ∀ n, P11325054808661904911.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11325054808661904911.correct : P11325054808661904911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P11325054808661904911.a, A187890.P3805988241375962523.a] [A001612, A001612.P7920110830441227794.a, A118658, A118658.P8652943087803871292.a]

end A187890

/-! ## A187890.P18434867768439343289

`A187891(n)+1-A001611(n)`
-/

namespace A187890.P18434867768439343289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + (1 - A001611 n)

end

end A187890.P18434867768439343289

namespace A187890

/-- `A187891(n)+1-A001611(n)` -/
def P18434867768439343289.Spec : Prop :=
  ∀ n, P18434867768439343289.a n = A187890 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18434867768439343289.correct : P18434867768439343289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187890] [A187890.P18434867768439343289.a, A187890.P3805988241375962523.a] [A001611, A001611.P16593652898942925329.a, A187891, A187891.P13631464360419839394.a, A000045, A000045.P11838749114346432762.a]

end A187890

/-!
# A187891: a(0)=0, a(1)=5, a(n)=a(n-1)+a(n-2)-1.

The programs for A187891, the canonical program `A187891.P13631464360419839394` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187891 has offset 0).

The definition of A187891 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-1` (program `A187891.P13631464360419839394`, by `A187891.P13631464360419839394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187891.P13631464360419839394

`a(n-1)+a(n-2)-1` with `a(0)=0, a(1)=5`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187891

/-- `a(n-1)+a(n-2)-1` -/
def P13631464360419839394.Spec : Prop :=
  ∀ n, P13631464360419839394.a n = A187891 n

theorem P13631464360419839394.correct : P13631464360419839394.Spec := by
  intro n
  simp only [A187891]

end A187891

/-! ## A187891.P16471336767706822029

`ogf((5x-6x^2)/(1-2x+x^3))`
-/

namespace A187891.P16471336767706822029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -6] [1, -2, 0, 1] n

end

end A187891.P16471336767706822029

namespace A187891

/-- `ogf((5x-6x^2)/(1-2x+x^3))` -/
def P16471336767706822029.Spec : Prop :=
  ∀ n, P16471336767706822029.a n = A187891 n

/-- Found by the tactic `generating_function`. -/
theorem P16471336767706822029.correct : P16471336767706822029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187891, Nat.add_sub_cancel, A187891.P16471336767706822029.a, A187891.P13631464360419839394.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187891

/-! ## A187891.P13045074743752651805

`a(n-1)-1+a(n-2)` with `a(0)=0, a(1)=5`
-/

namespace A187891.P13045074743752651805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 1) - 1 + a (n - 2)

end

end A187891.P13045074743752651805

namespace A187891

/-- `a(n-1)-1+a(n-2)` -/
def P13045074743752651805.Spec : Prop :=
  ∀ n, P13045074743752651805.a n = A187891 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13045074743752651805.correct : P13045074743752651805.Spec := by
  intro n
  simp only [A187891, Nat.add_sub_cancel, A187891.P13045074743752651805.a, A187891.P13631464360419839394.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187891

/-! ## A187891.P16112077529156871668

`a(n-1)-(1-a(n-2))` with `a(0)=0, a(1)=5`
-/

namespace A187891.P16112077529156871668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A187891.P16112077529156871668

namespace A187891

/-- `a(n-1)-(1-a(n-2))` -/
def P16112077529156871668.Spec : Prop :=
  ∀ n, P16112077529156871668.a n = A187891 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16112077529156871668.correct : P16112077529156871668.Spec := by
  intro n
  simp only [A187891, Nat.add_sub_cancel, A187891.P16112077529156871668.a, A187891.P13631464360419839394.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187891

/-! ## A187891.P12611798580222244550

`A187892(n)-A000045(n)`
-/

namespace A187891.P12611798580222244550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187892 n - A000045 n

end

end A187891.P12611798580222244550

namespace A187891

/-- `A187892(n)-A000045(n)` -/
def P12611798580222244550.Spec : Prop :=
  ∀ n, P12611798580222244550.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12611798580222244550.correct : P12611798580222244550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P12611798580222244550.a, A187891.P13631464360419839394.a] [A000045, A000045.P11838749114346432762.a, A187892, A187892.P2790419022995706593.a]

end A187891

/-! ## A187891.P562648406573070333

`A187893(n)-A152163(n)`
-/

namespace A187891.P562648406573070333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - A152163 n

end

end A187891.P562648406573070333

namespace A187891

/-- `A187893(n)-A152163(n)` -/
def P562648406573070333.Spec : Prop :=
  ∀ n, P562648406573070333.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P562648406573070333.correct : P562648406573070333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P562648406573070333.a, A187891.P13631464360419839394.a] [A152163, A152163.P15912959983015136417.a, A187893, A187893.P11336405958645449488.a]

end A187891

/-! ## A187891.P16129646042583328651

`A001588(n)+Δ[A000032(n)]`
-/

namespace A187891.P16129646042583328651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + (f1 (n + 1) - f1 n)

end

end A187891.P16129646042583328651

namespace A187891

/-- `A001588(n)+Δ[A000032(n)]` -/
def P16129646042583328651.Spec : Prop :=
  ∀ n, P16129646042583328651.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16129646042583328651.correct : P16129646042583328651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P16129646042583328651.f1, A187891.P16129646042583328651.a, A187891.P13631464360419839394.a] [A000032, A000032.P8352177345629330861.a, A001588, A001588.P17789746109592414280.a]

end A187891

/-! ## A187891.P6395247343866259444

`A187893(n)+Δ[A212804(n)]`
-/

namespace A187891.P6395247343866259444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + (f1 (n + 1) - f1 n)

end

end A187891.P6395247343866259444

namespace A187891

/-- `A187893(n)+Δ[A212804(n)]` -/
def P6395247343866259444.Spec : Prop :=
  ∀ n, P6395247343866259444.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6395247343866259444.correct : P6395247343866259444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P6395247343866259444.f1, A187891.P6395247343866259444.a, A187891.P13631464360419839394.a] [A187893, A187893.P11336405958645449488.a, A212804, A212804.P11720252403142705008.a]

end A187891

/-! ## A187891.P3814473063905822759

`A187890(n+1)+A000045(n)`
-/

namespace A187891.P3814473063905822759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) + A000045 n

end

end A187891.P3814473063905822759

namespace A187891

/-- `A187890(n+1)+A000045(n)` -/
def P3814473063905822759.Spec : Prop :=
  ∀ n, P3814473063905822759.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3814473063905822759.correct : P3814473063905822759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P3814473063905822759.a, A187891.P13631464360419839394.a] [A000045, A000045.P11838749114346432762.a, A187890, A187890.P3805988241375962523.a]

end A187891

/-! ## A187891.P10478462585764725783

`A022087(n)+1-A212804(n)`
-/

namespace A187891.P10478462585764725783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n + (1 - A212804 n)

end

end A187891.P10478462585764725783

namespace A187891

/-- `A022087(n)+1-A212804(n)` -/
def P10478462585764725783.Spec : Prop :=
  ∀ n, P10478462585764725783.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10478462585764725783.correct : P10478462585764725783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P10478462585764725783.a, A187891.P13631464360419839394.a] [A022087, A022087.P15759272974687768527.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P9995293485365157615

`A187893(n)+Δ[Δ[A000045(n)]]`
-/

namespace A187891.P9995293485365157615
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + (f1 (n + 1) - f1 n)

end

end A187891.P9995293485365157615

namespace A187891

/-- `A187893(n)+Δ[Δ[A000045(n)]]` -/
def P9995293485365157615.Spec : Prop :=
  ∀ n, P9995293485365157615.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9995293485365157615.correct : P9995293485365157615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P9995293485365157615.f2, A187891.P9995293485365157615.f1, A187891.P9995293485365157615.a, A187891.P13631464360419839394.a] [A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A187891

/-! ## A187891.P5591037829047842100

`A001611(n+2)+Δ[A118658(n)]`
-/

namespace A187891.P5591037829047842100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 2) + (f1 (n + 1) - f1 n)

end

end A187891.P5591037829047842100

namespace A187891

/-- `A001611(n+2)+Δ[A118658(n)]` -/
def P5591037829047842100.Spec : Prop :=
  ∀ n, P5591037829047842100.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5591037829047842100.correct : P5591037829047842100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P5591037829047842100.f1, A187891.P5591037829047842100.a, A187891.P13631464360419839394.a] [A001611, A001611.P16593652898942925329.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P861037724500039645

`A187892(n)-Δ[A000071(n+1)]`
-/

namespace A187891.P861037724500039645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187892 n - (f1 (n + 1) - f1 n)

end

end A187891.P861037724500039645

namespace A187891

/-- `A187892(n)-Δ[A000071(n+1)]` -/
def P861037724500039645.Spec : Prop :=
  ∀ n, P861037724500039645.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P861037724500039645.correct : P861037724500039645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P861037724500039645.f1, A187891.P861037724500039645.a, A187891.P13631464360419839394.a] [A000071, A000071.P17543778731970887199.a, A187892, A187892.P2790419022995706593.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P3761825767603186376

`A187890(n+1)+Δ[A000071(n+1)]`
-/

namespace A187891.P3761825767603186376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) + (f1 (n + 1) - f1 n)

end

end A187891.P3761825767603186376

namespace A187891

/-- `A187890(n+1)+Δ[A000071(n+1)]` -/
def P3761825767603186376.Spec : Prop :=
  ∀ n, P3761825767603186376.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3761825767603186376.correct : P3761825767603186376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P3761825767603186376.f1, A187891.P3761825767603186376.a, A187891.P13631464360419839394.a] [A000071, A000071.P17543778731970887199.a, A187890, A187890.P3805988241375962523.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P18317853300069818293

`A000045(n)+A187893(n)-A212804(n)`
-/

namespace A187891.P18317853300069818293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A187893 n - A212804 n)

end

end A187891.P18317853300069818293

namespace A187891

/-- `A000045(n)+A187893(n)-A212804(n)` -/
def P18317853300069818293.Spec : Prop :=
  ∀ n, P18317853300069818293.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18317853300069818293.correct : P18317853300069818293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P18317853300069818293.a, A187891.P13631464360419839394.a] [A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a, A212804, A212804.P11720252403142705008.a]

end A187891

/-! ## A187891.P9522905733854784017

`A000045(n)+A022087(n)-A000071(n+1)`
-/

namespace A187891.P9522905733854784017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A022087 n - A000071 (n + 1))

end

end A187891.P9522905733854784017

namespace A187891

/-- `A000045(n)+A022087(n)-A000071(n+1)` -/
def P9522905733854784017.Spec : Prop :=
  ∀ n, P9522905733854784017.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9522905733854784017.correct : P9522905733854784017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P9522905733854784017.a, A187891.P13631464360419839394.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A022087, A022087.P15759272974687768527.a]

end A187891

/-! ## A187891.P6122132136499092893

`A065220(n)+A187893(n)-A210673(n+1)`
-/

namespace A187891.P6122132136499092893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 n + (A187893 n - A210673 (n + 1))

end

end A187891.P6122132136499092893

namespace A187891

/-- `A065220(n)+A187893(n)-A210673(n+1)` -/
def P6122132136499092893.Spec : Prop :=
  ∀ n, P6122132136499092893.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6122132136499092893.correct : P6122132136499092893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P6122132136499092893.a, A187891.P13631464360419839394.a] [A065220, A065220.P6653459094866898540.a, A187893, A187893.P11336405958645449488.a, A210673, A210673.P16713211653767744176.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P9406526784824353930

`A022086(n)+A022086(n)-A000071(n+2)`
-/

namespace A187891.P9406526784824353930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + (A022086 n - A000071 (n + 2))

end

end A187891.P9406526784824353930

namespace A187891

/-- `A022086(n)+A022086(n)-A000071(n+2)` -/
def P9406526784824353930.Spec : Prop :=
  ∀ n, P9406526784824353930.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9406526784824353930.correct : P9406526784824353930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P9406526784824353930.a, A187891.P13631464360419839394.a] [A000071, A000071.P17543778731970887199.a, A022086, A022086.P12032342305681498850.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A187891

/-! ## A187891.P1554154672405788556

`A000045(n)+A000045(n)+Δ[A000032(n)]+1`
-/

namespace A187891.P1554154672405788556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000045 n + (f1 (n + 1) - f1 n + 1))

end

end A187891.P1554154672405788556

namespace A187891

/-- `A000045(n)+A000045(n)+Δ[A000032(n)]+1` -/
def P1554154672405788556.Spec : Prop :=
  ∀ n, P1554154672405788556.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1554154672405788556.correct : P1554154672405788556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P1554154672405788556.f1, A187891.P1554154672405788556.a, A187891.P13631464360419839394.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-! ## A187891.P15077237767523297891

`A000071(n+1)+A187892(n)-A000071(n+2)`
-/

namespace A187891.P15077237767523297891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A187892 n - A000071 (n + 2))

end

end A187891.P15077237767523297891

namespace A187891

/-- `A000071(n+1)+A187892(n)-A000071(n+2)` -/
def P15077237767523297891.Spec : Prop :=
  ∀ n, P15077237767523297891.a n = A187891 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15077237767523297891.correct : P15077237767523297891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187891] [A187891.P15077237767523297891.a, A187891.P13631464360419839394.a] [A000071, A000071.P17543778731970887199.a, A187892, A187892.P2790419022995706593.a, A000045, A000045.P11838749114346432762.a]

end A187891

/-!
# A187892: a(0)=0, a(1)=6, a(n)=a(n-1)+a(n-2)-1.

The programs for A187892, the canonical program `A187892.P2790419022995706593` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187892 has offset 0).

The definition of A187892 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-1` (program `A187892.P2790419022995706593`, by `A187892.P2790419022995706593.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187892.P2790419022995706593

`a(n-1)+a(n-2)-1` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187892

/-- `a(n-1)+a(n-2)-1` -/
def P2790419022995706593.Spec : Prop :=
  ∀ n, P2790419022995706593.a n = A187892 n

theorem P2790419022995706593.correct : P2790419022995706593.Spec := by
  intro n
  simp only [A187892]

end A187892

/-! ## A187892.P4200487736916594761

`ogf((6x-7x^2)/(1-2x+x^3))`
-/

namespace A187892.P4200487736916594761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, -7] [1, -2, 0, 1] n

end

end A187892.P4200487736916594761

namespace A187892

/-- `ogf((6x-7x^2)/(1-2x+x^3))` -/
def P4200487736916594761.Spec : Prop :=
  ∀ n, P4200487736916594761.a n = A187892 n

/-- Found by the tactic `generating_function`. -/
theorem P4200487736916594761.correct : P4200487736916594761.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187892, Nat.add_sub_cancel, A187892.P4200487736916594761.a, A187892.P2790419022995706593.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187892

/-! ## A187892.P17236402998919495310

`a(n-1)-1+a(n-2)` with `a(0)=0, a(1)=6`
-/

namespace A187892.P17236402998919495310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 6] fun n a =>
  a (n - 1) - 1 + a (n - 2)

end

end A187892.P17236402998919495310

namespace A187892

/-- `a(n-1)-1+a(n-2)` -/
def P17236402998919495310.Spec : Prop :=
  ∀ n, P17236402998919495310.a n = A187892 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17236402998919495310.correct : P17236402998919495310.Spec := by
  intro n
  simp only [A187892, Nat.add_sub_cancel, A187892.P17236402998919495310.a, A187892.P2790419022995706593.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187892

/-! ## A187892.P5143654603211739824

`a(n-1)-(1-a(n-2))` with `a(0)=0, a(1)=6`
-/

namespace A187892.P5143654603211739824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 6] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A187892.P5143654603211739824

namespace A187892

/-- `a(n-1)-(1-a(n-2))` -/
def P5143654603211739824.Spec : Prop :=
  ∀ n, P5143654603211739824.a n = A187892 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5143654603211739824.correct : P5143654603211739824.Spec := by
  intro n
  simp only [A187892, Nat.add_sub_cancel, A187892.P5143654603211739824.a, A187892.P2790419022995706593.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187892

/-! ## A187892.P7733550618193599760

`A187891(n)+A000045(n)`
-/

namespace A187892.P7733550618193599760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + A000045 n

end

end A187892.P7733550618193599760

namespace A187892

/-- `A187891(n)+A000045(n)` -/
def P7733550618193599760.Spec : Prop :=
  ∀ n, P7733550618193599760.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7733550618193599760.correct : P7733550618193599760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P7733550618193599760.a, A187892.P2790419022995706593.a] [A000045, A000045.P11838749114346432762.a, A187891, A187891.P13631464360419839394.a]

end A187892

/-! ## A187892.P17054476313841474644

`A187893(n)+Δ[A000032(n)]`
-/

namespace A187892.P17054476313841474644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + (f1 (n + 1) - f1 n)

end

end A187892.P17054476313841474644

namespace A187892

/-- `A187893(n)+Δ[A000032(n)]` -/
def P17054476313841474644.Spec : Prop :=
  ∀ n, P17054476313841474644.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17054476313841474644.correct : P17054476313841474644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P17054476313841474644.f1, A187892.P17054476313841474644.a, A187892.P2790419022995706593.a] [A000032, A000032.P8352177345629330861.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P13247805983880071583

`A187893(n)+Δ[A001612(n)]`
-/

namespace A187892.P13247805983880071583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + (f1 (n + 1) - f1 n)

end

end A187892.P13247805983880071583

namespace A187892

/-- `A187893(n)+Δ[A001612(n)]` -/
def P13247805983880071583.Spec : Prop :=
  ∀ n, P13247805983880071583.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13247805983880071583.correct : P13247805983880071583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P13247805983880071583.f1, A187892.P13247805983880071583.a, A187892.P2790419022995706593.a] [A001612, A001612.P7920110830441227794.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P13774345786426494755

`A001611(n)+A187891(n)-1`
-/

namespace A187892.P13774345786426494755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + (A187891 n - 1)

end

end A187892.P13774345786426494755

namespace A187892

/-- `A001611(n)+A187891(n)-1` -/
def P13774345786426494755.Spec : Prop :=
  ∀ n, P13774345786426494755.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13774345786426494755.correct : P13774345786426494755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P13774345786426494755.a, A187892.P2790419022995706593.a] [A001611, A001611.P16593652898942925329.a, A187891, A187891.P13631464360419839394.a, A000045, A000045.P11838749114346432762.a]

end A187892

/-! ## A187892.P9274499036085196446

`Δ[A000032(n)]+A022086(n)+1`
-/

namespace A187892.P9274499036085196446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A022086 n + 1)

end

end A187892.P9274499036085196446

namespace A187892

/-- `Δ[A000032(n)]+A022086(n)+1` -/
def P9274499036085196446.Spec : Prop :=
  ∀ n, P9274499036085196446.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9274499036085196446.correct : P9274499036085196446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P9274499036085196446.f1, A187892.P9274499036085196446.a, A187892.P2790419022995706593.a] [A000032, A000032.P8352177345629330861.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P16583701386712537656

`A001612(n+1)+Δ[A118658(n)]`
-/

namespace A187892.P16583701386712537656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 (n + 1) + (f1 (n + 1) - f1 n)

end

end A187892.P16583701386712537656

namespace A187892

/-- `A001612(n+1)+Δ[A118658(n)]` -/
def P16583701386712537656.Spec : Prop :=
  ∀ n, P16583701386712537656.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16583701386712537656.correct : P16583701386712537656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P16583701386712537656.f1, A187892.P16583701386712537656.a, A187892.P2790419022995706593.a] [A001612, A001612.P7920110830441227794.a, A118658, A118658.P8652943087803871292.a]

end A187892

/-! ## A187892.P12724991970844679799

`A187891(n)+Δ[A000071(n+1)]`
-/

namespace A187892.P12724991970844679799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + (f1 (n + 1) - f1 n)

end

end A187892.P12724991970844679799

namespace A187892

/-- `A187891(n)+Δ[A000071(n+1)]` -/
def P12724991970844679799.Spec : Prop :=
  ∀ n, P12724991970844679799.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12724991970844679799.correct : P12724991970844679799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P12724991970844679799.f1, A187892.P12724991970844679799.a, A187892.P2790419022995706593.a] [A000071, A000071.P17543778731970887199.a, A187891, A187891.P13631464360419839394.a, A000045, A000045.P11838749114346432762.a]

end A187892

/-! ## A187892.P8695490106702949808

`A187890(n+1)+A006355(n+1)`
-/

namespace A187892.P8695490106702949808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) + A006355 (n + 1)

end

end A187892.P8695490106702949808

namespace A187892

/-- `A187890(n+1)+A006355(n+1)` -/
def P8695490106702949808.Spec : Prop :=
  ∀ n, P8695490106702949808.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8695490106702949808.correct : P8695490106702949808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P8695490106702949808.a, A187892.P2790419022995706593.a] [A006355, A006355.P1385237304681338080.a, A187890, A187890.P3805988241375962523.a]

end A187892

/-! ## A187892.P3419184658591017653

`A187890(n+1)+2*A000045(n)`
-/

namespace A187892.P3419184658591017653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) + 2 * A000045 n

end

end A187892.P3419184658591017653

namespace A187892

/-- `A187890(n+1)+2*A000045(n)` -/
def P3419184658591017653.Spec : Prop :=
  ∀ n, P3419184658591017653.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3419184658591017653.correct : P3419184658591017653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P3419184658591017653.a, A187892.P2790419022995706593.a] [A000045, A000045.P11838749114346432762.a, A187890, A187890.P3805988241375962523.a]

end A187892

/-! ## A187892.P7580455328154851604

`A022087(n)+A022087(n)-A001610(n)`
-/

namespace A187892.P7580455328154851604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022087 n + (A022087 n - A001610 n)

end

end A187892.P7580455328154851604

namespace A187892

/-- `A022087(n)+A022087(n)-A001610(n)` -/
def P7580455328154851604.Spec : Prop :=
  ∀ n, P7580455328154851604.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7580455328154851604.correct : P7580455328154851604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P7580455328154851604.a, A187892.P2790419022995706593.a] [A001610, A001610.P768124038299274592.a, A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A187892

/-! ## A187892.P3432614955117930670

`A022086(n)+A022086(n)-A000071(n+1)`
-/

namespace A187892.P3432614955117930670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + (A022086 n - A000071 (n + 1))

end

end A187892.P3432614955117930670

namespace A187892

/-- `A022086(n)+A022086(n)-A000071(n+1)` -/
def P3432614955117930670.Spec : Prop :=
  ∀ n, P3432614955117930670.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3432614955117930670.correct : P3432614955117930670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P3432614955117930670.a, A187892.P2790419022995706593.a] [A000071, A000071.P17543778731970887199.a, A022086, A022086.P12032342305681498850.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P9903873911255828260

`A001612(n+1)+A187893(n)-A001612(n)`
-/

namespace A187892.P9903873911255828260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 (n + 1) + (A187893 n - A001612 n)

end

end A187892.P9903873911255828260

namespace A187892

/-- `A001612(n+1)+A187893(n)-A001612(n)` -/
def P9903873911255828260.Spec : Prop :=
  ∀ n, P9903873911255828260.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9903873911255828260.correct : P9903873911255828260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P9903873911255828260.a, A187892.P2790419022995706593.a] [A001612, A001612.P7920110830441227794.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P241167469455238290

`A022086(n)+A187893(n)-A000045(n+1)`
-/

namespace A187892.P241167469455238290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + (A187893 n - A000045 (n + 1))

end

end A187892.P241167469455238290

namespace A187892

/-- `A022086(n)+A187893(n)-A000045(n+1)` -/
def P241167469455238290.Spec : Prop :=
  ∀ n, P241167469455238290.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P241167469455238290.correct : P241167469455238290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P241167469455238290.a, A187892.P2790419022995706593.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A187892

/-! ## A187892.P7029100987436179943

`A187890(n+1)+A187893(n)-A001611(n)`
-/

namespace A187892.P7029100987436179943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) + (A187893 n - A001611 n)

end

end A187892.P7029100987436179943

namespace A187892

/-- `A187890(n+1)+A187893(n)-A001611(n)` -/
def P7029100987436179943.Spec : Prop :=
  ∀ n, P7029100987436179943.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7029100987436179943.correct : P7029100987436179943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P7029100987436179943.a, A187892.P2790419022995706593.a] [A001611, A001611.P16593652898942925329.a, A187890, A187890.P3805988241375962523.a, A187893, A187893.P11336405958645449488.a, A000045, A000045.P11838749114346432762.a]

end A187892

/-! ## A187892.P4557743222997505735

`A187893(n)+A187893(n)-A001611(n+1)`
-/

namespace A187892.P4557743222997505735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + (A187893 n - A001611 (n + 1))

end

end A187892.P4557743222997505735

namespace A187892

/-- `A187893(n)+A187893(n)-A001611(n+1)` -/
def P4557743222997505735.Spec : Prop :=
  ∀ n, P4557743222997505735.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4557743222997505735.correct : P4557743222997505735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P4557743222997505735.a, A187892.P2790419022995706593.a] [A001611, A001611.P16593652898942925329.a, A187893, A187893.P11336405958645449488.a, A000045, A000045.P11838749114346432762.a]

end A187892

/-! ## A187892.P5111769260838136786

`A187891(n)+A187891(n)-A187890(n+1)`
-/

namespace A187892.P5111769260838136786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187891 n + (A187891 n - A187890 (n + 1))

end

end A187892.P5111769260838136786

namespace A187892

/-- `A187891(n)+A187891(n)-A187890(n+1)` -/
def P5111769260838136786.Spec : Prop :=
  ∀ n, P5111769260838136786.a n = A187892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5111769260838136786.correct : P5111769260838136786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187892] [A187892.P5111769260838136786.a, A187892.P2790419022995706593.a] [A187890, A187890.P3805988241375962523.a, A187891, A187891.P13631464360419839394.a]

end A187892

/-!
# A187893: a(0)=1, a(1)=4, a(n) = a(n-1) + a(n-2) - 1.

The programs for A187893, the canonical program `A187893.P11336405958645449488` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187893 has offset 0).

The definition of A187893 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-1` (program `A187893.P11336405958645449488`, by `A187893.P11336405958645449488.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A187893.P11336405958645449488

`a(n-1)+a(n-2)-1` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187893

/-- `a(n-1)+a(n-2)-1` -/
def P11336405958645449488.Spec : Prop :=
  ∀ n, P11336405958645449488.a n = A187893 n

theorem P11336405958645449488.correct : P11336405958645449488.Spec := by
  intro n
  simp only [A187893]

end A187893

/-! ## A187893.P11196776509374690341

`1+3*A000045(n)`
-/

namespace A187893.P11196776509374690341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 3 * A000045 n

end

end A187893.P11196776509374690341

namespace A187893

/-- `1+3*A000045(n)` -/
def P11196776509374690341.Spec : Prop :=
  ∀ n, P11196776509374690341.a n = A187893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11196776509374690341.correct : P11196776509374690341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P11196776509374690341.a, A187893.P11336405958645449488.a] [A000045, A000045.P11838749114346432762.a]

end A187893

/-! ## A187893.P17223266782516390353

`ogf((1+2x-4x^2)/(1-2x+x^3))`
-/

namespace A187893.P17223266782516390353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -4] [1, -2, 0, 1] n

end

end A187893.P17223266782516390353

namespace A187893

/-- `ogf((1+2x-4x^2)/(1-2x+x^3))` -/
def P17223266782516390353.Spec : Prop :=
  ∀ n, P17223266782516390353.a n = A187893 n

/-- Found by the tactic `generating_function`. -/
theorem P17223266782516390353.correct : P17223266782516390353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187893, Nat.add_sub_cancel, A187893.P17223266782516390353.a, A187893.P11336405958645449488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187893

/-! ## A187893.P590570571647631689

`3*round(ϕ^n/sqrt(5))+1`
-/

namespace A187893.P590570571647631689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) + 1

end

end A187893.P590570571647631689

namespace A187893

/-- `3*round(ϕ^n/sqrt(5))+1` -/
def P590570571647631689.Spec : Prop :=
  ∀ n, P590570571647631689.a n = A187893 n

end A187893

/-! ## A187893.P2366593308557713056

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=4, a(2)=4`
-/

namespace A187893.P2366593308557713056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 4] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A187893.P2366593308557713056

namespace A187893

/-- `2*a(n-1)-a(n-3)` -/
def P2366593308557713056.Spec : Prop :=
  ∀ n, P2366593308557713056.a n = A187893 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2366593308557713056.correct : P2366593308557713056.Spec := by
  sequence_tactic Tactics.keepers_merged [A187893] [A187893.P2366593308557713056.a, A187893.P11336405958645449488.a] []

end A187893

/-! ## A187893.P17903595044355671817

`abs(a(n-1)-(1-a(n-2)))` with `a(0)=1, a(1)=4`
-/

namespace A187893.P17903595044355671817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  |a (n - 1) - (1 - a (n - 2))|

end

end A187893.P17903595044355671817

namespace A187893

/-- `abs(a(n-1)-(1-a(n-2)))` -/
def P17903595044355671817.Spec : Prop :=
  ∀ n, P17903595044355671817.a n = A187893 n

end A187893

/-! ## A187893.P5748477545280923481

`floor(a(n-1)-(1-a(n-2)))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A187893.P5748477545280923481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A187893.P5748477545280923481

namespace A187893

/-- `floor(a(n-1)-(1-a(n-2)))` -/
def P5748477545280923481.Spec : Prop :=
  ∀ n, P5748477545280923481.a n = A187893 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5748477545280923481.correct : P5748477545280923481.Spec := by
  intro n
  simp only [A187893, Nat.add_sub_cancel, A187893.P5748477545280923481.a, A187893.P11336405958645449488.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A187893

/-! ## A187893.P2911271706683660712

`a(n-1)-(1-a(n-2))%a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A187893.P2911271706683660712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - Int.tmod (1 - a (n - 2)) (a (n - 1))

end

end A187893.P2911271706683660712

namespace A187893

/-- `a(n-1)-(1-a(n-2))%a(n-1)` -/
def P2911271706683660712.Spec : Prop :=
  ∀ n, P2911271706683660712.a n = A187893 n

end A187893

/-! ## A187893.P6282086261662145370

`a(n-1)-(1-a(n-2))/gcd(3, a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A187893.P6282086261662145370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - (1 - a (n - 2)) / (Int.gcd 3 (SequenceMachineLib.roundAway (a (n - 1))) : ℚ)

end

end A187893.P6282086261662145370

namespace A187893

/-- `a(n-1)-(1-a(n-2))/gcd(3, a(n-1))` -/
def P6282086261662145370.Spec : Prop :=
  ∀ n, P6282086261662145370.a n = (A187893 n : ℚ)

end A187893

/-! ## A187893.P274331830238323757

`(A022089(n)+2)/2`
-/

namespace A187893.P274331830238323757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022089 n + 2 : ℚ) / 2

end

end A187893.P274331830238323757

namespace A187893

/-- `(A022089(n)+2)/2` -/
def P274331830238323757.Spec : Prop :=
  ∀ n, P274331830238323757.a n = (A187893 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P274331830238323757.correct : P274331830238323757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P274331830238323757.a, A187893.P11336405958645449488.a] [A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A187893

/-! ## A187893.P15024940741140237825

`abs(A000071(n+1)-A000285(n))`
-/

namespace A187893.P15024940741140237825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000071 (n + 1) - A000285 n|

end

end A187893.P15024940741140237825

namespace A187893

/-- `abs(A000071(n+1)-A000285(n))` -/
def P15024940741140237825.Spec : Prop :=
  ∀ n, P15024940741140237825.a n = A187893 n

end A187893

/-! ## A187893.P13616509008511119437

`Δ[A111314(n)+n]`
-/

namespace A187893.P13616509008511119437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187893.P13616509008511119437

namespace A187893

/-- `Δ[A111314(n)+n]` -/
def P13616509008511119437.Spec : Prop :=
  ∀ n, P13616509008511119437.a n = A187893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13616509008511119437.correct : P13616509008511119437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P13616509008511119437.f1, A187893.P13616509008511119437.a, A187893.P11336405958645449488.a] [A111314, A111314.P12517068158908780936.a]

end A187893

/-! ## A187893.P3742642567231824382

`Δ[A022086(n+1)+n]`
-/

namespace A187893.P3742642567231824382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187893.P3742642567231824382

namespace A187893

/-- `Δ[A022086(n+1)+n]` -/
def P3742642567231824382.Spec : Prop :=
  ∀ n, P3742642567231824382.a n = A187893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3742642567231824382.correct : P3742642567231824382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P3742642567231824382.f1, A187893.P3742642567231824382.a, A187893.P11336405958645449488.a] [A022086, A022086.P12032342305681498850.a]

end A187893

/-! ## A187893.P6464952150547627631

`Δ[A097135(n+1)+n]`
-/

namespace A187893.P6464952150547627631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187893.P6464952150547627631

namespace A187893

/-- `Δ[A097135(n+1)+n]` -/
def P6464952150547627631.Spec : Prop :=
  ∀ n, P6464952150547627631.a n = A187893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6464952150547627631.correct : P6464952150547627631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P6464952150547627631.f1, A187893.P6464952150547627631.a, A187893.P11336405958645449488.a] [A097135, A097135.P5878186799918296249.a]

end A187893

/-! ## A187893.P11390134928777959082

`Δ[A192967(n)+Δ[n²]]`
-/

namespace A187893.P11390134928777959082
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192967 n + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A187893.P11390134928777959082

namespace A187893

/-- `Δ[A192967(n)+Δ[n²]]` -/
def P11390134928777959082.Spec : Prop :=
  ∀ n, P11390134928777959082.a n = A187893 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11390134928777959082.correct : P11390134928777959082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187893] [A187893.P11390134928777959082.f2, A187893.P11390134928777959082.f1, A187893.P11390134928777959082.a, A187893.P11336405958645449488.a] [A192967, A192967.P321848668491388483.a]

end A187893

/-! ## A187893.P11355857121377205384

`A022136(n)%A020732(n)`
-/

namespace A187893.P11355857121377205384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022136 n) (A020732 n)

end

end A187893.P11355857121377205384

namespace A187893

/-- `A022136(n)%A020732(n)` -/
def P11355857121377205384.Spec : Prop :=
  ∀ n, P11355857121377205384.a n = A187893 n

end A187893

/-! ## A187893.P14850365179658044923

`A022131(n)%A022406(n)`
-/

namespace A187893.P14850365179658044923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022131 n) (A022406 n)

end

end A187893.P14850365179658044923

namespace A187893

/-- `A022131(n)%A022406(n)` -/
def P14850365179658044923.Spec : Prop :=
  ∀ n, P14850365179658044923.a n = A187893 n

end A187893

/-! ## A187893.P10730021284852397941

`A022132(n)%A022408(n)`
-/

namespace A187893.P10730021284852397941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022132 n) (A022408 n)

end

end A187893.P10730021284852397941

namespace A187893

/-- `A022132(n)%A022408(n)` -/
def P10730021284852397941.Spec : Prop :=
  ∀ n, P10730021284852397941.a n = A187893 n

end A187893

/-! ## A187893.P18330868045823167545

`A022133(n)%A022410(n)`
-/

namespace A187893.P18330868045823167545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022133 n) (A022410 n)

end

end A187893.P18330868045823167545

namespace A187893

/-- `A022133(n)%A022410(n)` -/
def P18330868045823167545.Spec : Prop :=
  ∀ n, P18330868045823167545.a n = A187893 n

end A187893

/-! ## A187893.P5411426588458550212

`A022383(n)%A022409(n)`
-/

namespace A187893.P5411426588458550212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022383 n) (A022409 n)

end

end A187893.P5411426588458550212

namespace A187893

/-- `A022383(n)%A022409(n)` -/
def P5411426588458550212.Spec : Prop :=
  ∀ n, P5411426588458550212.a n = A187893 n

end A187893

/-!
# A187894: Numerators of expansion of sqrt(F-1) where F is the g.f. for A000957.

The programs for A187894, there is no canonical definition to state claims against.
-/

/-! ## A187894.P8909199001379492314

`∑[and(A023434(n!), A182737(n))]`
-/

namespace A187894.P8909199001379492314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023434 (Nat.factorial n)) (A182737 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187894.P8909199001379492314

/-! ## A187894.P11904339224372048648

`A139441(a(n-1))+n` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A187894.P11904339224372048648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  A139441 (a (n - 1)).toNat + (n : ℤ)

end

end A187894.P11904339224372048648

/-!
# A187895: Rank transform of the sequence A115384; complement of A187896.

The programs for A187895, there is no canonical definition to state claims against.
-/

/-! ## A187895.P11961518851192571144

`comp[A187896(n+1)-1]+1`
-/

namespace A187895.P11961518851192571144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187896 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187895.P11961518851192571144

/-! ## A187895.P4352729666892310164

`comp[A187896(A159481(n))%A143839(n+1)]`
-/

namespace A187895.P4352729666892310164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A187896 (A159481 n).toNat) (A143839 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187895.P4352729666892310164

/-! ## A187895.P14343510272154215448

`A065033(A187896(n+1)-(n+2))`
-/

namespace A187895.P14343510272154215448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A187896 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187895.P14343510272154215448

/-! ## A187895.P13643763110213738363

`A110654(A187896(n+1)-(n+2))`
-/

namespace A187895.P13643763110213738363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A187896 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187895.P13643763110213738363

/-! ## A187895.P4312954569986768924

`A115384(A187896(n+1)-(n+2))`
-/

namespace A187895.P4312954569986768924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 (A187896 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187895.P4312954569986768924

/-! ## A187895.P4406696278308724501

`A004526(A187896(n+1)-(n+1))`
-/

namespace A187895.P4406696278308724501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A187896 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187895.P4406696278308724501

/-! ## A187895.P12631995127360115462

`A123108(A187896(n+1)-(n+1))`
-/

namespace A187895.P12631995127360115462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A187896 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187895.P12631995127360115462

/-!
# A187896: Complement of A187895.

The programs for A187896, there is no canonical definition to state claims against.
-/

/-! ## A187896.P6726192745946269031

`A000069(A187895(n+1)+1)+1+n`
-/

namespace A187896.P6726192745946269031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A187895 (n + 1) + 1).toNat + 1 + (n : ℤ)

end

end A187896.P6726192745946269031

/-! ## A187896.P532262861771053825

`eq[char[A187895(n+1)], A000007(n)]`
-/

namespace A187896.P532262861771053825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187895 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187896.P532262861771053825

/-! ## A187896.P2685059634978606311

`A159481(4*A187895(n+1))+1+n`
-/

namespace A187896.P2685059634978606311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159481 (4 * A187895 (n + 1)).toNat + 1 + (n : ℤ)

end

end A187896.P2685059634978606311

/-! ## A187896.P16916675350137246497

`eq[char[A187895(n+1)], A151933(n)]`
-/

namespace A187896.P16916675350137246497
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187895 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187896.P16916675350137246497

/-! ## A187896.P8415368045808677930

`∑[A082863(∑[A269261(3*n+5)])]`
-/

namespace A187896.P8415368045808677930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269261 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082863 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187896.P8415368045808677930

/-!
# A187897: Rank transform of the sequence A159481; complement of A187898.

The programs for A187897, there is no canonical definition to state claims against.
-/

/-! ## A187897.P16269488352882874822

`comp[A187898(n+1)-1]+1`
-/

namespace A187897.P16269488352882874822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187898 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187897.P16269488352882874822

/-! ## A187897.P17445846049161650184

`comp[A187898(A159481(n))%A187898(n+1)]`
-/

namespace A187897.P17445846049161650184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A187898 (A159481 n).toNat) (A187898 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A187897.P17445846049161650184

/-! ## A187897.P1202163098706271929

`A004526(A187898(n+1)-(n+1))`
-/

namespace A187897.P1202163098706271929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A187898 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187897.P1202163098706271929

/-! ## A187897.P2268428783845438413

`A123108(A187898(n+1)-(n+1))`
-/

namespace A187897.P2268428783845438413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A187898 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187897.P2268428783845438413

/-! ## A187897.P12920168840386187894

`A245710(A187898(n+1)-(n+1))`
-/

namespace A187897.P12920168840386187894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245710 (A187898 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187897.P12920168840386187894

/-! ## A187897.P4284119271069333923

`A285779(A187898(n+1)-(n+1))`
-/

namespace A187897.P4284119271069333923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285779 (A187898 (n + 1) - (n + 1 : ℤ)).toNat

end

end A187897.P4284119271069333923

/-! ## A187897.P3657267059104590894

`A065033(A187898(n+1)-(n+2))`
-/

namespace A187897.P3657267059104590894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A187898 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187897.P3657267059104590894

/-! ## A187897.P17093422906120940749

`A159481(A187898(n+1)-(n+2))`
-/

namespace A187897.P17093422906120940749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159481 (A187898 (n + 1) - (n + 2 : ℤ)).toNat

end

end A187897.P17093422906120940749

/-!
# A187898: Complement of A187897.

The programs for A187898, there is no canonical definition to state claims against.
-/

/-! ## A187898.P7717337519294811865

`A001969(A187897(n+1)+1)+1+n`
-/

namespace A187898.P7717337519294811865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (A187897 (n + 1) + 1).toNat + 1 + (n : ℤ)

end

end A187898.P7717337519294811865

/-! ## A187898.P5296084941266861204

`eq[char[A187897(n+1)], A151909(n)]`
-/

namespace A187898.P5296084941266861204
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187897 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151909 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187898.P5296084941266861204

/-! ## A187898.P4954476355374129195

`eq[char[A187897(n+1)], A151933(n)]`
-/

namespace A187898.P4954476355374129195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187897 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187898.P4954476355374129195

/-! ## A187898.P2810202058949636697

`A316476(2*n+5)-A122864(A042377(n))`
-/

namespace A187898.P2810202058949636697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316476 (2 * n + 5) - A122864 (A042377 n).toNat

end

end A187898.P2810202058949636697

/-! ## A187898.P18415387693535303646

`A244895(A309682(n))+A004396(A313297(n+1))`
-/

namespace A187898.P18415387693535303646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244895 (A309682 n).toNat + A004396 (A313297 (n + 1)).toNat

end

end A187898.P18415387693535303646

/-!
# A187899: Rank transform of the sequence floor((2-sqrt(2))n); complement of A187900.

The programs for A187899, there is no canonical definition to state claims against.
-/

/-! ## A187899.P18326258935840296577

`comp[A187900(1+n)-1]+1`
-/

namespace A187899.P18326258935840296577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187900 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A187899.P18326258935840296577

/-! ## A187899.P15889750569140439243

`A097508(A187900(1+n))`
-/

namespace A187899.P15889750569140439243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097508 (A187900 (1 + n)).toNat

end

end A187899.P15889750569140439243

/-! ## A187899.P7200575766103531384

`A049472(A187900(n+1))-(n+1)`
-/

namespace A187899.P7200575766103531384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (A187900 (n + 1)).toNat - (n + 1 : ℤ)

end

end A187899.P7200575766103531384

/-! ## A187899.P10703391589864702543

`eq[char[A187900(n+1)], A151933(n)]`
-/

namespace A187899.P10703391589864702543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187900 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A187899.P10703391589864702543

