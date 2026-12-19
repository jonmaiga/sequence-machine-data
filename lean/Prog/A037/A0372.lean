import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B002.C007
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
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A037200: Number of vowels in n (in German).

The programs for A037200, there is no canonical definition to state claims against.
-/

/-! ## A037200.P10575359389962012295

`A007208(n)-A037199(n)`
-/

namespace A037200.P10575359389962012295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007208 n - A037199 n

end

end A037200.P10575359389962012295

/-! ## A037200.P6351215334187683840

`A231813(A265562(A074400(n+1)))`
-/

namespace A037200.P6351215334187683840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231813 (A265562 (A074400 (n + 1)).toNat).toNat

end

end A037200.P6351215334187683840

/-!
# A037201: Differences between consecutive primes (A001223) but with repeats omitted.

The programs for A037201, the canonical program `A037201.P1409965535412437872` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037201 has offset 1).

The definition of A037201 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037201.P1409965535412437872

`A001223(A333214(1+n))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037201

/-- `A001223(A333214(1+n))` -/
def P1409965535412437872.Spec : Prop :=
  ∀ n, P1409965535412437872.a n = A037201 (n + 1)

theorem P1409965535412437872.correct : P1409965535412437872.Spec := by
  intro n
  simp only [A037201, Nat.add_sub_cancel]

end A037201

/-! ## A037201.P15619915342589526834

`1+A046933(comp[A064113(n+1)-1]+1)`
-/

namespace A037201.P15619915342589526834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A046933 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A037201.P15619915342589526834

namespace A037201

/-- `1+A046933(comp[A064113(n+1)-1]+1)` -/
def P15619915342589526834.Spec : Prop :=
  ∀ n, P15619915342589526834.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P16031699442493891930

`A054541(∑[A333254(n+1)]+1)`
-/

namespace A037201.P16031699442493891930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A037201.P16031699442493891930

namespace A037201

/-- `A054541(∑[A333254(n+1)]+1)` -/
def P16031699442493891930.Spec : Prop :=
  ∀ n, P16031699442493891930.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P15745955267295727699

`A046933(∑[runs[A046933(n+1)]])+1`
-/

namespace A037201.P15745955267295727699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A037201.P15745955267295727699

namespace A037201

/-- `A046933(∑[runs[A046933(n+1)]])+1` -/
def P15745955267295727699.Spec : Prop :=
  ∀ n, P15745955267295727699.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P1456410712079993313

`A125266(∑[runs[A125266(n+1)]]+1)`
-/

namespace A037201.P1456410712079993313
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A037201.P1456410712079993313

namespace A037201

/-- `A125266(∑[runs[A125266(n+1)]]+1)` -/
def P1456410712079993313.Spec : Prop :=
  ∀ n, P1456410712079993313.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P9763123276388759366

`A125266(∑[runs[A075526(n)]])`
-/

namespace A037201.P9763123276388759366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A037201.P9763123276388759366

namespace A037201

/-- `A125266(∑[runs[A075526(n)]])` -/
def P9763123276388759366.Spec : Prop :=
  ∀ n, P9763123276388759366.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P519130399380962602

`A075526(∑[runs[A075526(n+1)]])`
-/

namespace A037201.P519130399380962602
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A037201.P519130399380962602

namespace A037201

/-- `A075526(∑[runs[A075526(n+1)]])` -/
def P519130399380962602.Spec : Prop :=
  ∀ n, P519130399380962602.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P10450654780136431645

`A166597(∑[runs[A166597(n)]])`
-/

namespace A037201.P10450654780136431645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A037201.P10450654780136431645

namespace A037201

/-- `A166597(∑[runs[A166597(n)]])` -/
def P10450654780136431645.Spec : Prop :=
  ∀ n, P10450654780136431645.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P12019778514728189677

`A096501(A178943(n+2))`
-/

namespace A037201.P12019778514728189677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096501 (A178943 (n + 2)).toNat

end

end A037201.P12019778514728189677

namespace A037201

/-- `A096501(A178943(n+2))` -/
def P12019778514728189677.Spec : Prop :=
  ∀ n, P12019778514728189677.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P12371090269129439413

`A013632(A178943(n+1))`
-/

namespace A037201.P12371090269129439413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (A178943 (n + 1)).toNat

end

end A037201.P12371090269129439413

namespace A037201

/-- `A013632(A178943(n+1))` -/
def P12371090269129439413.Spec : Prop :=
  ∀ n, P12371090269129439413.a n = A037201 (n + 1)

end A037201

/-! ## A037201.P13355966430433996543

`A049711(A178943(n+2))`
-/

namespace A037201.P13355966430433996543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049711 (A178943 (n + 2)).toNat

end

end A037201.P13355966430433996543

namespace A037201

/-- `A049711(A178943(n+2))` -/
def P13355966430433996543.Spec : Prop :=
  ∀ n, P13355966430433996543.a n = A037201 (n + 1)

end A037201

/-!
# A037202: Number of lines in Pratt certificate for n-th prime.

The programs for A037202, the canonical program `A037202.P243896293513794728` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037202 has offset 1).

The definition of A037202 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037202.P243896293513794728

`A034697(A000040(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037202

/-- `A034697(A000040(n+1))` -/
def P243896293513794728.Spec : Prop :=
  ∀ n, P243896293513794728.a n = A037202 (n + 1)

theorem P243896293513794728.correct : P243896293513794728.Spec := by
  intro n
  simp only [A037202, Nat.add_sub_cancel]

end A037202

/-! ## A037202.P7573841619517806848

`floor(2/acot(A130790(n+1)))`
-/

namespace A037202.P7573841619517806848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (A130790 (n + 1) : ℝ)⌋

end

end A037202.P7573841619517806848

namespace A037202

/-- `floor(2/acot(A130790(n+1)))` -/
def P7573841619517806848.Spec : Prop :=
  ∀ n, P7573841619517806848.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P17950477814077803581

`A000007(n)+2*A130790(n+1)`
-/

namespace A037202.P17950477814077803581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A130790 (n + 1)

end

end A037202.P17950477814077803581

namespace A037202

/-- `A000007(n)+2*A130790(n+1)` -/
def P17950477814077803581.Spec : Prop :=
  ∀ n, P17950477814077803581.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P17981848571548820856

`A020639(a(n-1))*A130790(n+1)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A037202.P17981848571548820856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  A020639 (a (n - 1)).toNat * A130790 (n + 1)

end

end A037202.P17981848571548820856

namespace A037202

/-- `A020639(a(n-1))*A130790(n+1)` -/
def P17981848571548820856.Spec : Prop :=
  ∀ n, P17981848571548820856.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P15299721174064849233

`A004277(A130790(n+1)*A178334(n))`
-/

namespace A037202.P15299721174064849233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A130790 (n + 1) * A178334 n).toNat

end

end A037202.P15299721174064849233

namespace A037202

/-- `A004277(A130790(n+1)*A178334(n))` -/
def P15299721174064849233.Spec : Prop :=
  ∀ n, P15299721174064849233.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P7347528918620975334

`A000035(A008458(n))+2*A130790(n+1)`
-/

namespace A037202.P7347528918620975334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A008458 n).toNat + 2 * A130790 (n + 1)

end

end A037202.P7347528918620975334

namespace A037202

/-- `A000035(A008458(n))+2*A130790(n+1)` -/
def P7347528918620975334.Spec : Prop :=
  ∀ n, P7347528918620975334.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P8729832383102862329

`A010054(A000124(n))+2*A130790(n+1)`
-/

namespace A037202.P8729832383102862329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A000124 n).toNat + 2 * A130790 (n + 1)

end

end A037202.P8729832383102862329

namespace A037202

/-- `A010054(A000124(n))+2*A130790(n+1)` -/
def P8729832383102862329.Spec : Prop :=
  ∀ n, P8729832383102862329.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P3876051322197927605

`A000035(A000010(n+2))+2*A130790(n+1)`
-/

namespace A037202.P3876051322197927605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000010 (n + 2)).toNat + 2 * A130790 (n + 1)

end

end A037202.P3876051322197927605

namespace A037202

/-- `A000035(A000010(n+2))+2*A130790(n+1)` -/
def P3876051322197927605.Spec : Prop :=
  ∀ n, P3876051322197927605.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P12722264485890552641

`A130790(n+1)+gcd(A130779(n), A130790(n+1))`
-/

namespace A037202.P12722264485890552641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130790 (n + 1) + (Int.gcd (A130779 n) (A130790 (n + 1)) : ℤ)

end

end A037202.P12722264485890552641

namespace A037202

/-- `A130790(n+1)+gcd(A130779(n), A130790(n+1))` -/
def P12722264485890552641.Spec : Prop :=
  ∀ n, P12722264485890552641.a n = A037202 (n + 1)

end A037202

/-! ## A037202.P9363524806994956687

`A004277(A004277(n)*A130790(n+1))/A004277(n)`
-/

namespace A037202.P9363524806994956687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004277 (A004277 n * A130790 (n + 1)).toNat : ℚ) / (A004277 n : ℚ)

end

end A037202.P9363524806994956687

namespace A037202

/-- `A004277(A004277(n)*A130790(n+1))/A004277(n)` -/
def P9363524806994956687.Spec : Prop :=
  ∀ n, P9363524806994956687.a n = (A037202 (n + 1) : ℚ)

end A037202

/-!
# A037203: Number of terms by which A001223 lags behind A037201.

The programs for A037203, the canonical program `A037203.P613243773187998549` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037203 has offset 0).

The definition of A037203 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037203.P11170055146971085661

`fp[A064113(n+1)]`
-/

namespace A037203.P11170055146971085661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A037203.P11170055146971085661

namespace A037203

/-- `fp[A064113(n+1)]` -/
def P11170055146971085661.Spec : Prop :=
  ∀ n, (P11170055146971085661.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P8220667047382836446

`∑[char[A064113(1+n)]]`
-/

namespace A037203.P8220667047382836446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P8220667047382836446

namespace A037203

/-- `∑[char[A064113(1+n)]]` -/
def P8220667047382836446.Spec : Prop :=
  ∀ n, (P8220667047382836446.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P6452093569059414387

`fp[∑[A333216(n+1)]]`
-/

namespace A037203.P6452093569059414387
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333216 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A037203.P6452093569059414387

namespace A037203

/-- `fp[∑[A333216(n+1)]]` -/
def P6452093569059414387.Spec : Prop :=
  ∀ n, (P6452093569059414387.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P10763439039798335425

`fp[A066875(n+1)-1]`
-/

namespace A037203.P10763439039798335425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066875 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A037203.P10763439039798335425

namespace A037203

/-- `fp[A066875(n+1)-1]` -/
def P10763439039798335425.Spec : Prop :=
  ∀ n, (P10763439039798335425.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P1285920671516989007

`fp[A066491(2*n+1)]`
-/

namespace A037203.P1285920671516989007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066491 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A037203.P1285920671516989007

namespace A037203

/-- `fp[A066491(2*n+1)]` -/
def P1285920671516989007.Spec : Prop :=
  ∀ n, (P1285920671516989007.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P11651147546606096646

`∑[char[∑[A333216(1+n)]]]`
-/

namespace A037203.P11651147546606096646
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333216 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P11651147546606096646

namespace A037203

/-- `∑[char[∑[A333216(1+n)]]]` -/
def P11651147546606096646.Spec : Prop :=
  ∀ n, (P11651147546606096646.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P14620206685208919298

`∑[char[A066875(1+n)-1]]`
-/

namespace A037203.P14620206685208919298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066875 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P14620206685208919298

namespace A037203

/-- `∑[char[A066875(1+n)-1]]` -/
def P14620206685208919298.Spec : Prop :=
  ∀ n, (P14620206685208919298.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P5685274879216184745

`∑[char[A066491(1+2*n)]]`
-/

namespace A037203.P5685274879216184745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066491 (1 + 2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P5685274879216184745

namespace A037203

/-- `∑[char[A066491(1+2*n)]]` -/
def P5685274879216184745.Spec : Prop :=
  ∀ n, (P5685274879216184745.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P4071259629539276053

`n-∑[char[A333214(n+1)]]`
-/

namespace A037203.P4071259629539276053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333214 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037203.P4071259629539276053

namespace A037203

/-- `n-∑[char[A333214(n+1)]]` -/
def P4071259629539276053.Spec : Prop :=
  ∀ n, P4071259629539276053.a n = A037203 n

end A037203

/-! ## A037203.P5930968232471170721

`fp[A173390(n+1)-1]-1`
-/

namespace A037203.P5930968232471170721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173390 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A037203.P5930968232471170721

namespace A037203

/-- `fp[A173390(n+1)-1]-1` -/
def P5930968232471170721.Spec : Prop :=
  ∀ n, P5930968232471170721.a n = A037203 n

end A037203

/-! ## A037203.P17072009901881295239

`a(n-1)+1-A131695(n)` with `a(0)=0`
-/

namespace A037203.P17072009901881295239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (1 - A131695 n)

end

end A037203.P17072009901881295239

namespace A037203

/-- `a(n-1)+1-A131695(n)` -/
def P17072009901881295239.Spec : Prop :=
  ∀ n, P17072009901881295239.a n = A037203 n

end A037203

/-! ## A037203.P613243773187998549

`∑[val(A036689(n+1), A048448(n+1))]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037203

/-- `∑[val(A036689(n+1), A048448(n+1))]` -/
def P613243773187998549.Spec : Prop :=
  ∀ n, (P613243773187998549.a n : ℤ) = A037203 n

theorem P613243773187998549.correct : P613243773187998549.Spec := by
  intro n
  simp only [A037203]

end A037203

/-! ## A037203.P11724883703263785986

`∑[C(A117078(n+1), A008578(n+1))]`
-/

namespace A037203.P11724883703263785986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A117078 (n + 1)).toNat (A008578 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P11724883703263785986

namespace A037203

/-- `∑[C(A117078(n+1), A008578(n+1))]` -/
def P11724883703263785986.Spec : Prop :=
  ∀ n, (P11724883703263785986.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P4864841505380836360

`∑[val(A048448(n+1), A008864(n+1)-1)]`
-/

namespace A037203.P4864841505380836360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A048448 (n + 1)).toNat (A008864 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P4864841505380836360

namespace A037203

/-- `∑[val(A048448(n+1), A008864(n+1)-1)]` -/
def P4864841505380836360.Spec : Prop :=
  ∀ n, (P4864841505380836360.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P12144417171158121035

`∑[char[eq[1, A179835(n+1)]]]`
-/

namespace A037203.P12144417171158121035
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179835 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P12144417171158121035

namespace A037203

/-- `∑[char[eq[1, A179835(n+1)]]]` -/
def P12144417171158121035.Spec : Prop :=
  ∀ n, (P12144417171158121035.a n : ℤ) = A037203 n

end A037203

/-! ## A037203.P1886315736853050821

`∑[A218173(Δ[A054541(n+1)]²)]`
-/

namespace A037203.P1886315736853050821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218173 ((f2 (n + 1) - f2 n) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P1886315736853050821

namespace A037203

/-- `∑[A218173(Δ[A054541(n+1)]²)]` -/
def P1886315736853050821.Spec : Prop :=
  ∀ n, P1886315736853050821.a n = A037203 n

end A037203

/-! ## A037203.P14663606696901607116

`∑[A335435(A034856(n+1))%2]`
-/

namespace A037203.P14663606696901607116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335435 (A034856 (n + 1)).toNat) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037203.P14663606696901607116

namespace A037203

/-- `∑[A335435(A034856(n+1))%2]` -/
def P14663606696901607116.Spec : Prop :=
  ∀ n, P14663606696901607116.a n = A037203 n

end A037203

/-!
# A037204: Numbers that occur in runs of length 1 in A037203.

The programs for A037204, there is no canonical definition to state claims against.
-/

/-! ## A037204.P1021498717816577722

`eq[1, A333216(n+1)]`
-/

namespace A037204.P1021498717816577722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333216 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037204.P1021498717816577722

/-! ## A037204.P7110170215813825230

`eq[1, A145024(n+1)]`
-/

namespace A037204.P7110170215813825230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145024 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037204.P7110170215813825230

/-! ## A037204.P3459628468412774997

`eq[0, A079054(A064113(n+1))]`
-/

namespace A037204.P3459628468412774997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079054 (A064113 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037204.P3459628468412774997

/-! ## A037204.P17104823942387915517

`eq[4, A031217(A064113(n+1)-1)]`
-/

namespace A037204.P17104823942387915517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031217 (A064113 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037204.P17104823942387915517

/-! ## A037204.P10073822282263705634

`eq[A054541(A064113(n+1)), A117217(n+1)]`
-/

namespace A037204.P10073822282263705634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (A064113 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117217 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037204.P10073822282263705634

/-!
# A037205: a(n) = (n+1)^n - 1.

The programs for A037205, the canonical program `A037205.P5515129768780928026` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037205 has offset 0).

The definition of A037205 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^n-1` (program `A037205.P5515129768780928026`, by `A037205.P5515129768780928026.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037205.P5515129768780928026

`(n+1)^n-1`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037205

/-- `(n+1)^n-1` -/
def P5515129768780928026.Spec : Prop :=
  ∀ n, P5515129768780928026.a n = A037205 n

theorem P5515129768780928026.correct : P5515129768780928026.Spec := by
  intro n
  simp only [A037205]

end A037205

/-! ## A037205.P11765285400633410988

`A060072(n+1)*n`
-/

namespace A037205.P11765285400633410988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060072 (n + 1) * (n : ℤ)

end

end A037205.P11765285400633410988

namespace A037205

/-- `A060072(n+1)*n` -/
def P11765285400633410988.Spec : Prop :=
  ∀ n, P11765285400633410988.a n = A037205 n

end A037205

/-! ## A037205.P12807156313049113885

`xor(-(1+n)^n, -1)`
-/

namespace A037205.P12807156313049113885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-((1 + n) ^ n : ℤ)) (-1)

end

end A037205.P12807156313049113885

namespace A037205

/-- `xor(-(1+n)^n, -1)` -/
def P12807156313049113885.Spec : Prop :=
  ∀ n, P12807156313049113885.a n = A037205 n

end A037205

/-! ## A037205.P4571637311633047177

`abs(1-(-xor(n, -1))^n)`
-/

namespace A037205.P4571637311633047177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (-Int.xor (n : ℤ) (-1)) ^ n|

end

end A037205.P4571637311633047177

namespace A037205

/-- `abs(1-(-xor(n, -1))^n)` -/
def P4571637311633047177.Spec : Prop :=
  ∀ n, P4571637311633047177.a n = A037205 n

end A037205

/-! ## A037205.P11967238827579480599

`record[(n-1)^abs(2-n)-1]`
-/

namespace A037205.P11967238827579480599
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) ^ (|2 - (n : ℤ)| : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037205.P11967238827579480599

namespace A037205

/-- `record[(n-1)^abs(2-n)-1]` -/
def P11967238827579480599.Spec : Prop :=
  ∀ n, P11967238827579480599.a n = (A037205 n : ℚ)

end A037205

/-! ## A037205.P932404675984508519

`lcm(n, (-xor(n, -1))^n-1)`
-/

namespace A037205.P932404675984508519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((-Int.xor (n : ℤ) (-1)) ^ n - 1)

end

end A037205.P932404675984508519

namespace A037205

/-- `lcm(n, (-xor(n, -1))^n-1)` -/
def P932404675984508519.Spec : Prop :=
  ∀ n, (P932404675984508519.a n : ℤ) = A037205 n

end A037205

/-! ## A037205.P16381014462749048610

`∑{#}[n-1, C(n, #)*n^(n-#)]`
-/

namespace A037205.P16381014462749048610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n k : ℚ) * (n : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A037205.P16381014462749048610

namespace A037205

/-- `∑{#}[n-1, C(n, #)*n^(n-#)]` -/
def P16381014462749048610.Spec : Prop :=
  ∀ n, P16381014462749048610.a n = (A037205 n : ℚ)

end A037205

/-! ## A037205.P4574110295827691962

`abs(1-A000169(n+1))`
-/

namespace A037205.P4574110295827691962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A000169 (n + 1)|

end

end A037205.P4574110295827691962

namespace A037205

/-- `abs(1-A000169(n+1))` -/
def P4574110295827691962.Spec : Prop :=
  ∀ n, P4574110295827691962.a n = A037205 n

end A037205

/-! ## A037205.P3792129487222385509

`abs(2-A124923(n+1))`
-/

namespace A037205.P3792129487222385509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A124923 (n + 1)|

end

end A037205.P3792129487222385509

namespace A037205

/-- `abs(2-A124923(n+1))` -/
def P3792129487222385509.Spec : Prop :=
  ∀ n, P3792129487222385509.a n = A037205 n

end A037205

/-! ## A037205.P12053646601370769327

`(A093460(n+1)-1)/2`
-/

namespace A037205.P12053646601370769327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093460 (n + 1) - 1 : ℚ) / 2

end

end A037205.P12053646601370769327

namespace A037205

/-- `(A093460(n+1)-1)/2` -/
def P12053646601370769327.Spec : Prop :=
  ∀ n, P12053646601370769327.a n = (A037205 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12053646601370769327.correct : P12053646601370769327.Spec := by
  intro n
  simp only [A037205, Nat.add_sub_cancel, A037205.P12053646601370769327.a, A037205.P5515129768780928026.a, A093460, A093460.P8985438407633140045.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037205

/-!
# A037207: Smallest natural number k such that periodic part of 1/k is n, or 0 if no such k exists.

The programs for A037207, there is no canonical definition to state claims against.
-/

/-! ## A037207.P2920599612643693946

`sqrt(A037211(n))`
-/

namespace A037207.P2920599612643693946
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A037211 n : ℝ)

end

end A037207.P2920599612643693946

/-! ## A037207.P7232478489852954651

`root(A037211(n), p?[A043559(n)])`
-/

namespace A037207.P7232478489852954651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043559 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A037211 n : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A037207.P7232478489852954651

/-! ## A037207.P2203188145808325551

`root(A037211(n), gcd(2, A008574(n)))`
-/

namespace A037207.P2203188145808325551
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A037211 n : ℝ) ^ (1 / (Int.gcd 2 (A008574 n) : ℝ))

end

end A037207.P2203188145808325551

/-!
# A037208: Numbers k such that q^2 < p, where p=nextprime(k), q=nextprime(square root of k).

The programs for A037208, the canonical program `A037208.P757796877470365880` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037208 has offset 1).

The definition of A037208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037208.P16511046807275343380

`eq[2, A062362(A000015(n+1))]`
-/

namespace A037208.P16511046807275343380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062362 (A000015 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037208.P16511046807275343380

namespace A037208

/-- `eq[2, A062362(A000015(n+1))]` -/
def P16511046807275343380.Spec : Prop :=
  ∀ n, (P16511046807275343380.a n : ℤ) = A037208 (n + 1)

end A037208

/-! ## A037208.P757796877470365880

`lt[A137735(n), A056813(A151800(n))]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A037208

/-- `lt[A137735(n), A056813(A151800(n))]` -/
def P757796877470365880.Spec : Prop :=
  ∀ n, (P757796877470365880.a n : ℤ) = A037208 (n + 1)

theorem P757796877470365880.correct : P757796877470365880.Spec := by
  intro n
  simp only [A037208, Nat.add_sub_cancel]

end A037208

/-! ## A037208.P11739976146303133868

`eq[A000196(n), A300717(A000015(n+1))]`
-/

namespace A037208.P11739976146303133868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300717 (A000015 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A037208.P11739976146303133868

namespace A037208

/-- `eq[A000196(n), A300717(A000015(n+1))]` -/
def P11739976146303133868.Spec : Prop :=
  ∀ n, (P11739976146303133868.a n : ℤ) = A037208 (n + 1)

end A037208

/-! ## A037208.P12268054138480902790

`lt[A137735(n), A056813(A007918(n+1))]`
-/

namespace A037208.P12268054138480902790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (A007918 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A037208.P12268054138480902790

namespace A037208

/-- `lt[A137735(n), A056813(A007918(n+1))]` -/
def P12268054138480902790.Spec : Prop :=
  ∀ n, (P12268054138480902790.a n : ℤ) = A037208 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12268054138480902790.correct : P12268054138480902790.Spec := by
  sequence_tactic Tactics.offset_window_closers [A037208] [A037208.P12268054138480902790.f1, A037208.P12268054138480902790.f2, A037208.P12268054138480902790.a, A037208.P757796877470365880.f1, A037208.P757796877470365880.f2, A037208.P757796877470365880.a] []

end A037208

/-! ## A037208.P5175382768617509847

`lt[A137735(n), A056813(A007920(n+1)+1+n)]`
-/

namespace A037208.P5175382768617509847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (A007920 (n + 1) + 1 + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A037208.P5175382768617509847

namespace A037208

/-- `lt[A137735(n), A056813(A007920(n+1)+1+n)]` -/
def P5175382768617509847.Spec : Prop :=
  ∀ n, (P5175382768617509847.a n : ℤ) = A037208 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5175382768617509847.correct : P5175382768617509847.Spec := by
  intro n
  simp only [A037208, Nat.add_sub_cancel, A037208.P5175382768617509847.f1, A037208.P5175382768617509847.f2, A037208.P5175382768617509847.a, A037208.P757796877470365880.f1, A037208.P757796877470365880.f2, A037208.P757796877470365880.a, A007920, A007920.P3719263903022372137.a, A056813, A056813.P16387577618086397622.a, A137735, A137735.P991700169822903993.a, A151800, A151800.P4570031678714564115.a, A000194, A000194.P3625933274776871084.a, A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A008578, A008578.P3639467937083264764.a, A056811, A056811.P3378557342044572151.a, A384688, A384688.P10707158175314299968.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000196, A000196.P15434771586934192083.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008864, A008864.P9177617808325052279.a, A053186, A053186.P11336721340617541042.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037208

/-! ## A037208.P4861927027856094396

`lt[A137735(n), A056813(A053024(n+1)/(n+1))]`
-/

namespace A037208.P4861927027856094396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (SequenceMachineLib.roundAway ((A053024 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A037208.P4861927027856094396

namespace A037208

/-- `lt[A137735(n), A056813(A053024(n+1)/(n+1))]` -/
def P4861927027856094396.Spec : Prop :=
  ∀ n, (P4861927027856094396.a n : ℤ) = A037208 (n + 1)

end A037208

/-! ## A037208.P10333276572733374301

`lt[A137735(n), A056813(A308046(n+1)/2+n+1)]`
-/

namespace A037208.P10333276572733374301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (SequenceMachineLib.roundAway ((A308046 (n + 1) : ℚ) / 2 + (n + 1 : ℚ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A037208.P10333276572733374301

namespace A037208

/-- `lt[A137735(n), A056813(A308046(n+1)/2+n+1)]` -/
def P10333276572733374301.Spec : Prop :=
  ∀ n, (P10333276572733374301.a n : ℤ) = A037208 (n + 1)

end A037208

/-!
# A037211: Smallest natural number k such that periodic part of 1/sqrt(k) is n (or 0 if no such number exists).

The programs for A037211, there is no canonical definition to state claims against.
-/

/-! ## A037211.P5304624376392438815

`A037207(n)²`
-/

namespace A037211.P5304624376392438815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037207 n ^ 2

end

end A037211.P5304624376392438815

/-! ## A037211.P18277345633104645859

`∏{e}[A030229(n+1), A037207(n)*#]`
-/

namespace A037211.P18277345633104645859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A037207 n * (Nat.factorization (f1 n).natAbs p : ℤ)

end

end A037211.P18277345633104645859

/-! ## A037211.P12765919548435214821

`A037207(n)^A089128(2^ceil(log2(n+1)))`
-/

namespace A037211.P12765919548435214821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037207 n : ℚ) ^ (A089128 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat : ℤ)

end

end A037211.P12765919548435214821

/-!
# A037213: Expansion of Sum_{n>=0} n*q^(n^2).

The programs for A037213, the canonical program `A037213.P7544062464691828526` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037213 has offset 0).

The definition of A037213 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037213.P7544062464691828526

`A000196(n)*A010052(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A037213

/-- `A000196(n)*A010052(n)` -/
def P7544062464691828526.Spec : Prop :=
  ∀ n, P7544062464691828526.a n = A037213 n

theorem P7544062464691828526.correct : P7544062464691828526.Spec := by
  intro n
  simp only [A037213]

end A037213

/-! ## A037213.P13448119115044827283

`∑{d}[n, A069290(#)*A008683(n/#)]`
-/

namespace A037213.P13448119115044827283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069290 d * A008683 (SequenceMachineLib.roundAway ((n : ℚ) / (d : ℚ))).toNat

end

end A037213.P13448119115044827283

namespace A037213

/-- `∑{d}[n, A069290(#)*A008683(n/#)]` -/
def P13448119115044827283.Spec : Prop :=
  ∀ n, P13448119115044827283.a n = A037213 n

end A037213

/-! ## A037213.P15229786373883603346

`Δ[C(ceil(sqrt(n)), 2)]`
-/

namespace A037213.P15229786373883603346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈Real.sqrt (n : ℝ)⌉.toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A037213.P15229786373883603346

namespace A037213

/-- `Δ[C(ceil(sqrt(n)), 2)]` -/
def P15229786373883603346.Spec : Prop :=
  ∀ n, P15229786373883603346.a n = A037213 n

end A037213

/-! ## A037213.P8019271675604386226

`sqrt(n*char[n²])`
-/

namespace A037213.P8019271675604386226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n * (if ∃ j, f1 j = n then 1 else 0) : ℕ) : ℝ)

end

end A037213.P8019271675604386226

namespace A037213

/-- `sqrt(n*char[n²])` -/
def P8019271675604386226.Spec : Prop :=
  ∀ n, P8019271675604386226.a n = (A037213 n : ℝ)

end A037213

/-! ## A037213.P9595164102840691400

`floor(sqrt(and(n, -char[n²])))`
-/

namespace A037213.P9595164102840691400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (Int.land (n : ℤ) (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)))

end

end A037213.P9595164102840691400

namespace A037213

/-- `floor(sqrt(and(n, -char[n²])))` -/
def P9595164102840691400.Spec : Prop :=
  ∀ n, P9595164102840691400.a n = A037213 n

end A037213

/-! ## A037213.P5067190816534392448

`Δ[fp[fp[∑[n]]²+1]]`
-/

namespace A037213.P5067190816534392448
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0 ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A037213.P5067190816534392448

namespace A037213

/-- `Δ[fp[fp[∑[n]]²+1]]` -/
def P5067190816534392448.Spec : Prop :=
  ∀ n, P5067190816534392448.a n = A037213 n

end A037213

/-! ## A037213.P12230737122285728169

`ceil(sqrt(n))%∑[char[n²]]`
-/

namespace A037213.P12230737122285728169
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (n : ℝ)⌉ ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037213.P12230737122285728169

namespace A037213

/-- `ceil(sqrt(n))%∑[char[n²]]` -/
def P12230737122285728169.Spec : Prop :=
  ∀ n, P12230737122285728169.a n = A037213 n

end A037213

/-! ## A037213.P14540905229860709532

`char[n²]*fp[(n+1)²]`
-/

namespace A037213.P14540905229860709532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) * SequenceMachineLib.nth (fun j => n < f2 j) 0

end

end A037213.P14540905229860709532

namespace A037213

/-- `char[n²]*fp[(n+1)²]` -/
def P14540905229860709532.Spec : Prop :=
  ∀ n, (P14540905229860709532.a n : ℤ) = A037213 n

end A037213

/-! ## A037213.P8317914414622490038

`(∑[and(1, char[n²])]-1)*char[n²]`
-/

namespace A037213.P8317914414622490038
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f2 j = n then 1 else 0)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) * ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A037213.P8317914414622490038

namespace A037213

/-- `(∑[and(1, char[n²])]-1)*char[n²]` -/
def P8317914414622490038.Spec : Prop :=
  ∀ n, P8317914414622490038.a n = A037213 n

end A037213

/-! ## A037213.P6494723657318631197

`Δ[fp[A133128(n)]]`
-/

namespace A037213.P6494723657318631197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133128 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A037213.P6494723657318631197

namespace A037213

/-- `Δ[fp[A133128(n)]]` -/
def P6494723657318631197.Spec : Prop :=
  ∀ n, P6494723657318631197.a n = A037213 n

end A037213

/-! ## A037213.P17055333483757396997

`Δ[fp[A265129(n+1)]]`
-/

namespace A037213.P17055333483757396997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265129 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A037213.P17055333483757396997

namespace A037213

/-- `Δ[fp[A265129(n+1)]]` -/
def P17055333483757396997.Spec : Prop :=
  ∀ n, P17055333483757396997.a n = A037213 n

end A037213

/-! ## A037213.P15497324678339962286

`A000194(n*char[n²])`
-/

namespace A037213.P15497324678339962286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P15497324678339962286

namespace A037213

/-- `A000194(n*char[n²])` -/
def P15497324678339962286.Spec : Prop :=
  ∀ n, P15497324678339962286.a n = A037213 n

end A037213

/-! ## A037213.P15739912776778945947

`A000196(n*char[n²])`
-/

namespace A037213.P15739912776778945947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P15739912776778945947

namespace A037213

/-- `A000196(n*char[n²])` -/
def P15739912776778945947.Spec : Prop :=
  ∀ n, P15739912776778945947.a n = A037213 n

end A037213

/-! ## A037213.P1333032200077407150

`A018851(n*char[n²])`
-/

namespace A037213.P1333032200077407150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P1333032200077407150

namespace A037213

/-- `A018851(n*char[n²])` -/
def P1333032200077407150.Spec : Prop :=
  ∀ n, P1333032200077407150.a n = A037213 n

end A037213

/-! ## A037213.P14872195070346087789

`A038690(n*char[n²])`
-/

namespace A037213.P14872195070346087789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P14872195070346087789

namespace A037213

/-- `A038690(n*char[n²])` -/
def P14872195070346087789.Spec : Prop :=
  ∀ n, P14872195070346087789.a n = A037213 n

end A037213

/-! ## A037213.P475148225209837815

`A053615(n*char[n²])`
-/

namespace A037213.P475148225209837815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P475148225209837815

namespace A037213

/-- `A053615(n*char[n²])` -/
def P475148225209837815.Spec : Prop :=
  ∀ n, P475148225209837815.a n = A037213 n

end A037213

/-! ## A037213.P15307595946273624179

`A056926(n*char[n²])`
-/

namespace A037213.P15307595946273624179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P15307595946273624179

namespace A037213

/-- `A056926(n*char[n²])` -/
def P15307595946273624179.Spec : Prop :=
  ∀ n, P15307595946273624179.a n = A037213 n

end A037213

/-! ## A037213.P7290889456940116545

`A064876(n*char[n²])`
-/

namespace A037213.P7290889456940116545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064876 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P7290889456940116545

namespace A037213

/-- `A064876(n*char[n²])` -/
def P7290889456940116545.Spec : Prop :=
  ∀ n, P7290889456940116545.a n = A037213 n

end A037213

/-! ## A037213.P7146085588908011972

`A178786(n*char[n²])`
-/

namespace A037213.P7146085588908011972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178786 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P7146085588908011972

namespace A037213

/-- `A178786(n*char[n²])` -/
def P7146085588908011972.Spec : Prop :=
  ∀ n, P7146085588908011972.a n = A037213 n

end A037213

/-! ## A037213.P17699332199634758511

`A262689(n*char[n²])`
-/

namespace A037213.P17699332199634758511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A037213.P17699332199634758511

namespace A037213

/-- `A262689(n*char[n²])` -/
def P17699332199634758511.Spec : Prop :=
  ∀ n, P17699332199634758511.a n = A037213 n

end A037213

/-!
# A037214: Expansion of ( Sum_{k>=0} k*q^(k^2) )^2.

The programs for A037214, the canonical program `A037214.P6706266300624549207` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037214 has offset 0).

The definition of A037214 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037214.P6706266300624549207

`∑{#}[n, A037213(#)*A037213(n-#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A037214

/-- `∑{#}[n, A037213(#)*A037213(n-#)]` -/
def P6706266300624549207.Spec : Prop :=
  ∀ n, P6706266300624549207.a n = A037214 n

theorem P6706266300624549207.correct : P6706266300624549207.Spec := by
  intro n
  simp only [A037214]

end A037214

/-! ## A037214.P2039776242606101170

`sqrt((A063725(n)*A347801(n))^A014963(37*n+23))`
-/

namespace A037214.P2039776242606101170
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A063725 n * A347801 n : ℚ) ^ (A014963 (37 * n + 23) : ℤ) : ℝ)

end

end A037214.P2039776242606101170

namespace A037214

/-- `sqrt((A063725(n)*A347801(n))^A014963(37*n+23))` -/
def P2039776242606101170.Spec : Prop :=
  ∀ n, P2039776242606101170.a n = (A037214 n : ℝ)

end A037214

/-!
# A037215: Expansion of ( Sum_{k>=0} k*q^(k^2) )^3.

The programs for A037215, there is no canonical definition to state claims against.
-/

/-! ## A037215.P3546244128914288857

`A063691(n)*A307510(A187829(n+1))`
-/

namespace A037215.P3546244128914288857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063691 n * A307510 (A187829 (n + 1)).toNat

end

end A037215.P3546244128914288857

/-! ## A037215.P2642035483375097635

`A063691(n)*A346633(A007661(n))`
-/

namespace A037215.P2642035483375097635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063691 n * A346633 (A007661 n).toNat

end

end A037215.P2642035483375097635

/-! ## A037215.P7907663924443602713

`A048675(A008619(n)^A063691(n))`
-/

namespace A037215.P7907663924443602713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (SequenceMachineLib.roundAway ((A008619 n : ℚ) ^ (A063691 n : ℤ))).toNat

end

end A037215.P7907663924443602713

/-!
# A037216: Expansion of ( Sum_{k>=0} k*q^(k^2) )^4.

The programs for A037216, the canonical program `A037216.P8004952056274919037` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037216 has offset 0).

The definition of A037216 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037216.P8004952056274919037

`∑{#}[n, A037214(#)*A037214(n-#)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037216

/-- `∑{#}[n, A037214(#)*A037214(n-#)]` -/
def P8004952056274919037.Spec : Prop :=
  ∀ n, P8004952056274919037.a n = A037216 n

theorem P8004952056274919037.correct : P8004952056274919037.Spec := by
  intro n
  simp only [A037216]

end A037216

/-!
# A037217: Expansion of ( Sum_{k>=0} k*q^(k^2) )^8.

The programs for A037217, the canonical program `A037217.P9144439722755073366` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037217 has offset 0).

The definition of A037217 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037217.P9144439722755073366

`∑{#}[n, A037216(#)*A037216(n-#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A037217

/-- `∑{#}[n, A037216(#)*A037216(n-#)]` -/
def P9144439722755073366.Spec : Prop :=
  ∀ n, P9144439722755073366.a n = A037217 n

theorem P9144439722755073366.correct : P9144439722755073366.Spec := by
  intro n
  simp only [A037217]

end A037217

/-! ## A037217.P7722425620354522943

`A212804(n)%A009194(A016993(n)²)`
-/

namespace A037217.P7722425620354522943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212804 n) (A009194 (A016993 n ^ 2).toNat)

end

end A037217.P7722425620354522943

namespace A037217

/-- `A212804(n)%A009194(A016993(n)²)` -/
def P7722425620354522943.Spec : Prop :=
  ∀ n, P7722425620354522943.a n = A037217 n

end A037217

/-! ## A037217.P16992743204008298449

`and(A171310(n+1), A171368(A323505(n)))`
-/

namespace A037217.P16992743204008298449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171310 (n + 1)) (A171368 (A323505 n).toNat)

end

end A037217.P16992743204008298449

namespace A037217

/-- `and(A171310(n+1), A171368(A323505(n)))` -/
def P16992743204008298449.Spec : Prop :=
  ∀ n, P16992743204008298449.a n = A037217 n

end A037217

/-! ## A037217.P5907938250917513108

`Δ[A000045(n)]%A009194(A016993(n)²)`
-/

namespace A037217.P5907938250917513108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A009194 (A016993 n ^ 2).toNat)

end

end A037217.P5907938250917513108

namespace A037217

/-- `Δ[A000045(n)]%A009194(A016993(n)²)` -/
def P5907938250917513108.Spec : Prop :=
  ∀ n, P5907938250917513108.a n = A037217 n

end A037217

/-!
# A037218: Smallest natural number k such that periodic part of 1/k is the prime p(n), or 0 if no such k exists.

The programs for A037218, there is no canonical definition to state claims against.
-/

/-! ## A037218.P17148589498270511467

`A037207(A260904(n+1))`
-/

namespace A037218.P17148589498270511467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037207 (A260904 (n + 1)).toNat

end

end A037218.P17148589498270511467

/-!
# A037220: Summarize the previous term!.

The programs for A037220, there is no canonical definition to state claims against.
-/

/-! ## A037220.P16607251290002692980

`record[A047842(T(n-1,k+1))]` with `a(0)=0`
-/

namespace A037220.P16607251290002692980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A047842 (SequenceMachineLib.triUpRight f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037220.P16607251290002692980

/-!
# A037223: Number of solutions to non-attacking rooks problem on n X n board that are invariant under 180-degree rotation.

The programs for A037223, the canonical program `A037223.P1304760960877444944` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037223 has offset 0).

The definition of A037223 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037223.P7579355838877702670

`∏[runs[char[(n+1)²]]]`
-/

namespace A037223.P7579355838877702670
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P7579355838877702670

namespace A037223

/-- `∏[runs[char[(n+1)²]]]` -/
def P7579355838877702670.Spec : Prop :=
  ∀ n, (P7579355838877702670.a n : ℤ) = A037223 n

end A037223

/-! ## A037223.P1304760960877444944

`∏[gcd(n, (n%2)^n)]`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037223

/-- `∏[gcd(n, (n%2)^n)]` -/
def P1304760960877444944.Spec : Prop :=
  ∀ n, (P1304760960877444944.a n : ℤ) = A037223 n

theorem P1304760960877444944.correct : P1304760960877444944.Spec := by
  intro n
  simp only [A037223]

end A037223

/-! ## A037223.P15491415898025222804

`∏[floor(n/a(n-1))]` with `a(0)=1`
-/

namespace A037223.P15491415898025222804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(n : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P15491415898025222804

namespace A037223

/-- `∏[floor(n/a(n-1))]` -/
def P15491415898025222804.Spec : Prop :=
  ∀ n, P15491415898025222804.a n = A037223 n

end A037223

/-! ## A037223.P12559023074400421744

`∏[floor(root(n, a(n-1)))]` with `a(0)=1`
-/

namespace A037223.P12559023074400421744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(n : ℝ) ^ (1 / (f1 (n - 1) : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P12559023074400421744

namespace A037223

/-- `∏[floor(root(n, a(n-1)))]` -/
def P12559023074400421744.Spec : Prop :=
  ∀ n, P12559023074400421744.a n = A037223 n

end A037223

/-! ## A037223.P1649294381765518450

`∏[n^(a(n-1)%2)]` with `a(0)=1`
-/

namespace A037223.P1649294381765518450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n ^ (f1 (n - 1) % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P1649294381765518450

namespace A037223

/-- `∏[n^(a(n-1)%2)]` -/
def P1649294381765518450.Spec : Prop :=
  ∀ n, (P1649294381765518450.a n : ℤ) = A037223 n

end A037223

/-! ## A037223.P8446464003694928932

`and(n, -2)*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A037223.P8446464003694928932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.land (n : ℤ) (-2) * a (n - 2)

end

end A037223.P8446464003694928932

namespace A037223

/-- `and(n, -2)*a(n-2)` -/
def P8446464003694928932.Spec : Prop :=
  ∀ n, P8446464003694928932.a n = A037223 n

end A037223

/-! ## A037223.P7497957113341930732

`(n-and(1, n))*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A037223.P7497957113341930732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((n : ℤ) - (Nat.land 1 n : ℤ)) * a (n - 2)

end

end A037223.P7497957113341930732

namespace A037223

/-- `(n-and(1, n))*a(n-2)` -/
def P7497957113341930732.Spec : Prop :=
  ∀ n, P7497957113341930732.a n = A037223 n

end A037223

/-! ## A037223.P11657383146528485697

`2^floor(n/2)*floor(n/2)!`
-/

namespace A037223.P11657383146528485697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat : ℚ)

end

end A037223.P11657383146528485697

namespace A037223

/-- `2^floor(n/2)*floor(n/2)!` -/
def P11657383146528485697.Spec : Prop :=
  ∀ n, P11657383146528485697.a n = (A037223 n : ℚ)

end A037223

/-! ## A037223.P6993549222409678593

`n^∑[(-1)^n]*a(n-1)` with `a(0)=1`
-/

namespace A037223.P6993549222409678593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ) * a (n - 1)

end

end A037223.P6993549222409678593

namespace A037223

/-- `n^∑[(-1)^n]*a(n-1)` -/
def P6993549222409678593.Spec : Prop :=
  ∀ n, P6993549222409678593.a n = (A037223 n : ℚ)

end A037223

/-! ## A037223.P12051725793317922406

`2*a(n-2)*floor(n/2)` with `a(0)=1, a(1)=1`
-/

namespace A037223.P12051725793317922406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * a (n - 2) * ⌊(n : ℚ) / 2⌋

end

end A037223.P12051725793317922406

namespace A037223

/-- `2*a(n-2)*floor(n/2)` -/
def P12051725793317922406.Spec : Prop :=
  ∀ n, P12051725793317922406.a n = A037223 n

end A037223

/-! ## A037223.P12488826477086140888

`a(n-1)*n^((n+1)%2)` with `a(0)=1`
-/

namespace A037223.P12488826477086140888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * n ^ ((n + 1) % 2)

end

end A037223.P12488826477086140888

namespace A037223

/-- `a(n-1)*n^((n+1)%2)` -/
def P12488826477086140888.Spec : Prop :=
  ∀ n, (P12488826477086140888.a n : ℤ) = A037223 n

end A037223

/-! ## A037223.P10392280062127823910

`a(n-1)/n^((1-n)%2)` with `a(0)=1`
-/

namespace A037223.P10392280062127823910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) ^ (Int.tmod (1 - (n : ℤ)) 2 : ℤ)

end

end A037223.P10392280062127823910

namespace A037223

/-- `a(n-1)/n^((1-n)%2)` -/
def P10392280062127823910.Spec : Prop :=
  ∀ n, P10392280062127823910.a n = (A037223 n : ℚ)

end A037223

/-! ## A037223.P4089700791883566998

`a(n-1)/n^∑[(-1)^(n+1)]` with `a(0)=1`
-/

namespace A037223.P4089700791883566998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A037223.P4089700791883566998

namespace A037223

/-- `a(n-1)/n^∑[(-1)^(n+1)]` -/
def P4089700791883566998.Spec : Prop :=
  ∀ n, P4089700791883566998.a n = (A037223 n : ℚ)

end A037223

/-! ## A037223.P2291898384105551791

`∑{#}[n, floor(n/2)!*C(floor(n/2), #)]`
-/

namespace A037223.P2291898384105551791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.factorial ⌊(n : ℚ) / 2⌋.toNat * Nat.choose ⌊(n : ℚ) / 2⌋.toNat k

end

end A037223.P2291898384105551791

namespace A037223

/-- `∑{#}[n, floor(n/2)!*C(floor(n/2), #)]` -/
def P2291898384105551791.Spec : Prop :=
  ∀ n, (P2291898384105551791.a n : ℤ) = A037223 n

end A037223

/-! ## A037223.P12298106232015718474

`n*a(n-2)-a(n-2)%a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A037223.P12298106232015718474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) * a (n - 2) - Int.tmod (a (n - 2)) (a (n - 1))

end

end A037223.P12298106232015718474

namespace A037223

/-- `n*a(n-2)-a(n-2)%a(n-1)` -/
def P12298106232015718474.Spec : Prop :=
  ∀ n, P12298106232015718474.a n = A037223 n

end A037223

/-! ## A037223.P12040840384260271303

`A000165(floor(n/2))`
-/

namespace A037223.P12040840384260271303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000165 ⌊(n : ℚ) / 2⌋.toNat

end

end A037223.P12040840384260271303

namespace A037223

/-- `A000165(floor(n/2))` -/
def P12040840384260271303.Spec : Prop :=
  ∀ n, P12040840384260271303.a n = A037223 n

end A037223

/-! ## A037223.P6763595051060547112

`∏[gcd(n, A131575(n))]`
-/

namespace A037223.P6763595051060547112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A131575 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P6763595051060547112

namespace A037223

/-- `∏[gcd(n, A131575(n))]` -/
def P6763595051060547112.Spec : Prop :=
  ∀ n, (P6763595051060547112.a n : ℤ) = A037223 n

end A037223

/-! ## A037223.P14714147328503292455

`A006882(or(1, n)-1)`
-/

namespace A037223.P14714147328503292455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (Nat.lor 1 n - 1)

end

end A037223.P14714147328503292455

namespace A037223

/-- `A006882(or(1, n)-1)` -/
def P14714147328503292455.Spec : Prop :=
  ∀ n, P14714147328503292455.a n = A037223 n

end A037223

/-! ## A037223.P16876113800317897831

`∏[A007318(∑[xor(1, n)])]`
-/

namespace A037223.P16876113800317897831
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A037223.P16876113800317897831

namespace A037223

/-- `∏[A007318(∑[xor(1, n)])]` -/
def P16876113800317897831.Spec : Prop :=
  ∀ n, P16876113800317897831.a n = A037223 n

end A037223

/-! ## A037223.P5712910871360135734

`a(n-1)*A124625(n+1)` with `a(0)=1`
-/

namespace A037223.P5712910871360135734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A124625 (n + 1)

end

end A037223.P5712910871360135734

namespace A037223

/-- `a(n-1)*A124625(n+1)` -/
def P5712910871360135734.Spec : Prop :=
  ∀ n, P5712910871360135734.a n = A037223 n

end A037223

/-!
# A037224: Number of permutations p of {1,2,3...,n} that are fixed points under the operation of first reversing p, then taking the inverse.

The programs for A037224, the canonical program `A037224.P3880803132170447270` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037224 has offset 1).

The definition of A037224 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037224.P13206804567333245264

`A122670(1+n)`
-/

namespace A037224.P13206804567333245264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122670 (1 + n)

end

end A037224.P13206804567333245264

namespace A037224

/-- `A122670(1+n)` -/
def P13206804567333245264.Spec : Prop :=
  ∀ n, P13206804567333245264.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P3880803132170447270

`abs(A067994(∑[n%2]))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A037224

/-- `abs(A067994(∑[n%2]))` -/
def P3880803132170447270.Spec : Prop :=
  ∀ n, P3880803132170447270.a n = A037224 (n + 1)

theorem P3880803132170447270.correct : P3880803132170447270.Spec := by
  intro n
  simp only [A037224, Nat.add_sub_cancel]

end A037224

/-! ## A037224.P4733026607658423821

`abs(A067994(∑[and(1, n)]))`
-/

namespace A037224.P4733026607658423821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A037224.P4733026607658423821

namespace A037224

/-- `abs(A067994(∑[and(1, n)]))` -/
def P4733026607658423821.Spec : Prop :=
  ∀ n, P4733026607658423821.a n = A037224 (n + 1)

/-- Found by the tactic `unfold_simp`. -/
theorem P4733026607658423821.correct : P4733026607658423821.Spec := by
  intro n
  simp only [A037224, Nat.add_sub_cancel, A037224.P4733026607658423821.f1, A037224.P4733026607658423821.a, A037224.P3880803132170447270.f1, A037224.P3880803132170447270.a, SequenceMachineLib.memo_apply]
  try simp

end A037224

/-! ## A037224.P10168319486479021725

`abs(A067994(A110654(n)))`
-/

namespace A037224.P10168319486479021725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (A110654 n).toNat|

end

end A037224.P10168319486479021725

namespace A037224

/-- `abs(A067994(A110654(n)))` -/
def P10168319486479021725.Spec : Prop :=
  ∀ n, P10168319486479021725.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P4702220369388492311

`abs(A067994(abs(A001057(n))))`
-/

namespace A037224.P4702220369388492311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A067994 |A001057 n|.toNat)|

end

end A037224.P4702220369388492311

namespace A037224

/-- `abs(A067994(abs(A001057(n))))` -/
def P4702220369388492311.Spec : Prop :=
  ∀ n, P4702220369388492311.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P303174362383067384

`abs(A067994(∑[A000035(n)]))`
-/

namespace A037224.P303174362383067384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A037224.P303174362383067384

namespace A037224

/-- `abs(A067994(∑[A000035(n)]))` -/
def P303174362383067384.Spec : Prop :=
  ∀ n, P303174362383067384.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P17352941952383764760

`abs(Δ[A067994(A004525(n))])`
-/

namespace A037224.P17352941952383764760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067994 (A004525 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A037224.P17352941952383764760

namespace A037224

/-- `abs(Δ[A067994(A004525(n))])` -/
def P17352941952383764760.Spec : Prop :=
  ∀ n, P17352941952383764760.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P10733149102581371957

`abs(A067994(A004526(n+1)))`
-/

namespace A037224.P10733149102581371957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (A004526 (n + 1)).toNat|

end

end A037224.P10733149102581371957

namespace A037224

/-- `abs(A067994(A004526(n+1)))` -/
def P10733149102581371957.Spec : Prop :=
  ∀ n, P10733149102581371957.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P2705201294035786562

`abs(A067994(n-A004526(n)))`
-/

namespace A037224.P2705201294035786562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 ((n : ℤ) - A004526 n).toNat|

end

end A037224.P2705201294035786562

namespace A037224

/-- `abs(A067994(n-A004526(n)))` -/
def P2705201294035786562.Spec : Prop :=
  ∀ n, P2705201294035786562.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P9015506561513355728

`lcm(A001222(n+2), A067994(A110654(n)))`
-/

namespace A037224.P9015506561513355728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001222 (n + 2)) (A067994 (A110654 n).toNat)

end

end A037224.P9015506561513355728

namespace A037224

/-- `lcm(A001222(n+2), A067994(A110654(n)))` -/
def P9015506561513355728.Spec : Prop :=
  ∀ n, (P9015506561513355728.a n : ℤ) = A037224 (n + 1)

end A037224

/-! ## A037224.P5991983801335665045

`A067147(∑[∑[A001057(n)]])`
-/

namespace A037224.P5991983801335665045
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067147 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A037224.P5991983801335665045

namespace A037224

/-- `A067147(∑[∑[A001057(n)]])` -/
def P5991983801335665045.Spec : Prop :=
  ∀ n, P5991983801335665045.a n = A037224 (n + 1)

end A037224

/-! ## A037224.P14135192117155108040

`A138108(A110660(n+1))`
-/

namespace A037224.P14135192117155108040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138108 (A110660 (n + 1)).toNat

end

end A037224.P14135192117155108040

namespace A037224

/-- `A138108(A110660(n+1))` -/
def P14135192117155108040.Spec : Prop :=
  ∀ n, P14135192117155108040.a n = A037224 (n + 1)

end A037224

/-!
# A037225: a(n) = phi(2n+1).

The programs for A037225, the canonical program `A037225.P9328900896830613636` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037225 has offset 0).

The definition of A037225 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(2*n+1)` (program `A037225.P9328900896830613636`, by `A037225.P9328900896830613636.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037225.P9328900896830613636

`A000010(2*n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037225

/-- `A000010(2*n+1)` -/
def P9328900896830613636.Spec : Prop :=
  ∀ n, P9328900896830613636.a n = A037225 n

theorem P9328900896830613636.correct : P9328900896830613636.Spec := by
  intro n
  simp only [A037225]

end A037225

/-! ## A037225.P7169394179396555884

`A062570(Δ[n²])`
-/

namespace A037225.P7169394179396555884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P7169394179396555884

namespace A037225

/-- `A062570(Δ[n²])` -/
def P7169394179396555884.Spec : Prop :=
  ∀ n, P7169394179396555884.a n = A037225 n

end A037225

/-! ## A037225.P6797811506035638529

`A319997(Δ[n²])`
-/

namespace A037225.P6797811506035638529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319997 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P6797811506035638529

namespace A037225

/-- `A319997(Δ[n²])` -/
def P6797811506035638529.Spec : Prop :=
  ∀ n, P6797811506035638529.a n = A037225 n

end A037225

/-! ## A037225.P538322893756134561

`A003972(A064216(n+1))`
-/

namespace A037225.P538322893756134561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003972 (A064216 (n + 1)).toNat

end

end A037225.P538322893756134561

namespace A037225

/-- `A003972(A064216(n+1))` -/
def P538322893756134561.Spec : Prop :=
  ∀ n, P538322893756134561.a n = A037225 n

end A037225

/-! ## A037225.P10777739415539210595

`A000010(A017113(n))/2`
-/

namespace A037225.P10777739415539210595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (A017113 n).toNat : ℚ) / 2

end

end A037225.P10777739415539210595

namespace A037225

/-- `A000010(A017113(n))/2` -/
def P10777739415539210595.Spec : Prop :=
  ∀ n, P10777739415539210595.a n = (A037225 n : ℚ)

end A037225

/-! ## A037225.P2145932726229104331

`A002326(n)*A037226(n)`
-/

namespace A037225.P2145932726229104331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002326 n * A037226 n

end

end A037225.P2145932726229104331

namespace A037225

/-- `A002326(n)*A037226(n)` -/
def P2145932726229104331.Spec : Prop :=
  ∀ n, P2145932726229104331.a n = A037225 n

end A037225

/-! ## A037225.P7239745418450903104

`A053447(n)*A339049(n)`
-/

namespace A037225.P7239745418450903104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 n * A339049 n

end

end A037225.P7239745418450903104

namespace A037225

/-- `A053447(n)*A339049(n)` -/
def P7239745418450903104.Spec : Prop :=
  ∀ n, P7239745418450903104.a n = A037225 n

end A037225

/-! ## A037225.P14963820449194651845

`A040000(n)*A072451(n+1)`
-/

namespace A037225.P14963820449194651845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A072451 (n + 1)

end

end A037225.P14963820449194651845

namespace A037225

/-- `A040000(n)*A072451(n+1)` -/
def P14963820449194651845.Spec : Prop :=
  ∀ n, P14963820449194651845.a n = A037225 n

end A037225

/-! ## A037225.P6774763588395095366

`A072455(n+1)+A072454(n+1)`
-/

namespace A037225.P6774763588395095366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072455 (n + 1) + A072454 (n + 1)

end

end A037225.P6774763588395095366

namespace A037225

/-- `A072455(n+1)+A072454(n+1)` -/
def P6774763588395095366.Spec : Prop :=
  ∀ n, P6774763588395095366.a n = A037225 n

end A037225

/-! ## A037225.P8815265586600777617

`A099958(n+1)-A190815(n+1)`
-/

namespace A037225.P8815265586600777617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099958 (n + 1) - A190815 (n + 1)

end

end A037225.P8815265586600777617

namespace A037225

/-- `A099958(n+1)-A190815(n+1)` -/
def P8815265586600777617.Spec : Prop :=
  ∀ n, P8815265586600777617.a n = A037225 n

end A037225

/-! ## A037225.P3071224628410159167

`A300236(8*n+4)`
-/

namespace A037225.P3071224628410159167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300236 (8 * n + 4)

end

end A037225.P3071224628410159167

namespace A037225

/-- `A300236(8*n+4)` -/
def P3071224628410159167.Spec : Prop :=
  ∀ n, P3071224628410159167.a n = A037225 n

end A037225

/-! ## A037225.P4380616737186096958

`A300721(8*n+4)`
-/

namespace A037225.P4380616737186096958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300721 (8 * n + 4)

end

end A037225.P4380616737186096958

namespace A037225

/-- `A300721(8*n+4)` -/
def P4380616737186096958.Spec : Prop :=
  ∀ n, P4380616737186096958.a n = A037225 n

end A037225

/-! ## A037225.P2858788756205003854

`A055035(Δ[n²])`
-/

namespace A037225.P2858788756205003854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055035 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P2858788756205003854

namespace A037225

/-- `A055035(Δ[n²])` -/
def P2858788756205003854.Spec : Prop :=
  ∀ n, P2858788756205003854.a n = A037225 n

end A037225

/-! ## A037225.P12976261012566857761

`A062771(Δ[n²])`
-/

namespace A037225.P12976261012566857761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062771 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P12976261012566857761

namespace A037225

/-- `A062771(Δ[n²])` -/
def P12976261012566857761.Spec : Prop :=
  ∀ n, P12976261012566857761.a n = A037225 n

end A037225

/-! ## A037225.P13828506310262588347

`A080736(Δ[n²])`
-/

namespace A037225.P13828506310262588347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080736 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P13828506310262588347

namespace A037225

/-- `A080736(Δ[n²])` -/
def P13828506310262588347.Spec : Prop :=
  ∀ n, P13828506310262588347.a n = A037225 n

end A037225

/-! ## A037225.P11570878198049544407

`A126246(Δ[n²])`
-/

namespace A037225.P11570878198049544407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126246 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P11570878198049544407

namespace A037225

/-- `A126246(Δ[n²])` -/
def P11570878198049544407.Spec : Prop :=
  ∀ n, P11570878198049544407.a n = A037225 n

end A037225

/-! ## A037225.P430935233908248555

`A162728(Δ[n²])`
-/

namespace A037225.P430935233908248555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162728 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P430935233908248555

namespace A037225

/-- `A162728(Δ[n²])` -/
def P430935233908248555.Spec : Prop :=
  ∀ n, P430935233908248555.a n = A037225 n

end A037225

/-! ## A037225.P9591654352359990341

`A232626(Δ[n²])`
-/

namespace A037225.P9591654352359990341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232626 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P9591654352359990341

namespace A037225

/-- `A232626(Δ[n²])` -/
def P9591654352359990341.Spec : Prop :=
  ∀ n, P9591654352359990341.a n = A037225 n

end A037225

/-! ## A037225.P1728602969764997606

`A325596(Δ[n²])`
-/

namespace A037225.P1728602969764997606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325596 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P1728602969764997606

namespace A037225

/-- `A325596(Δ[n²])` -/
def P1728602969764997606.Spec : Prop :=
  ∀ n, P1728602969764997606.a n = A037225 n

end A037225

/-! ## A037225.P14057436813541674921

`A326305(Δ[n²])`
-/

namespace A037225.P14057436813541674921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326305 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037225.P14057436813541674921

namespace A037225

/-- `A326305(Δ[n²])` -/
def P14057436813541674921.Spec : Prop :=
  ∀ n, P14057436813541674921.a n = A037225 n

end A037225

/-!
# A037226: a(n) = phi(2n+1) / multiplicative order of 2 mod 2n+1.

The programs for A037226, there is no canonical definition to state claims against.
-/

/-! ## A037226.P14069033088783702394

`A037225(n)/A002326(n)`
-/

namespace A037226.P14069033088783702394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A002326 n : ℚ)

end

end A037226.P14069033088783702394

/-! ## A037226.P1329043588706845359

`A000010(Δ[n²])/A002326(n)`
-/

namespace A037226.P1329043588706845359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / (A002326 n : ℚ)

end

end A037226.P1329043588706845359

/-! ## A037226.P3715402762755150047

`A062570(2*n+1)/A002326(n)`
-/

namespace A037226.P3715402762755150047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062570 (2 * n + 1) : ℚ) / (A002326 n : ℚ)

end

end A037226.P3715402762755150047

/-! ## A037226.P16025350984734860610

`A318622(Δ[n²])`
-/

namespace A037226.P16025350984734860610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318622 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037226.P16025350984734860610

/-! ## A037226.P1038906917112300492

`A037225(n)/A054703(Δ[n²])`
-/

namespace A037226.P1038906917112300492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A054703 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ)

end

end A037226.P1038906917112300492

/-! ## A037226.P10616594523208099653

`A037225(n)/A371531(Δ[n²])`
-/

namespace A037226.P10616594523208099653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A371531 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ)

end

end A037226.P10616594523208099653

/-! ## A037226.P17075448984554046979

`A037225(n)/A007733(2*n+1)`
-/

namespace A037226.P17075448984554046979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P17075448984554046979

/-! ## A037226.P5139355370881443590

`A000010(2*n+1)/A007733(2*n+1)`
-/

namespace A037226.P5139355370881443590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P5139355370881443590

/-! ## A037226.P8831280285620182186

`A000010(2*n+1)/A024222(2*(n+1))`
-/

namespace A037226.P8831280285620182186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A024222 (2 * (n + 1)) : ℚ)

end

end A037226.P8831280285620182186

/-! ## A037226.P1779473438593784342

`A000010(2*n+1)/A054703(2*n+1)`
-/

namespace A037226.P1779473438593784342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A054703 (2 * n + 1) : ℚ)

end

end A037226.P1779473438593784342

/-! ## A037226.P10525483336881947715

`A055035(2*n+1)/A007733(2*n+1)`
-/

namespace A037226.P10525483336881947715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055035 (2 * n + 1) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P10525483336881947715

/-! ## A037226.P4159496211840980832

`A062570(2*n+1)/A007733(2*n+1)`
-/

namespace A037226.P4159496211840980832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062570 (2 * n + 1) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P4159496211840980832

/-! ## A037226.P3389423668325449699

`gcd(A327813(2*n+1), A327816(2*n+1))`
-/

namespace A037226.P3389423668325449699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A327813 (2 * n + 1)) (A327816 (2 * n + 1))

end

end A037226.P3389423668325449699

/-! ## A037226.P5597825139909417786

`(A002088(2*n+1)-A002088(2*n))/A007733(2*n+1)`
-/

namespace A037226.P5597825139909417786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002088 (2 * n + 1) - A002088 (2 * n) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P5597825139909417786

/-! ## A037226.P12569399692220213403

`(A005728(2*n+1)-A005728(2*n))/A007733(2*n+1)`
-/

namespace A037226.P12569399692220213403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005728 (2 * n + 1) - A005728 (2 * n) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P12569399692220213403

/-! ## A037226.P11474413203190271026

`A000010(2*n+1)/(A204987(2*n+1)-1)`
-/

namespace A037226.P11474413203190271026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A204987 (2 * n + 1) - 1 : ℚ)

end

end A037226.P11474413203190271026

/-! ## A037226.P5388518663417699926

`A000010(2*n+1)/(A204979(2*n+1)-1)`
-/

namespace A037226.P5388518663417699926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A204979 (2 * n + 1) - 1 : ℚ)

end

end A037226.P5388518663417699926

/-! ## A037226.P2685877265673270276

`A093819(2*n+1)/A007733(2*n+1)`
-/

namespace A037226.P2685877265673270276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093819 (2 * n + 1) : ℚ) / (A007733 (2 * n + 1) : ℚ)

end

end A037226.P2685877265673270276

/-!
# A037227: If n = 2^m*k, k odd, then a(n) = 2*m+1.

The programs for A037227, the canonical program `A037227.P1481052513991100259` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037227 has offset 1).

The definition of A037227 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037227.P8050979717686571823

`2*val(n+1, 2)+1`
-/

namespace A037227.P8050979717686571823
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.valuation (n + 1) 2 + 1

end

end A037227.P8050979717686571823

namespace A037227

/-- `2*val(n+1, 2)+1` -/
def P8050979717686571823.Spec : Prop :=
  ∀ n, (P8050979717686571823.a n : ℤ) = A037227 (n + 1)

end A037227

/-! ## A037227.P6794924890796601188

`a(n-1)+(-1)^(n+1)*(a(floor((n+1)/2)-1)+1)` with `a(0)=1`
-/

namespace A037227.P6794924890796601188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (-1) ^ (n + 1) * (a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + 1)

end

end A037227.P6794924890796601188

namespace A037227

/-- `a(n-1)+(-1)^(n+1)*(a(floor((n+1)/2)-1)+1)` -/
def P6794924890796601188.Spec : Prop :=
  ∀ n, P6794924890796601188.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P15822696951622181282

`∑{d}[n+1, A069517(#)]`
-/

namespace A037227.P15822696951622181282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069517 d

end

end A037227.P15822696951622181282

namespace A037227

/-- `∑{d}[n+1, A069517(#)]` -/
def P15822696951622181282.Spec : Prop :=
  ∀ n, P15822696951622181282.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P1481052513991100259

`2*A007814(n+1)+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A037227

/-- `2*A007814(n+1)+1` -/
def P1481052513991100259.Spec : Prop :=
  ∀ n, P1481052513991100259.a n = A037227 (n + 1)

theorem P1481052513991100259.correct : P1481052513991100259.Spec := by
  intro n
  simp only [A037227, Nat.add_sub_cancel]

end A037227

/-! ## A037227.P17635035612971288835

`2*floor(A002487(n)/A002487(n+1))+1`
-/

namespace A037227.P17635035612971288835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(A002487 n : ℚ) / (A002487 (n + 1) : ℚ)⌋ + 1

end

end A037227.P17635035612971288835

namespace A037227

/-- `2*floor(A002487(n)/A002487(n+1))+1` -/
def P17635035612971288835.Spec : Prop :=
  ∀ n, P17635035612971288835.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P1083910739689342580

`(A002487(n)+A002487(n+2))/A002487(n+1)`
-/

namespace A037227.P1083910739689342580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002487 n + A002487 (n + 2) : ℚ) / (A002487 (n + 1) : ℚ)

end

end A037227.P1083910739689342580

namespace A037227

/-- `(A002487(n)+A002487(n+2))/A002487(n+1)` -/
def P1083910739689342580.Spec : Prop :=
  ∀ n, P1083910739689342580.a n = (A037227 (n + 1) : ℚ)

end A037227

/-! ## A037227.P15825021349327638189

`val((n+1)², 2)+1`
-/

namespace A037227.P15825021349327638189
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 1) ^ 2) 2 + 1

end

end A037227.P15825021349327638189

namespace A037227

/-- `val((n+1)², 2)+1` -/
def P15825021349327638189.Spec : Prop :=
  ∀ n, (P15825021349327638189.a n : ℤ) = A037227 (n + 1)

end A037227

/-! ## A037227.P7600243560151810861

`val(∑[4*n+2], 2)`
-/

namespace A037227.P7600243560151810861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A037227.P7600243560151810861

namespace A037227

/-- `val(∑[4*n+2], 2)` -/
def P7600243560151810861.Spec : Prop :=
  ∀ n, (P7600243560151810861.a n : ℤ) = A037227 (n + 1)

end A037227

/-! ## A037227.P11476892822157391882

`or(1, val((n+1)^4, 4))`
-/

namespace A037227.P11476892822157391882
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.valuation ((n + 1) ^ 4) 4)

end

end A037227.P11476892822157391882

namespace A037227

/-- `or(1, val((n+1)^4, 4))` -/
def P11476892822157391882.Spec : Prop :=
  ∀ n, (P11476892822157391882.a n : ℤ) = A037227 (n + 1)

end A037227

/-! ## A037227.P18055109209934463168

`xor(1, val((n+1)^4, 4))`
-/

namespace A037227.P18055109209934463168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (SequenceMachineLib.valuation ((n + 1) ^ 4) 4)

end

end A037227.P18055109209934463168

namespace A037227

/-- `xor(1, val((n+1)^4, 4))` -/
def P18055109209934463168.Spec : Prop :=
  ∀ n, (P18055109209934463168.a n : ℤ) = A037227 (n + 1)

end A037227

/-! ## A037227.P17197048532468221900

`log2(xor(n+1, -(n+1))²)-1`
-/

namespace A037227.P17197048532468221900
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.xor (n + 1 : ℤ) (-(n + 1 : ℤ)) ^ 2 : ℝ) - 1

end

end A037227.P17197048532468221900

namespace A037227

/-- `log2(xor(n+1, -(n+1))²)-1` -/
def P17197048532468221900.Spec : Prop :=
  ∀ n, P17197048532468221900.a n = (A037227 (n + 1) : ℝ)

end A037227

/-! ## A037227.P478140712525325889

`(a(floor((n-1)/2))+2)/a(n-1)` with `a(0)=1`
-/

namespace A037227.P478140712525325889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat + 2) / a (n - 1)

end

end A037227.P478140712525325889

namespace A037227

/-- `(a(floor((n-1)/2))+2)/a(n-1)` -/
def P478140712525325889.Spec : Prop :=
  ∀ n, P478140712525325889.a n = (A037227 (n + 1) : ℚ)

end A037227

/-! ## A037227.P10935220976855569656

`A336126(Δ[n²])`
-/

namespace A037227.P10935220976855569656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336126 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037227.P10935220976855569656

namespace A037227

/-- `A336126(Δ[n²])` -/
def P10935220976855569656.Spec : Prop :=
  ∀ n, P10935220976855569656.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P1307382498680073896

`log2(A059152(n))-1`
-/

namespace A037227.P1307382498680073896
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A059152 n : ℝ) - 1

end

end A037227.P1307382498680073896

namespace A037227

/-- `log2(A059152(n))-1` -/
def P1307382498680073896.Spec : Prop :=
  ∀ n, P1307382498680073896.a n = (A037227 (n + 1) : ℝ)

end A037227

/-! ## A037227.P8709328159328369496

`Δ[A178207(n)]-1`
-/

namespace A037227.P8709328159328369496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A037227.P8709328159328369496

namespace A037227

/-- `Δ[A178207(n)]-1` -/
def P8709328159328369496.Spec : Prop :=
  ∀ n, P8709328159328369496.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P7204906734789168713

`A366839(n+1)-1`
-/

namespace A037227.P7204906734789168713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366839 (n + 1) - 1

end

end A037227.P7204906734789168713

namespace A037227

/-- `A366839(n+1)-1` -/
def P7204906734789168713.Spec : Prop :=
  ∀ n, P7204906734789168713.a n = A037227 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7204906734789168713.correct : P7204906734789168713.Spec := by
  intro n
  simp only [A037227, Nat.add_sub_cancel, A037227.P7204906734789168713.a, A037227.P1481052513991100259.a, A007814, A007814.P13537437864234730737.a, A366839, A366839.P8593895561095689137.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037227

/-! ## A037227.P10971837518949857853

`(A059132(n)-1)/3`
-/

namespace A037227.P10971837518949857853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059132 n - 1 : ℚ) / 3

end

end A037227.P10971837518949857853

namespace A037227

/-- `(A059132(n)-1)/3` -/
def P10971837518949857853.Spec : Prop :=
  ∀ n, P10971837518949857853.a n = (A037227 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10971837518949857853.correct : P10971837518949857853.Spec := by
  intro n
  simp only [A037227, Nat.add_sub_cancel, A037227.P10971837518949857853.a, A037227.P1481052513991100259.a, A007814, A007814.P13537437864234730737.a, A059132, A059132.P10830951508121782954.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037227

/-! ## A037227.P14545691080473020433

`2*A085058(n)-3`
-/

namespace A037227.P14545691080473020433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085058 n - 3

end

end A037227.P14545691080473020433

namespace A037227

/-- `2*A085058(n)-3` -/
def P14545691080473020433.Spec : Prop :=
  ∀ n, P14545691080473020433.a n = A037227 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14545691080473020433.correct : P14545691080473020433.Spec := by
  intro n
  simp only [A037227, Nat.add_sub_cancel, A037227.P14545691080473020433.a, A037227.P1481052513991100259.a, A007814, A007814.P13537437864234730737.a, A085058, A085058.P14130226451424256143.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037227

/-! ## A037227.P11386813008381025175

`A005408(val(n+1, 2))`
-/

namespace A037227.P11386813008381025175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.valuation (n + 1) 2)

end

end A037227.P11386813008381025175

namespace A037227

/-- `A005408(val(n+1, 2))` -/
def P11386813008381025175.Spec : Prop :=
  ∀ n, P11386813008381025175.a n = A037227 (n + 1)

end A037227

/-! ## A037227.P7657268144960940995

`log2(A004171(val(n+1, 2)))`
-/

namespace A037227.P7657268144960940995
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A004171 (SequenceMachineLib.valuation (n + 1) 2) : ℝ)

end

end A037227.P7657268144960940995

namespace A037227

/-- `log2(A004171(val(n+1, 2)))` -/
def P7657268144960940995.Spec : Prop :=
  ∀ n, P7657268144960940995.a n = (A037227 (n + 1) : ℝ)

end A037227

/-!
# A037228: a(n) = phi(n) - pi(n).

The programs for A037228, the canonical program `A037228.P4220557198165153324` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037228 has offset 1).

The definition of A037228 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(n+1)-A000720(n+1)` (program `A037228.P4220557198165153324`, by `A037228.P4220557198165153324.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037228.P4220557198165153324

`A000010(n+1)-A000720(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A037228

/-- `A000010(n+1)-A000720(n+1)` -/
def P4220557198165153324.Spec : Prop :=
  ∀ n, P4220557198165153324.a n = A037228 (n + 1)

theorem P4220557198165153324.correct : P4220557198165153324.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel]

end A037228

/-! ## A037228.P5608142346891216880

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1-∑[∑{e}[1+n, #]!%2]`
-/

namespace A037228.P5608142346891216880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p) % 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1 - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ)

end

end A037228.P5608142346891216880

namespace A037228

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1-∑[∑{e}[1+n, #]!%2]` -/
def P5608142346891216880.Spec : Prop :=
  ∀ n, P5608142346891216880.a n = (A037228 (n + 1) : ℚ)

end A037228

/-! ## A037228.P1834324985582229325

`A000010(n+1)-∑[∑{p}[n+1, val(#, n+1)]]`
-/

namespace A037228.P1834324985582229325
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037228.P1834324985582229325

namespace A037228

/-- `A000010(n+1)-∑[∑{p}[n+1, val(#, n+1)]]` -/
def P1834324985582229325.Spec : Prop :=
  ∀ n, P1834324985582229325.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P12184975058098625312

`A039649(n+1)-1-∑[∑{p}[n+1, C(#, n+1)]]`
-/

namespace A037228.P12184975058098625312
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) - 1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037228.P12184975058098625312

namespace A037228

/-- `A039649(n+1)-1-∑[∑{p}[n+1, C(#, n+1)]]` -/
def P12184975058098625312.Spec : Prop :=
  ∀ n, P12184975058098625312.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P13851814217943602340

`A109606(n+1)+1-∑[C(n, ∏{e}[n+1, n*#])]`
-/

namespace A037228.P13851814217943602340
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (∏ p ∈ Nat.primeFactors (f2 n), n * Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) + 1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037228.P13851814217943602340

namespace A037228

/-- `A109606(n+1)+1-∑[C(n, ∏{e}[n+1, n*#])]` -/
def P13851814217943602340.Spec : Prop :=
  ∀ n, P13851814217943602340.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P3194800296141562822

`A121048(n+1)-(n+1)-∑[∑{p}[n+1, C(#, n+1)]]`
-/

namespace A037228.P3194800296141562822
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121048 (n + 1) - (n + 1 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037228.P3194800296141562822

namespace A037228

/-- `A121048(n+1)-(n+1)-∑[∑{p}[n+1, C(#, n+1)]]` -/
def P3194800296141562822.Spec : Prop :=
  ∀ n, P3194800296141562822.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P16599121637696198142

`n+1-A051953(n+1)-∑[C(n, ∏{e}[n+1, n*#])]`
-/

namespace A037228.P16599121637696198142
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (∏ p ∈ Nat.primeFactors (f2 n), n * Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A051953 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037228.P16599121637696198142

namespace A037228

/-- `n+1-A051953(n+1)-∑[C(n, ∏{e}[n+1, n*#])]` -/
def P16599121637696198142.Spec : Prop :=
  ∀ n, P16599121637696198142.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P13754268136630137953

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-A000720(n+1)`
-/

namespace A037228.P13754268136630137953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - (A000720 (n + 1) : ℚ)

end

end A037228.P13754268136630137953

namespace A037228

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-A000720(n+1)` -/
def P13754268136630137953.Spec : Prop :=
  ∀ n, P13754268136630137953.a n = (A037228 (n + 1) : ℚ)

end A037228

/-! ## A037228.P17448740494719774902

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∑[A010051(n+1)]`
-/

namespace A037228.P17448740494719774902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℤ) : ℚ)

end

end A037228.P17448740494719774902

namespace A037228

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∑[A010051(n+1)]` -/
def P17448740494719774902.Spec : Prop :=
  ∀ n, P17448740494719774902.a n = (A037228 (n + 1) : ℚ)

end A037228

/-! ## A037228.P14640982474332211780

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-(Δ[A002815(n)]-1)`
-/

namespace A037228.P14640982474332211780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002815 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - (f3 (n + 1) - f3 n - 1 : ℚ)

end

end A037228.P14640982474332211780

namespace A037228

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-(Δ[A002815(n)]-1)` -/
def P14640982474332211780.Spec : Prop :=
  ∀ n, P14640982474332211780.a n = (A037228 (n + 1) : ℚ)

end A037228

/-! ## A037228.P3119306260853577843

`Δ[A002088(n)]-A000720(n+1)`
-/

namespace A037228.P3119306260853577843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000720 (n + 1)

end

end A037228.P3119306260853577843

namespace A037228

/-- `Δ[A002088(n)]-A000720(n+1)` -/
def P3119306260853577843.Spec : Prop :=
  ∀ n, P3119306260853577843.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P17287753093387552741

`Δ[A005728(n)]-A000720(n+1)`
-/

namespace A037228.P17287753093387552741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000720 (n + 1)

end

end A037228.P17287753093387552741

namespace A037228

/-- `Δ[A005728(n)]-A000720(n+1)` -/
def P17287753093387552741.Spec : Prop :=
  ∀ n, P17287753093387552741.a n = A037228 (n + 1)

end A037228

/-! ## A037228.P15780900961467894869

`A048864(n+1)-A001221(n+1)`
-/

namespace A037228.P15780900961467894869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048864 (n + 1) - A001221 (n + 1)

end

end A037228.P15780900961467894869

namespace A037228

/-- `A048864(n+1)-A001221(n+1)` -/
def P15780900961467894869.Spec : Prop :=
  ∀ n, P15780900961467894869.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15780900961467894869.correct : P15780900961467894869.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P15780900961467894869.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A048864, A048864.P16915682539637834600.a, A003557, A003557.P6364735403900941810.a, A036997, A036997.P9898190539809888575.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P8293810685800652162

`A039649(n+1)-A036234(n+1)`
-/

namespace A037228.P8293810685800652162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) - A036234 (n + 1)

end

end A037228.P8293810685800652162

namespace A037228

/-- `A039649(n+1)-A036234(n+1)` -/
def P8293810685800652162.Spec : Prop :=
  ∀ n, P8293810685800652162.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8293810685800652162.correct : P8293810685800652162.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P8293810685800652162.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A036234, A036234.P2906282677021386800.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P3204421496186957630

`A062298(n+1)-A051953(n+1)`
-/

namespace A037228.P3204421496186957630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (n + 1) - A051953 (n + 1)

end

end A037228.P3204421496186957630

namespace A037228

/-- `A062298(n+1)-A051953(n+1)` -/
def P3204421496186957630.Spec : Prop :=
  ∀ n, P3204421496186957630.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3204421496186957630.correct : P3204421496186957630.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P3204421496186957630.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A051953, A051953.P11179276897610979764.a, A062298, A062298.P8226643735375377344.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P7818083652870868852

`A077150(n+1)-A060208(n+1)`
-/

namespace A037228.P7818083652870868852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077150 (n + 1) - A060208 (n + 1)

end

end A037228.P7818083652870868852

namespace A037228

/-- `A077150(n+1)-A060208(n+1)` -/
def P7818083652870868852.Spec : Prop :=
  ∀ n, P7818083652870868852.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7818083652870868852.correct : P7818083652870868852.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P7818083652870868852.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A060208, A060208.P7183975736576041079.a, A077150, A077150.P11374106053638200958.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P18222288263640321862

`A061468(n+1)-A082514(n+1)`
-/

namespace A037228.P18222288263640321862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061468 (n + 1) - A082514 (n + 1)

end

end A037228.P18222288263640321862

namespace A037228

/-- `A061468(n+1)-A082514(n+1)` -/
def P18222288263640321862.Spec : Prop :=
  ∀ n, P18222288263640321862.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18222288263640321862.correct : P18222288263640321862.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P18222288263640321862.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A061468, A061468.P5735709615131522244.a, A082514, A082514.P13229630575248176506.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P11670988754890829209

`A063070(n+1)-A082513(n+1)`
-/

namespace A037228.P11670988754890829209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063070 (n + 1) - A082513 (n + 1)

end

end A037228.P11670988754890829209

namespace A037228

/-- `A063070(n+1)-A082513(n+1)` -/
def P11670988754890829209.Spec : Prop :=
  ∀ n, P11670988754890829209.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11670988754890829209.correct : P11670988754890829209.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P11670988754890829209.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A063070, A063070.P5416196495209204381.a, A082513, A082513.P14151738527547448767.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P8123356914219364626

`A152993(n+1)-A045763(n+1)`
-/

namespace A037228.P8123356914219364626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152993 (n + 1) - A045763 (n + 1)

end

end A037228.P8123356914219364626

namespace A037228

/-- `A152993(n+1)-A045763(n+1)` -/
def P8123356914219364626.Spec : Prop :=
  ∀ n, P8123356914219364626.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8123356914219364626.correct : P8123356914219364626.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P8123356914219364626.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A045763, A045763.P9156243808986750239.a, A152993, A152993.P5731568849682305493.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-! ## A037228.P17562948698367349089

`A152992(n+1)-A046520(n+1)`
-/

namespace A037228.P17562948698367349089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152992 (n + 1) - A046520 (n + 1)

end

end A037228.P17562948698367349089

namespace A037228

/-- `A152992(n+1)-A046520(n+1)` -/
def P17562948698367349089.Spec : Prop :=
  ∀ n, P17562948698367349089.a n = A037228 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17562948698367349089.correct : P17562948698367349089.Spec := by
  intro n
  simp only [A037228, Nat.add_sub_cancel, A037228.P17562948698367349089.a, A037228.P4220557198165153324.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A046520, A046520.P408125302691526791.a, A152992, A152992.P10206136984884417694.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A065608, A065608.P12445239359989980431.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037228

/-!
# A037229: Numbers k such that pi(k) >= phi(k).

The programs for A037229, there is no canonical definition to state claims against.
-/

/-! ## A037229.P9128348546541357657

`lt[A037228(n+1), 1]+1`
-/

namespace A037229.P9128348546541357657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037228 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A037229.P9128348546541357657

/-! ## A037229.P4045272221301229400

`A078769(∑[round(n^(1/6))])`
-/

namespace A037229.P4045272221301229400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) ^ ((1 : ℚ) / 6 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078769 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A037229.P4045272221301229400

/-! ## A037229.P11758638402181749930

`lt[A048848(abs(1-n)+1), n+1]`
-/

namespace A037229.P11758638402181749930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048848 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A037229.P11758638402181749930

/-! ## A037229.P3140633915990312902

`lt[A006093((n+1)*∏{p}[n+1, #-1/#]/∏{p}[n+1, #+1]), n+1]+1`
-/

namespace A037229.P3140633915990312902
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), ((p : ℚ) - 1 / (p : ℚ))) / ((∏ p ∈ Nat.primeFactors (f3 n), (p + 1) : ℕ) : ℚ))).toNat

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n + 1

end

end A037229.P3140633915990312902

/-! ## A037229.P15884525210556233558

`lt[A037228(A028310(n)), 1]`
-/

namespace A037229.P15884525210556233558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037228 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A037229.P15884525210556233558

/-!
# A037231: Primes which set a new record for length of Pratt certificate.

The programs for A037231, there is no canonical definition to state claims against.
-/

/-! ## A037231.P216050828639463690

`A000040(A244624(n))`
-/

namespace A037231.P216050828639463690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A244624 n).toNat

end

end A037231.P216050828639463690

/-! ## A037231.P8243730262587073162

`A008578(A244624(n)+1)`
-/

namespace A037231.P8243730262587073162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A244624 n + 1).toNat

end

end A037231.P8243730262587073162

/-! ## A037231.P13522610142536680380

`A182986(A244624(n)+1)`
-/

namespace A037231.P13522610142536680380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A244624 n + 1).toNat

end

end A037231.P13522610142536680380

/-! ## A037231.P11638626438194100818

`A158611(A244624(n)+2)`
-/

namespace A037231.P11638626438194100818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A244624 n + 2).toNat

end

end A037231.P11638626438194100818

/-! ## A037231.P1559039323324377696

`A006005(A244624(n))+A000007(n)`
-/

namespace A037231.P1559039323324377696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A244624 n).toNat + A000007 n

end

end A037231.P1559039323324377696

/-!
# A037234: a(n) = number of rings with n elements.

The programs for A037234, there is no canonical definition to state claims against.
-/

/-! ## A037234.P16933530470602499278

`A027623(n)%(2^n)`
-/

namespace A037234.P16933530470602499278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027623 n) (2 ^ n : ℤ)

end

end A037234.P16933530470602499278

/-! ## A037234.P9257336193548405565

`A027623(n)-A000007(n)`
-/

namespace A037234.P9257336193548405565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 n - A000007 n

end

end A037234.P9257336193548405565

/-! ## A037234.P4111702257034296429

`A027623(n)-A088157(n)`
-/

namespace A037234.P4111702257034296429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 n - A088157 n

end

end A037234.P4111702257034296429

/-! ## A037234.P14233186659699538072

`A027623(n)-A112315(n)`
-/

namespace A037234.P14233186659699538072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 n - A112315 n

end

end A037234.P14233186659699538072

/-! ## A037234.P6742005470097212828

`A027623(n)-A112316(n)`
-/

namespace A037234.P6742005470097212828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 n - A112316 n

end

end A037234.P6742005470097212828

/-!
# A037235: a(n) = n*(2*n^2 - 3*n + 4)/3.

The programs for A037235, the canonical program `A037235.P13056897289140002525` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037235 has offset 0).

The definition of A037235 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²-3*n+4)/3` (program `A037235.P14138912741031423922`, by `A037235.P14138912741031423922.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037235.P4148850555125297222

`ogf((x+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A037235.P4148850555125297222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 3] [1, -4, 6, -4, 1] n

end

end A037235.P4148850555125297222

namespace A037235

/-- `ogf((x+3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P4148850555125297222.Spec : Prop :=
  ∀ n, P4148850555125297222.a n = A037235 n

/-- Found by the tactic `generating_function`. -/
theorem P4148850555125297222.correct : P4148850555125297222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037235, Nat.add_sub_cancel, A037235.P4148850555125297222.a, A037235.P13056897289140002525.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037235

/-! ## A037235.P14138912741031423922

`n*(2*n²-3*n+4)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A037235.P14138912741031423922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * n ^ 2 : ℤ) - (3 * n : ℤ) + 4) : ℚ) / 3

end

end A037235.P14138912741031423922

namespace A037235

/-- `n*(2*n²-3*n+4)/3` -/
def P14138912741031423922.Spec : Prop :=
  ∀ n, P14138912741031423922.a n = (A037235 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14138912741031423922.correct : P14138912741031423922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A037235, Nat.add_sub_cancel, A037235.P14138912741031423922.a, A037235.P13056897289140002525.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A037235, Nat.add_sub_cancel, A037235.P14138912741031423922.a, A037235.P13056897289140002525.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A037235

/-! ## A037235.P13056897289140002525

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=13`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037235

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13056897289140002525.Spec : Prop :=
  ∀ n, P13056897289140002525.a n = A037235 n

theorem P13056897289140002525.correct : P13056897289140002525.Spec := by
  intro n
  simp only [A037235]

end A037235

/-! ## A037235.P1283687288996739563

`4*C(n, 3)+n²`
-/

namespace A037235.P1283687288996739563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose n 3 + n ^ 2

end

end A037235.P1283687288996739563

namespace A037235

/-- `4*C(n, 3)+n²` -/
def P1283687288996739563.Spec : Prop :=
  ∀ n, (P1283687288996739563.a n : ℤ) = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1283687288996739563.correct : P1283687288996739563.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P1283687288996739563.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P14619480204429932997

`C(2*n, 3)/2+n`
-/

namespace A037235.P14619480204429932997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) 3 : ℚ) / 2 + (n : ℚ)

end

end A037235.P14619480204429932997

namespace A037235

/-- `C(2*n, 3)/2+n` -/
def P14619480204429932997.Spec : Prop :=
  ∀ n, P14619480204429932997.a n = (A037235 n : ℚ)

end A037235

/-! ## A037235.P790381625970618493

`Δ[(n-1)*C(n, 3)]+n`
-/

namespace A037235.P790381625970618493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.choose n 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A037235.P790381625970618493

namespace A037235

/-- `Δ[(n-1)*C(n, 3)]+n` -/
def P790381625970618493.Spec : Prop :=
  ∀ n, P790381625970618493.a n = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P790381625970618493.correct : P790381625970618493.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P790381625970618493.f1, A037235.P790381625970618493.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P13254145717265124781

`∑[∑[a(n-1)+4]]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A037235.P13254145717265124781
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037235.P13254145717265124781

namespace A037235

/-- `∑[∑[a(n-1)+4]]` -/
def P13254145717265124781.Spec : Prop :=
  ∀ n, (P13254145717265124781.a n : ℤ) = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13254145717265124781.correct : P13254145717265124781.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P13254145717265124781.f2, A037235.P13254145717265124781.f1, A037235.P13254145717265124781.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P12529728448540317409

`∑[2*n²]-C(2*n, 2)`
-/

namespace A037235.P12529728448540317409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose (2 * n) 2 : ℤ)

end

end A037235.P12529728448540317409

namespace A037235

/-- `∑[2*n²]-C(2*n, 2)` -/
def P12529728448540317409.Spec : Prop :=
  ∀ n, P12529728448540317409.a n = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12529728448540317409.correct : P12529728448540317409.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P12529728448540317409.f1, A037235.P12529728448540317409.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P11627531097221564663

`∑[∑[ogf((x+3x^3)/(1-2x+x^2))]]`
-/

namespace A037235.P11627531097221564663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037235.P11627531097221564663

namespace A037235

/-- `∑[∑[ogf((x+3x^3)/(1-2x+x^2))]]` -/
def P11627531097221564663.Spec : Prop :=
  ∀ n, P11627531097221564663.a n = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11627531097221564663.correct : P11627531097221564663.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P11627531097221564663.f2, A037235.P11627531097221564663.f1, A037235.P11627531097221564663.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P15886410785058223932

`4*C(n, 3)+2*C(n, 2)+n`
-/

namespace A037235.P15886410785058223932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose n 3 + 2 * Nat.choose n 2 + n

end

end A037235.P15886410785058223932

namespace A037235

/-- `4*C(n, 3)+2*C(n, 2)+n` -/
def P15886410785058223932.Spec : Prop :=
  ∀ n, (P15886410785058223932.a n : ℤ) = A037235 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15886410785058223932.correct : P15886410785058223932.Spec := by
  sequence_tactic Tactics.offset_window_closers [A037235] [A037235.P15886410785058223932.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P2935131417496371723

`a(n-1)+2*(n-1)²+1` with `a(0)=0`
-/

namespace A037235.P2935131417496371723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 2 * ((n : ℤ) - 1) ^ 2 + 1

end

end A037235.P2935131417496371723

namespace A037235

/-- `a(n-1)+2*(n-1)²+1` -/
def P2935131417496371723.Spec : Prop :=
  ∀ n, P2935131417496371723.a n = A037235 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2935131417496371723.correct : P2935131417496371723.Spec := by
  sequence_tactic Tactics.keepers_merged [A037235] [A037235.P2935131417496371723.a, A037235.P13056897289140002525.a] []

end A037235

/-! ## A037235.P900574229224385411

`floor(A161712(n)/2)`
-/

namespace A037235.P900574229224385411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161712 n : ℚ) / 2⌋

end

end A037235.P900574229224385411

namespace A037235

/-- `floor(A161712(n)/2)` -/
def P900574229224385411.Spec : Prop :=
  ∀ n, P900574229224385411.a n = A037235 n

end A037235

/-! ## A037235.P7391219638325079829

`A146298(n)+2*n`
-/

namespace A037235.P7391219638325079829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146298 n + (2 * n : ℤ)

end

end A037235.P7391219638325079829

namespace A037235

/-- `A146298(n)+2*n` -/
def P7391219638325079829.Spec : Prop :=
  ∀ n, P7391219638325079829.a n = A037235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7391219638325079829.correct : P7391219638325079829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037235] [A037235.P7391219638325079829.a, A037235.P13056897289140002525.a] [A146298, A146298.P11485159301145568755.a, A000292, A000292.P18322089543142633594.a, A000578, A000578.P12162961755414704816.a]

end A037235

/-! ## A037235.P17689286229757288808

`Δ[A103290(n)]-n²`
-/

namespace A037235.P17689286229757288808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n ^ 2 : ℤ)

end

end A037235.P17689286229757288808

namespace A037235

/-- `Δ[A103290(n)]-n²` -/
def P17689286229757288808.Spec : Prop :=
  ∀ n, P17689286229757288808.a n = A037235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17689286229757288808.correct : P17689286229757288808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037235] [A037235.P17689286229757288808.f1, A037235.P17689286229757288808.a, A037235.P13056897289140002525.a] [A103290, A103290.P8332542490144600548.a]

end A037235

/-! ## A037235.P6765323107066872455

`∑[C(A004275(n), 2)+n]`
-/

namespace A037235.P6765323107066872455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004275 n).toNat 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037235.P6765323107066872455

namespace A037235

/-- `∑[C(A004275(n), 2)+n]` -/
def P6765323107066872455.Spec : Prop :=
  ∀ n, (P6765323107066872455.a n : ℤ) = A037235 n

end A037235

/-! ## A037235.P11157713225333299605

`n/3*A236257(n+1)`
-/

namespace A037235.P11157713225333299605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A236257 (n + 1) : ℚ)

end

end A037235.P11157713225333299605

namespace A037235

/-- `n/3*A236257(n+1)` -/
def P11157713225333299605.Spec : Prop :=
  ∀ n, P11157713225333299605.a n = (A037235 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11157713225333299605.correct : P11157713225333299605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A037235, Nat.add_sub_cancel, A037235.P11157713225333299605.a, A037235.P13056897289140002525.a, A236257, A236257.P10668576513151047033.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A037235, Nat.add_sub_cancel, A037235.P11157713225333299605.a, A037235.P13056897289140002525.a, A236257, A236257.P10668576513151047033.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A037235

/-! ## A037235.P3779787196632671104

`A007290(n)+A006527(n)`
-/

namespace A037235.P3779787196632671104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007290 n + A006527 n

end

end A037235.P3779787196632671104

namespace A037235

/-- `A007290(n)+A006527(n)` -/
def P3779787196632671104.Spec : Prop :=
  ∀ n, P3779787196632671104.a n = A037235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3779787196632671104.correct : P3779787196632671104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037235] [A037235.P3779787196632671104.a, A037235.P13056897289140002525.a] [A006527, A006527.P9716304181650537426.a, A007290, A007290.P9295456119697579818.a]

end A037235

/-! ## A037235.P9571302234776834249

`A060354(n)+A005581(n)`
-/

namespace A037235.P9571302234776834249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060354 n + A005581 n

end

end A037235.P9571302234776834249

namespace A037235

/-- `A060354(n)+A005581(n)` -/
def P9571302234776834249.Spec : Prop :=
  ∀ n, P9571302234776834249.a n = A037235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9571302234776834249.correct : P9571302234776834249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037235] [A037235.P9571302234776834249.a, A037235.P13056897289140002525.a] [A005581, A005581.P11014497433873413039.a, A060354, A060354.P5541652509067826457.a]

end A037235

/-! ## A037235.P11321435401825585822

`A135503(n)+A050407(n)`
-/

namespace A037235.P11321435401825585822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135503 n + A050407 n

end

end A037235.P11321435401825585822

namespace A037235

/-- `A135503(n)+A050407(n)` -/
def P11321435401825585822.Spec : Prop :=
  ∀ n, P11321435401825585822.a n = A037235 n

end A037235

/-! ## A037235.P14992593591401341747

`A006331(n)-A000384(n)`
-/

namespace A037235.P14992593591401341747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 n - A000384 n

end

end A037235.P14992593591401341747

namespace A037235

/-- `A006331(n)-A000384(n)` -/
def P14992593591401341747.Spec : Prop :=
  ∀ n, P14992593591401341747.a n = A037235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14992593591401341747.correct : P14992593591401341747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037235] [A037235.P14992593591401341747.a, A037235.P13056897289140002525.a] [A000384, A000384.P5392390561999168282.a, A006331, A006331.P17861476964948562924.a]

end A037235

/-!
# A037236: Expansion of (3+2*x^2)/(1-x)^4.

The programs for A037236, the canonical program `A037236.P7771006786247151192` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037236 has offset 0).

The definition of A037236 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+2x^2)/(1-4x+6x^2-4x^3+x^4))` (program `A037236.P7771006786247151192`, by `A037236.P7771006786247151192.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037236.P7771006786247151192

`ogf((3+2x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037236

/-- `ogf((3+2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P7771006786247151192.Spec : Prop :=
  ∀ n, P7771006786247151192.a n = A037236 n

theorem P7771006786247151192.correct : P7771006786247151192.Spec := by
  intro n
  simp only [A037236]

end A037236

/-! ## A037236.P1191339417620234501

`(n+1)*(5*n²+13*n+18)/6`
-/

namespace A037236.P1191339417620234501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (5 * n ^ 2 + 13 * n + 18) : ℚ) / 6

end

end A037236.P1191339417620234501

namespace A037236

/-- `(n+1)*(5*n²+13*n+18)/6` -/
def P1191339417620234501.Spec : Prop :=
  ∀ n, P1191339417620234501.a n = (A037236 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1191339417620234501.correct : P1191339417620234501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037236, Nat.add_sub_cancel, A037236.P1191339417620234501.a, A037236.P7771006786247151192.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037236

/-! ## A037236.P1227965196782982956

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=12, a(2)=32, a(3)=68`
-/

namespace A037236.P1227965196782982956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 12, 32, 68] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A037236.P1227965196782982956

namespace A037236

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1227965196782982956.Spec : Prop :=
  ∀ n, P1227965196782982956.a n = A037236 n

/-- Found by the tactic `generating_function`. -/
theorem P1227965196782982956.correct : P1227965196782982956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037236, Nat.add_sub_cancel, A037236.P1227965196782982956.a, A037236.P7771006786247151192.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037236

/-! ## A037236.P2359024361825866240

`∑[∑[5+a(n-1)]]` with `a(0)=3, a(1)=6`
-/

namespace A037236.P2359024361825866240
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n f2 =>
  5 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P2359024361825866240

namespace A037236

/-- `∑[∑[5+a(n-1)]]` -/
def P2359024361825866240.Spec : Prop :=
  ∀ n, (P2359024361825866240.a n : ℤ) = A037236 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2359024361825866240.correct : P2359024361825866240.Spec := by
  sequence_tactic Tactics.offset_window_closers [A037236] [A037236.P2359024361825866240.f2, A037236.P2359024361825866240.f1, A037236.P2359024361825866240.a, A037236.P7771006786247151192.a] []

end A037236

/-! ## A037236.P17336644263500631819

`∑[∑[record[lcm(2, n)+3]+n]]`
-/

namespace A037236.P17336644263500631819
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P17336644263500631819

namespace A037236

/-- `∑[∑[record[lcm(2, n)+3]+n]]` -/
def P17336644263500631819.Spec : Prop :=
  ∀ n, (P17336644263500631819.a n : ℤ) = A037236 n

end A037236

/-! ## A037236.P1552428287826310310

`∑[∑[ogf((3+2x^2)/(1-2x+x^2))]]`
-/

namespace A037236.P1552428287826310310
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 2] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P1552428287826310310

namespace A037236

/-- `∑[∑[ogf((3+2x^2)/(1-2x+x^2))]]` -/
def P1552428287826310310.Spec : Prop :=
  ∀ n, P1552428287826310310.a n = A037236 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1552428287826310310.correct : P1552428287826310310.Spec := by
  sequence_tactic Tactics.keepers_merged [A037236] [A037236.P1552428287826310310.f2, A037236.P1552428287826310310.f1, A037236.P1552428287826310310.a, A037236.P7771006786247151192.a] []

end A037236

/-! ## A037236.P11846489631873230887

`∑[2-∑[a(n-1)-5]]` with `a(0)=-1`
-/

namespace A037236.P11846489631873230887
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  f2 (n - 1) - 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P11846489631873230887

namespace A037236

/-- `∑[2-∑[a(n-1)-5]]` -/
def P11846489631873230887.Spec : Prop :=
  ∀ n, P11846489631873230887.a n = A037236 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11846489631873230887.correct : P11846489631873230887.Spec := by
  sequence_tactic Tactics.keepers_merged [A037236] [A037236.P11846489631873230887.f2, A037236.P11846489631873230887.f1, A037236.P11846489631873230887.a, A037236.P7771006786247151192.a] []

end A037236

/-! ## A037236.P1779263089910489264

`(n+1)^3-∑[C(n, 2)-2]`
-/

namespace A037236.P1779263089910489264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P1779263089910489264

namespace A037236

/-- `(n+1)^3-∑[C(n, 2)-2]` -/
def P1779263089910489264.Spec : Prop :=
  ∀ n, P1779263089910489264.a n = A037236 n

/-- Found by the tactic `generating_function`. -/
theorem P1779263089910489264.correct : P1779263089910489264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037236, Nat.add_sub_cancel, A037236.P1779263089910489264.f1, A037236.P1779263089910489264.a, A037236.P7771006786247151192.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037236

/-! ## A037236.P17526352565525657947

`(n+1)^3-C(n+1, 3)+2*(n+1)`
-/

namespace A037236.P17526352565525657947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) - (Nat.choose (n + 1) 3 : ℤ) + (2 * (n + 1) : ℤ)

end

end A037236.P17526352565525657947

namespace A037236

/-- `(n+1)^3-C(n+1, 3)+2*(n+1)` -/
def P17526352565525657947.Spec : Prop :=
  ∀ n, P17526352565525657947.a n = A037236 n

/-- Found by the tactic `generating_function`. -/
theorem P17526352565525657947.correct : P17526352565525657947.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037236, Nat.add_sub_cancel, A037236.P17526352565525657947.a, A037236.P7771006786247151192.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037236

/-! ## A037236.P631954329121984390

`A164845(n)+∑[n²]`
-/

namespace A037236.P631954329121984390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164845 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037236.P631954329121984390

namespace A037236

/-- `A164845(n)+∑[n²]` -/
def P631954329121984390.Spec : Prop :=
  ∀ n, P631954329121984390.a n = A037236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P631954329121984390.correct : P631954329121984390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037236] [A037236.P631954329121984390.f1, A037236.P631954329121984390.a, A037236.P7771006786247151192.a] [A164845, A164845.P13832473183565845302.a]

end A037236

/-! ## A037236.P3896804805011476779

`∑[A192136(n+1)+1]`
-/

namespace A037236.P3896804805011476779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192136 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P3896804805011476779

namespace A037236

/-- `∑[A192136(n+1)+1]` -/
def P3896804805011476779.Spec : Prop :=
  ∀ n, P3896804805011476779.a n = A037236 n

end A037236

/-! ## A037236.P16192547619885042093

`∑[A000566(n+1)+2]`
-/

namespace A037236.P16192547619885042093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P16192547619885042093

namespace A037236

/-- `∑[A000566(n+1)+2]` -/
def P16192547619885042093.Spec : Prop :=
  ∀ n, P16192547619885042093.a n = A037236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16192547619885042093.correct : P16192547619885042093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037236] [A037236.P16192547619885042093.f1, A037236.P16192547619885042093.a, A037236.P7771006786247151192.a] [A000566, A000566.P16729495925051193587.a]

end A037236

/-! ## A037236.P9384369727248758592

`A203551(n+1)+1+n`
-/

namespace A037236.P9384369727248758592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203551 (n + 1) + 1 + (n : ℤ)

end

end A037236.P9384369727248758592

namespace A037236

/-- `A203551(n+1)+1+n` -/
def P9384369727248758592.Spec : Prop :=
  ∀ n, P9384369727248758592.a n = A037236 n

end A037236

/-! ## A037236.P8326989594102725271

`A033994(n+1)+∑[1-n]`
-/

namespace A037236.P8326989594102725271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033994 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037236.P8326989594102725271

namespace A037236

/-- `A033994(n+1)+∑[1-n]` -/
def P8326989594102725271.Spec : Prop :=
  ∀ n, P8326989594102725271.a n = A037236 n

end A037236

/-! ## A037236.P12123010892841862224

`A162148(n)+(n+1)*(n+3)`
-/

namespace A037236.P12123010892841862224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + ((n + 1) * (n + 3) : ℤ)

end

end A037236.P12123010892841862224

namespace A037236

/-- `A162148(n)+(n+1)*(n+3)` -/
def P12123010892841862224.Spec : Prop :=
  ∀ n, P12123010892841862224.a n = A037236 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12123010892841862224.correct : P12123010892841862224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037236, Nat.add_sub_cancel, A037236.P12123010892841862224.a, A037236.P7771006786247151192.a, A162148, A162148.P5430377255311413739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, 0, 2] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A037236

/-! ## A037236.P5344994522198295167

`∑[∑[A016861(n)]+1]+n+1`
-/

namespace A037236.P5344994522198295167
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A037236.P5344994522198295167

namespace A037236

/-- `∑[∑[A016861(n)]+1]+n+1` -/
def P5344994522198295167.Spec : Prop :=
  ∀ n, P5344994522198295167.a n = A037236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5344994522198295167.correct : P5344994522198295167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037236] [A037236.P5344994522198295167.f2, A037236.P5344994522198295167.f1, A037236.P5344994522198295167.a, A037236.P7771006786247151192.a] [A016861, A016861.P12760207785627616280.a]

end A037236

/-! ## A037236.P16175464201931209331

`∑[∑[A016873(n)]-n]+n+1`
-/

namespace A037236.P16175464201931209331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A037236.P16175464201931209331

namespace A037236

/-- `∑[∑[A016873(n)]-n]+n+1` -/
def P16175464201931209331.Spec : Prop :=
  ∀ n, P16175464201931209331.a n = A037236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16175464201931209331.correct : P16175464201931209331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037236] [A037236.P16175464201931209331.f2, A037236.P16175464201931209331.f1, A037236.P16175464201931209331.a, A037236.P7771006786247151192.a] [A016873, A016873.P366335242068170250.a]

end A037236

/-! ## A037236.P8609813457203047860

`abs(n²-∑[∑[A016885(n)]])-n`
-/

namespace A037236.P8609813457203047860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j| - (n : ℤ)

end

end A037236.P8609813457203047860

namespace A037236

/-- `abs(n²-∑[∑[A016885(n)]])-n` -/
def P8609813457203047860.Spec : Prop :=
  ∀ n, P8609813457203047860.a n = A037236 n

end A037236

/-! ## A037236.P13050669839426815988

`A062748(n)+A016061(n)`
-/

namespace A037236.P13050669839426815988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062748 n + A016061 n

end

end A037236.P13050669839426815988

namespace A037236

/-- `A062748(n)+A016061(n)` -/
def P13050669839426815988.Spec : Prop :=
  ∀ n, P13050669839426815988.a n = A037236 n

end A037236

/-! ## A037236.P6212213947593596187

`A322595(n)+A006003(n)`
-/

namespace A037236.P6212213947593596187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322595 n + A006003 n

end

end A037236.P6212213947593596187

namespace A037236

/-- `A322595(n)+A006003(n)` -/
def P6212213947593596187.Spec : Prop :=
  ∀ n, P6212213947593596187.a n = A037236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6212213947593596187.correct : P6212213947593596187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037236] [A037236.P6212213947593596187.a, A037236.P7771006786247151192.a] [A006003, A006003.P11212673743670392388.a, A322595, A322595.P15065717354503420171.a]

end A037236

/-!
# A037237: Expansion of (3 + x^2) / (1 - x)^4.

The programs for A037237, the canonical program `A037237.P1349574544955953072` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037237 has offset 0).

The definition of A037237 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+x^2)/(1-4x+6x^2-4x^3+x^4))` (program `A037237.P1349574544955953072`, by `A037237.P1349574544955953072.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037237.P1349574544955953072

`ogf((3+x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037237

/-- `ogf((3+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1349574544955953072.Spec : Prop :=
  ∀ n, P1349574544955953072.a n = A037237 n

theorem P1349574544955953072.correct : P1349574544955953072.Spec := by
  intro n
  simp only [A037237]

end A037237

/-! ## A037237.P15262856037652352674

`(n+1)*(2*n²+7*n+9)/3`
-/

namespace A037237.P15262856037652352674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * n ^ 2 + 7 * n + 9) : ℚ) / 3

end

end A037237.P15262856037652352674

namespace A037237

/-- `(n+1)*(2*n²+7*n+9)/3` -/
def P15262856037652352674.Spec : Prop :=
  ∀ n, P15262856037652352674.a n = (A037237 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15262856037652352674.correct : P15262856037652352674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P15262856037652352674.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P7909188683932824269

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=12, a(2)=31, a(3)=64`
-/

namespace A037237.P7909188683932824269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 12, 31, 64] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A037237.P7909188683932824269

namespace A037237

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P7909188683932824269.Spec : Prop :=
  ∀ n, P7909188683932824269.a n = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P7909188683932824269.correct : P7909188683932824269.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P7909188683932824269.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P2174302449556380211

`∑[∑[record[xor(3, n)]]-n]`
-/

namespace A037237.P2174302449556380211
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P2174302449556380211

namespace A037237

/-- `∑[∑[record[xor(3, n)]]-n]` -/
def P2174302449556380211.Spec : Prop :=
  ∀ n, P2174302449556380211.a n = A037237 n

end A037237

/-! ## A037237.P12519443873622164323

`∑[or(1, 2*(n+1)²)]`
-/

namespace A037237.P12519443873622164323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * (n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P12519443873622164323

namespace A037237

/-- `∑[or(1, 2*(n+1)²)]` -/
def P12519443873622164323.Spec : Prop :=
  ∀ n, (P12519443873622164323.a n : ℤ) = A037237 n

end A037237

/-! ## A037237.P10930234439985486499

`∑[∑[xor(2, 4*n)]+1]`
-/

namespace A037237.P10930234439985486499
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P10930234439985486499

namespace A037237

/-- `∑[∑[xor(2, 4*n)]+1]` -/
def P10930234439985486499.Spec : Prop :=
  ∀ n, (P10930234439985486499.a n : ℤ) = A037237 n

end A037237

/-! ## A037237.P9858924344411741187

`∑[∑[a(n-1)+4]]` with `a(0)=3, a(1)=6`
-/

namespace A037237.P9858924344411741187
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P9858924344411741187

namespace A037237

/-- `∑[∑[a(n-1)+4]]` -/
def P9858924344411741187.Spec : Prop :=
  ∀ n, (P9858924344411741187.a n : ℤ) = A037237 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9858924344411741187.correct : P9858924344411741187.Spec := by
  sequence_tactic Tactics.offset_window_closers [A037237] [A037237.P9858924344411741187.f2, A037237.P9858924344411741187.f1, A037237.P9858924344411741187.a, A037237.P1349574544955953072.a] []

end A037237

/-! ## A037237.P3180443281443456969

`∑[∑[ogf((3+x^2)/(1-2x+x^2))]]`
-/

namespace A037237.P3180443281443456969
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P3180443281443456969

namespace A037237

/-- `∑[∑[ogf((3+x^2)/(1-2x+x^2))]]` -/
def P3180443281443456969.Spec : Prop :=
  ∀ n, P3180443281443456969.a n = A037237 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3180443281443456969.correct : P3180443281443456969.Spec := by
  sequence_tactic Tactics.keepers_merged [A037237] [A037237.P3180443281443456969.f2, A037237.P3180443281443456969.f1, A037237.P3180443281443456969.a, A037237.P1349574544955953072.a] []

end A037237

/-! ## A037237.P5183910293032109010

`∑[C(2*n+3, 2)]-∑[n]`
-/

namespace A037237.P5183910293032109010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 3) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A037237.P5183910293032109010

namespace A037237

/-- `∑[C(2*n+3, 2)]-∑[n]` -/
def P5183910293032109010.Spec : Prop :=
  ∀ n, P5183910293032109010.a n = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P5183910293032109010.correct : P5183910293032109010.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P5183910293032109010.f1, A037237.P5183910293032109010.f2, A037237.P5183910293032109010.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P1204970272608077698

`∑[round(2/acot((n+1)²))]+n`
-/

namespace A037237.P1204970272608077698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / SequenceMachineLib.acot ((n + 1) ^ 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A037237.P1204970272608077698

namespace A037237

/-- `∑[round(2/acot((n+1)²))]+n` -/
def P1204970272608077698.Spec : Prop :=
  ∀ n, P1204970272608077698.a n = A037237 n

end A037237

/-! ## A037237.P4951222925350714270

`∑[1-∑[a(n-1)-4]]` with `a(0)=-2`
-/

namespace A037237.P4951222925350714270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f2 =>
  f2 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037237.P4951222925350714270

namespace A037237

/-- `∑[1-∑[a(n-1)-4]]` -/
def P4951222925350714270.Spec : Prop :=
  ∀ n, P4951222925350714270.a n = A037237 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4951222925350714270.correct : P4951222925350714270.Spec := by
  sequence_tactic Tactics.keepers_merged [A037237] [A037237.P4951222925350714270.f2, A037237.P4951222925350714270.f1, A037237.P4951222925350714270.a, A037237.P1349574544955953072.a] []

end A037237

/-! ## A037237.P1369953454401994741

`4*C(n+3, 3)-(n+1)²`
-/

namespace A037237.P1369953454401994741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 3) 3 : ℤ) - ((n + 1) ^ 2 : ℤ)

end

end A037237.P1369953454401994741

namespace A037237

/-- `4*C(n+3, 3)-(n+1)²` -/
def P1369953454401994741.Spec : Prop :=
  ∀ n, P1369953454401994741.a n = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P1369953454401994741.correct : P1369953454401994741.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P1369953454401994741.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P4764972205309319816

`∑[∑[record[lcm(2, n+1)]]]+n+1`
-/

namespace A037237.P4764972205309319816
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A037237.P4764972205309319816

namespace A037237

/-- `∑[∑[record[lcm(2, n+1)]]]+n+1` -/
def P4764972205309319816.Spec : Prop :=
  ∀ n, (P4764972205309319816.a n : ℤ) = A037237 n

end A037237

/-! ## A037237.P5358080779394319371

`∑[n+2]+∑[C(2*(n+1), 2)]`
-/

namespace A037237.P5358080779394319371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A037237.P5358080779394319371

namespace A037237

/-- `∑[n+2]+∑[C(2*(n+1), 2)]` -/
def P5358080779394319371.Spec : Prop :=
  ∀ n, (P5358080779394319371.a n : ℤ) = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P5358080779394319371.correct : P5358080779394319371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P5358080779394319371.f1, A037237.P5358080779394319371.f2, A037237.P5358080779394319371.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P9876533948581730562

`2*(n+1)²+a(n-1)+1` with `a(0)=3`
-/

namespace A037237.P9876533948581730562
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  2 * (n + 1) ^ 2 + (a (n - 1) + 1)

end

end A037237.P9876533948581730562

namespace A037237

/-- `2*(n+1)²+a(n-1)+1` -/
def P9876533948581730562.Spec : Prop :=
  ∀ n, (P9876533948581730562.a n : ℤ) = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P9876533948581730562.correct : P9876533948581730562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P9876533948581730562.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A037237

/-! ## A037237.P10135900770394766396

`Δ[(n+1)*C(n+2, 3)]+n+1`
-/

namespace A037237.P10135900770394766396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n + 1 : ℤ)

end

end A037237.P10135900770394766396

namespace A037237

/-- `Δ[(n+1)*C(n+2, 3)]+n+1` -/
def P10135900770394766396.Spec : Prop :=
  ∀ n, P10135900770394766396.a n = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P10135900770394766396.correct : P10135900770394766396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P10135900770394766396.f1, A037237.P10135900770394766396.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A037237

/-! ## A037237.P2453348543983651002

`a(n-1)+2*n*(n+2)+3` with `a(0)=3`
-/

namespace A037237.P2453348543983651002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (2 * (n * (n + 2)) + 3)

end

end A037237.P2453348543983651002

namespace A037237

/-- `a(n-1)+2*n*(n+2)+3` -/
def P2453348543983651002.Spec : Prop :=
  ∀ n, (P2453348543983651002.a n : ℤ) = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P2453348543983651002.correct : P2453348543983651002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P2453348543983651002.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A037237

/-! ## A037237.P5464196938781557899

`C(2*(n+2), 2*n+1)/2+n+1`
-/

namespace A037237.P5464196938781557899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 2)) (2 * n + 1) : ℚ) / 2 + (n + 1 : ℚ)

end

end A037237.P5464196938781557899

namespace A037237

/-- `C(2*(n+2), 2*n+1)/2+n+1` -/
def P5464196938781557899.Spec : Prop :=
  ∀ n, P5464196938781557899.a n = (A037237 n : ℚ)

end A037237

/-! ## A037237.P14422144067323442484

`(n+1)²+(n+1)²+a(n-1)+1` with `a(0)=3`
-/

namespace A037237.P14422144067323442484
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  (n + 1) ^ 2 + ((n + 1) ^ 2 + (a (n - 1) + 1))

end

end A037237.P14422144067323442484

namespace A037237

/-- `(n+1)²+(n+1)²+a(n-1)+1` -/
def P14422144067323442484.Spec : Prop :=
  ∀ n, (P14422144067323442484.a n : ℤ) = A037237 n

/-- Found by the tactic `generating_function`. -/
theorem P14422144067323442484.correct : P14422144067323442484.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037237, Nat.add_sub_cancel, A037237.P14422144067323442484.a, A037237.P1349574544955953072.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A037237

/-! ## A037237.P14036373232643754152

`∑[gcd(2, 2*n)*∑[2*n+1]]+n+1`
-/

namespace A037237.P14036373232643754152
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (2 * n) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A037237.P14036373232643754152

namespace A037237

/-- `∑[gcd(2, 2*n)*∑[2*n+1]]+n+1` -/
def P14036373232643754152.Spec : Prop :=
  ∀ n, (P14036373232643754152.a n : ℤ) = A037237 n

end A037237

/-!
# A037239: Numerator of Pi^(2n)/(Gamma(2n)*(1-2^(-2n))*Zeta(2n)); = 8*(highest power of 2 dividing n).

The programs for A037239, the canonical program `A037239.P14852882912207195695` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037239 has offset 1).

The definition of A037239 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037239.P14852882912207195695

`2^(3+val(n+1, 2))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037239

/-- `2^(3+val(n+1, 2))` -/
def P14852882912207195695.Spec : Prop :=
  ∀ n, (P14852882912207195695.a n : ℤ) = A037239 (n + 1)

theorem P14852882912207195695.correct : P14852882912207195695.Spec := by
  intro n
  simp only [A037239, Nat.add_sub_cancel]

end A037239

/-! ## A037239.P15112499768872979963

`Δ[8*∑[and(n, -n)]]`
-/

namespace A037239.P15112499768872979963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037239.P15112499768872979963

namespace A037239

/-- `Δ[8*∑[and(n, -n)]]` -/
def P15112499768872979963.Spec : Prop :=
  ∀ n, P15112499768872979963.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P11543281071099060818

`4*(1+xor(1+n, n))`
-/

namespace A037239.P11543281071099060818
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (1 + Nat.xor (1 + n) n)

end

end A037239.P11543281071099060818

namespace A037239

/-- `4*(1+xor(1+n, n))` -/
def P11543281071099060818.Spec : Prop :=
  ∀ n, (P11543281071099060818.a n : ℤ) = A037239 (n + 1)

end A037239

/-! ## A037239.P5115599009690584630

`lcm(4, xor(n+1, n))+4`
-/

namespace A037239.P5115599009690584630
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (Nat.xor (n + 1) n) + 4

end

end A037239.P5115599009690584630

namespace A037239

/-- `lcm(4, xor(n+1, n))+4` -/
def P5115599009690584630.Spec : Prop :=
  ∀ n, (P5115599009690584630.a n : ℤ) = A037239 (n + 1)

end A037239

/-! ## A037239.P14291688863248259282

`8*(or(n, 1+n)-n)`
-/

namespace A037239.P14291688863248259282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * ((Nat.lor n (1 + n) : ℤ) - (n : ℤ))

end

end A037239.P14291688863248259282

namespace A037239

/-- `8*(or(n, 1+n)-n)` -/
def P14291688863248259282.Spec : Prop :=
  ∀ n, P14291688863248259282.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P2848218037877263064

`∑[4*Δ[xor(n-1, n)]]`
-/

namespace A037239.P2848218037877263064
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) - 1) (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037239.P2848218037877263064

namespace A037239

/-- `∑[4*Δ[xor(n-1, n)]]` -/
def P2848218037877263064.Spec : Prop :=
  ∀ n, P2848218037877263064.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P1990886746655173860

`2^val(Δ[Δ[n²]²], 2)`
-/

namespace A037239.P1990886746655173860
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A037239.P1990886746655173860

namespace A037239

/-- `2^val(Δ[Δ[n²]²], 2)` -/
def P1990886746655173860.Spec : Prop :=
  ∀ n, (P1990886746655173860.a n : ℤ) = A037239 (n + 1)

end A037239

/-! ## A037239.P7700158973898782970

`8*and(1+n, -(n+1))`
-/

namespace A037239.P7700158973898782970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * Int.land (1 + n : ℤ) (-(n + 1 : ℤ))

end

end A037239.P7700158973898782970

namespace A037239

/-- `8*and(1+n, -(n+1))` -/
def P7700158973898782970.Spec : Prop :=
  ∀ n, P7700158973898782970.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P915875278401284864

`8*gcd(n+1, (3-n)^10)`
-/

namespace A037239.P915875278401284864
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Int.gcd (n + 1 : ℤ) ((3 - (n : ℤ)) ^ 10)

end

end A037239.P915875278401284864

namespace A037239

/-- `8*gcd(n+1, (3-n)^10)` -/
def P915875278401284864.Spec : Prop :=
  ∀ n, (P915875278401284864.a n : ℤ) = A037239 (n + 1)

end A037239

/-! ## A037239.P3019789901890613619

`8*(n+1-and(n, n+1))`
-/

namespace A037239.P3019789901890613619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * ((n + 1 : ℤ) - (Nat.land n (n + 1) : ℤ))

end

end A037239.P3019789901890613619

namespace A037239

/-- `8*(n+1-and(n, n+1))` -/
def P3019789901890613619.Spec : Prop :=
  ∀ n, P3019789901890613619.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P4092073570122526536

`abs(8*or(n+1, -(n+1)))`
-/

namespace A037239.P4092073570122526536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |8 * Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ))|

end

end A037239.P4092073570122526536

namespace A037239

/-- `abs(8*or(n+1, -(n+1)))` -/
def P4092073570122526536.Spec : Prop :=
  ∀ n, P4092073570122526536.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P10483920711504918633

`-(8*or(n+1, -(n+1)))`
-/

namespace A037239.P10483920711504918633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(8 * Int.lor (n + 1 : ℤ) (-(n + 1 : ℤ)))

end

end A037239.P10483920711504918633

namespace A037239

/-- `-(8*or(n+1, -(n+1)))` -/
def P10483920711504918633.Spec : Prop :=
  ∀ n, P10483920711504918633.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P623739527677808143

`abs(4*xor(n, n-2-2*n))`
-/

namespace A037239.P623739527677808143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 * Int.xor (n : ℤ) ((n : ℤ) - 2 - (2 * n : ℤ))|

end

end A037239.P623739527677808143

namespace A037239

/-- `abs(4*xor(n, n-2-2*n))` -/
def P623739527677808143.Spec : Prop :=
  ∀ n, P623739527677808143.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P6267699302812856150

`-(4*xor(n, n-2-2*n))`
-/

namespace A037239.P6267699302812856150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(4 * Int.xor (n : ℤ) ((n : ℤ) - 2 - (2 * n : ℤ)))

end

end A037239.P6267699302812856150

namespace A037239

/-- `-(4*xor(n, n-2-2*n))` -/
def P6267699302812856150.Spec : Prop :=
  ∀ n, P6267699302812856150.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P5860175937303446992

`A059164(n)/2`
-/

namespace A037239.P5860175937303446992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059164 n : ℚ) / 2

end

end A037239.P5860175937303446992

namespace A037239

/-- `A059164(n)/2` -/
def P5860175937303446992.Spec : Prop :=
  ∀ n, P5860175937303446992.a n = (A037239 (n + 1) : ℚ)

end A037239

/-! ## A037239.P17196574471174143004

`4*sqrt(A059152(n))`
-/

namespace A037239.P17196574471174143004
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 * Real.sqrt (A059152 n : ℝ)

end

end A037239.P17196574471174143004

namespace A037239

/-- `4*sqrt(A059152(n))` -/
def P17196574471174143004.Spec : Prop :=
  ∀ n, P17196574471174143004.a n = (A037239 (n + 1) : ℝ)

end A037239

/-! ## A037239.P18408910895360005558

`2^Δ[A120738(n)]`
-/

namespace A037239.P18408910895360005558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120738 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A037239.P18408910895360005558

namespace A037239

/-- `2^Δ[A120738(n)]` -/
def P18408910895360005558.Spec : Prop :=
  ∀ n, P18408910895360005558.a n = (A037239 (n + 1) : ℚ)

end A037239

/-! ## A037239.P6350273680756871852

`2*A059159(n+1)`
-/

namespace A037239.P6350273680756871852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A059159 (n + 1)

end

end A037239.P6350273680756871852

namespace A037239

/-- `2*A059159(n+1)` -/
def P6350273680756871852.Spec : Prop :=
  ∀ n, P6350273680756871852.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P2752237690120612535

`4*A171977(n+1)`
-/

namespace A037239.P2752237690120612535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A171977 (n + 1)

end

end A037239.P2752237690120612535

namespace A037239

/-- `4*A171977(n+1)` -/
def P2752237690120612535.Spec : Prop :=
  ∀ n, P2752237690120612535.a n = A037239 (n + 1)

end A037239

/-! ## A037239.P4216230921848545988

`2*A059161(n)/3`
-/

namespace A037239.P4216230921848545988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A059161 n : ℚ) / 3

end

end A037239.P4216230921848545988

namespace A037239

/-- `2*A059161(n)/3` -/
def P4216230921848545988.Spec : Prop :=
  ∀ n, P4216230921848545988.a n = (A037239 (n + 1) : ℚ)

end A037239

/-!
# A037240: Molien series for 3-D group X1.

The programs for A037240, the canonical program `A037240.P12123782893682864978` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037240 has offset 0).

The definition of A037240 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037240.P12123782893682864978

`ogf((1+x^2+3x^3+5x^4+x^5+x^6)/(1-x-3x^2+x^3+5x^4+3x^5-6x^6-6x^7+3x^8+5x^9+x^10-3x^11-x^12+x^13))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037240

/-- `ogf((1+x^2+3x^3+5x^4+x^5+x^6)/(1-x-3x^2+x^3+5x^4+3x^5-6x^6-6x^7+3x^8+5x^9+x^10-3x^11-x^12+x^13))` -/
def P12123782893682864978.Spec : Prop :=
  ∀ n, P12123782893682864978.a n = A037240 n

theorem P12123782893682864978.correct : P12123782893682864978.Spec := by
  intro n
  simp only [A037240]

end A037240

/-! ## A037240.P5465316965042489356

`A165188(1+n)+A083708(n)`
-/

namespace A037240.P5465316965042489356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165188 (1 + n) + A083708 n

end

end A037240.P5465316965042489356

namespace A037240

/-- `A165188(1+n)+A083708(n)` -/
def P5465316965042489356.Spec : Prop :=
  ∀ n, P5465316965042489356.a n = A037240 n

end A037240

/-! ## A037240.P3891864763710906831

`A050531(n)-A000292(ceil(n/2))`
-/

namespace A037240.P3891864763710906831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050531 n - A000292 ⌈(n : ℚ) / 2⌉.toNat

end

end A037240.P3891864763710906831

namespace A037240

/-- `A050531(n)-A000292(ceil(n/2))` -/
def P3891864763710906831.Spec : Prop :=
  ∀ n, P3891864763710906831.a n = A037240 n

end A037240

/-! ## A037240.P14305225137489978802

`2*A005513(n+6)-A294085(n)`
-/

namespace A037240.P14305225137489978802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005513 (n + 6) - A294085 n

end

end A037240.P14305225137489978802

namespace A037240

/-- `2*A005513(n+6)-A294085(n)` -/
def P14305225137489978802.Spec : Prop :=
  ∀ n, P14305225137489978802.a n = A037240 n

end A037240

/-! ## A037240.P8513300340477301681

`A083708(n)+A254708(n)-A254594(n)`
-/

namespace A037240.P8513300340477301681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083708 n + (A254708 n - A254594 n)

end

end A037240.P8513300340477301681

namespace A037240

/-- `A083708(n)+A254708(n)-A254594(n)` -/
def P8513300340477301681.Spec : Prop :=
  ∀ n, P8513300340477301681.a n = A037240 n

end A037240

/-! ## A037240.P15830342577519639132

`A083708(n)+A029253(A047270(n+1))`
-/

namespace A037240.P15830342577519639132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083708 n + A029253 (A047270 (n + 1)).toNat

end

end A037240.P15830342577519639132

namespace A037240

/-- `A083708(n)+A029253(A047270(n+1))` -/
def P15830342577519639132.Spec : Prop :=
  ∀ n, P15830342577519639132.a n = A037240 n

end A037240

/-! ## A037240.P3763032614894584148

`A089353(A167614(n+1))-A000292(A110654(n))`
-/

namespace A037240.P3763032614894584148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089353 (A167614 (n + 1)).toNat - A000292 (A110654 n).toNat

end

end A037240.P3763032614894584148

namespace A037240

/-- `A089353(A167614(n+1))-A000292(A110654(n))` -/
def P3763032614894584148.Spec : Prop :=
  ∀ n, P3763032614894584148.a n = A037240 n

end A037240

/-!
# A037241: Expansion of (1+3*x^2+7*x^3+15*x^4+13*x^5+15*x^6+8*x^7+4*x^8)/((1-x)*(1-x^2)^3*(1-x^3)^2).

The programs for A037241, the canonical program `A037241.P6777902179529882618` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037241 has offset 0).

The definition of A037241 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x^2+7x^3+15x^4+13x^5+15x^6+8x^7+4x^8)/(1-x-3x^2+x^3+5x^4+3x^5-6x^6-6x^7+3x^8+5x^9+x^10-3x^11-x^12+x^13))` (program `A037241.P6777902179529882618`, by `A037241.P6777902179529882618.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037241.P6777902179529882618

`ogf((1+3x^2+7x^3+15x^4+13x^5+15x^6+8x^7+4x^8)/(1-x-3x^2+x^3+5x^4+3x^5-6x^6-6x^7+3x^8+5x^9+x^10-3x^11-x^12+x^13))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037241

/-- `ogf((1+3x^2+7x^3+15x^4+13x^5+15x^6+8x^7+4x^8)/(1-x-3x^2+x^3+5x^4+3x^5-6x^6-6x^7+3x^8+5x^9+x^10-3x^11-x^12+x^13))` -/
def P6777902179529882618.Spec : Prop :=
  ∀ n, P6777902179529882618.a n = A037241 n

theorem P6777902179529882618.correct : P6777902179529882618.Spec := by
  intro n
  simp only [A037241]

end A037241

/-!
# A037242: Molien series for 3-D group R2+R3.

The programs for A037242, the canonical program `A037242.P8254883051873546182` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037242 has offset 0).

The definition of A037242 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037242.P8254883051873546182

`∑[ceil(xor(1, n)/6)+n*A051274(n)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A037242

/-- `∑[ceil(xor(1, n)/6)+n*A051274(n)]` -/
def P8254883051873546182.Spec : Prop :=
  ∀ n, P8254883051873546182.a n = A037242 n

theorem P8254883051873546182.correct : P8254883051873546182.Spec := by
  intro n
  simp only [A037242]

end A037242

/-! ## A037242.P2243423061176484596

`∑[A110654(Δ[n²]*A051274(n))]`
-/

namespace A037242.P2243423061176484596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A051274 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037242.P2243423061176484596

namespace A037242

/-- `∑[A110654(Δ[n²]*A051274(n))]` -/
def P2243423061176484596.Spec : Prop :=
  ∀ n, P2243423061176484596.a n = A037242 n

end A037242

/-! ## A037242.P3934904398661944023

`A110654((2*n+1)*A051274(n))+a(n-1)` with `a(0)=1`
-/

namespace A037242.P3934904398661944023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A110654 ((2 * n + 1 : ℤ) * A051274 n).toNat + a (n - 1)

end

end A037242.P3934904398661944023

namespace A037242

/-- `A110654((2*n+1)*A051274(n))+a(n-1)` -/
def P3934904398661944023.Spec : Prop :=
  ∀ n, P3934904398661944023.a n = A037242 n

end A037242

/-!
# A037243: Molien series for 3-D group R4.

The programs for A037243, there is no canonical definition to state claims against.
-/

/-! ## A037243.P8882685048160202742

`A248017(A000124(2+n))+A037240(n)`
-/

namespace A037243.P8882685048160202742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248017 (A000124 (2 + n)).toNat + A037240 n

end

end A037243.P8882685048160202742

/-! ## A037243.P16297275615929465272

`A248017(A000217(n+3))+A037240(n)`
-/

namespace A037243.P16297275615929465272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248017 (A000217 (n + 3)).toNat + A037240 n

end

end A037243.P16297275615929465272

/-! ## A037243.P4613064288393089759

`A078705(A078705(2*(n+1))*A267614(n))`
-/

namespace A037243.P4613064288393089759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078705 (A078705 (2 * (n + 1)) * A267614 n).toNat

end

end A037243.P4613064288393089759

/-!
# A037244: Base 100 expansion of Pi.

The programs for A037244, there is no canonical definition to state claims against.
-/

/-! ## A037244.P9717145750480766493

`A107114(A004277(n))%(∑[4*n]+2)²`
-/

namespace A037244.P9717145750480766493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107114 (A004277 n).toNat) (((∑ j ∈ Finset.range (n + 1), f1 j + 2) ^ 2 : ℕ) : ℤ)

end

end A037244.P9717145750480766493

/-! ## A037244.P6274412105685584267

`A107114(A028310(2*n))%A199027(n)`
-/

namespace A037244.P6274412105685584267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107114 (A028310 (2 * n)).toNat) (A199027 n)

end

end A037244.P6274412105685584267

/-! ## A037244.P970377094086232686

`A107114(A004275(n+1))%A107109(n+1)`
-/

namespace A037244.P970377094086232686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107114 (A004275 (n + 1)).toNat) (A107109 (n + 1))

end

end A037244.P970377094086232686

/-! ## A037244.P12493061098894739625

`and(A107114(A028310(2*n)), A127582(2*(n+1)))`
-/

namespace A037244.P12493061098894739625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107114 (A028310 (2 * n)).toNat) (A127582 (2 * (n + 1)))

end

end A037244.P12493061098894739625

/-!
# A037245: Number of unrooted self-avoiding walks of n steps on square lattice.

The programs for A037245, there is no canonical definition to state claims against.
-/

/-! ## A037245.P17367156754886109628

`(A001411(n+1)+A323188(n+1)+A323189(n+1)+4)/16`
-/

namespace A037245.P17367156754886109628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001411 (n + 1) + A323188 (n + 1) + A323189 (n + 1) + 4 : ℚ) / 16

end

end A037245.P17367156754886109628

/-! ## A037245.P7237568694133840710

`A054846(A150538(n))`
-/

namespace A037245.P7237568694133840710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A150538 n).toNat

end

end A037245.P7237568694133840710

/-! ## A037245.P523783201748088985

`A100196(A150538(n)+1)`
-/

namespace A037245.P523783201748088985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A150538 n + 1).toNat

end

end A037245.P523783201748088985

/-! ## A037245.P13804670327492464986

`A008679(A121331(n+7))`
-/

namespace A037245.P13804670327492464986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (A121331 (n + 7)).toNat

end

end A037245.P13804670327492464986

/-!
# A037246: Total number of fixed points in free homeomorphically irreducible trees with n nodes.

The programs for A037246, there is no canonical definition to state claims against.
-/

/-! ## A037246.P3667107953441006045

`A273190(xor(A221990(n+1), A262956(n+1)))`
-/

namespace A037246.P3667107953441006045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (Int.xor (A221990 (n + 1)) (A262956 (n + 1))).toNat

end

end A037246.P3667107953441006045

/-!
# A037248: a(n) = n^6*(n^2 - 1)*(n^6 - 1).

The programs for A037248, the canonical program `A037248.P3192070609097546724` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037248 has offset 0).

The definition of A037248 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^6*(n²-1)*(n^6-1)` (program `A037248.P3192070609097546724`, by `A037248.P3192070609097546724.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037248.P3192070609097546724

`n^6*(n²-1)*(n^6-1)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037248

/-- `n^6*(n²-1)*(n^6-1)` -/
def P3192070609097546724.Spec : Prop :=
  ∀ n, P3192070609097546724.a n = A037248 n

theorem P3192070609097546724.correct : P3192070609097546724.Spec := by
  intro n
  simp only [A037248]

end A037248

/-! ## A037248.P13347385293191508160

`A218132(n)²/A059826(n)`
-/

namespace A037248.P13347385293191508160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218132 n ^ 2 : ℚ) / (A059826 n : ℚ)

end

end A037248.P13347385293191508160

namespace A037248

/-- `A218132(n)²/A059826(n)` -/
def P13347385293191508160.Spec : Prop :=
  ∀ n, P13347385293191508160.a n = (A037248 n : ℚ)

end A037248

/-! ## A037248.P18284767927961082739

`lcm(A001014(n), A138849(A002522(n)))`
-/

namespace A037248.P18284767927961082739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001014 n) (A138849 (A002522 n).toNat)

end

end A037248.P18284767927961082739

namespace A037248

/-- `lcm(A001014(n), A138849(A002522(n)))` -/
def P18284767927961082739.Spec : Prop :=
  ∀ n, (P18284767927961082739.a n : ℤ) = A037248 n

end A037248

/-! ## A037248.P6208994234308773896

`A218132(n)²/A002061(A002522(n))`
-/

namespace A037248.P6208994234308773896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218132 n ^ 2 : ℚ) / (A002061 (A002522 n).toNat : ℚ)

end

end A037248.P6208994234308773896

namespace A037248

/-- `A218132(n)²/A002061(A002522(n))` -/
def P6208994234308773896.Spec : Prop :=
  ∀ n, P6208994234308773896.a n = (A037248 n : ℚ)

end A037248

/-!
# A037249: a(n) = n^24*(n^2-1)*(n^6-1)*(n^8-1)*(n^12-1).

The programs for A037249, there is no canonical definition to state claims against.
-/

/-! ## A037249.P8513407742409425140

`n^24*(n²-1)*(n^6-1)*(n^8-1)*(n^12-1)`
-/

namespace A037249.P8513407742409425140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 24 : ℤ) * (((n ^ 2 : ℤ) - 1) * (((n ^ 6 : ℤ) - 1) * (((n ^ 8 : ℤ) - 1) * ((n ^ 12 : ℤ) - 1))))

end

end A037249.P8513407742409425140

/-!
# A037250: a(n) = n^2*(n^2 + 1)*(n-1).

The programs for A037250, the canonical program `A037250.P16915158763133105816` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037250 has offset 0).

The definition of A037250 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(n²+1)*(n-1)` (program `A037250.P16915158763133105816`, by `A037250.P16915158763133105816.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037250.P16915158763133105816

`n²*(n²+1)*(n-1)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037250

/-- `n²*(n²+1)*(n-1)` -/
def P16915158763133105816.Spec : Prop :=
  ∀ n, P16915158763133105816.a n = A037250 n

theorem P16915158763133105816.correct : P16915158763133105816.Spec := by
  intro n
  simp only [A037250]

end A037250

/-! ## A037250.P15019184320183608922

`1-(∑{#}[5, (-n)^#]+n)`
-/

namespace A037250.P15019184320183608922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k + (n : ℤ))

end

end A037250.P15019184320183608922

namespace A037250

/-- `1-(∑{#}[5, (-n)^#]+n)` -/
def P15019184320183608922.Spec : Prop :=
  ∀ n, P15019184320183608922.a n = A037250 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15019184320183608922.correct : P15019184320183608922.Spec := by
  sequence_tactic Tactics.keepers_merged [A037250] [A037250.P15019184320183608922.f1, A037250.P15019184320183608922.a, A037250.P16915158763133105816.a] []

end A037250

/-! ## A037250.P7310750808648625481

`1-∑{#}[5, (-n)^#]-n`
-/

namespace A037250.P7310750808648625481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k - (n : ℤ)

end

end A037250.P7310750808648625481

namespace A037250

/-- `1-∑{#}[5, (-n)^#]-n` -/
def P7310750808648625481.Spec : Prop :=
  ∀ n, P7310750808648625481.a n = A037250 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7310750808648625481.correct : P7310750808648625481.Spec := by
  sequence_tactic Tactics.keepers_merged [A037250] [A037250.P7310750808648625481.f1, A037250.P7310750808648625481.a, A037250.P16915158763133105816.a] []

end A037250

/-! ## A037250.P1996378174274562217

`lcm((1-n)²+n, n^3)-n²`
-/

namespace A037250.P1996378174274562217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((1 - (n : ℤ)) ^ 2 + (n : ℤ)) (n ^ 3 : ℤ) : ℤ) - (n ^ 2 : ℤ)

end

end A037250.P1996378174274562217

namespace A037250

/-- `lcm((1-n)²+n, n^3)-n²` -/
def P1996378174274562217.Spec : Prop :=
  ∀ n, P1996378174274562217.a n = A037250 n

end A037250

/-! ## A037250.P15514435606462468136

`(Δ[C(n, 2)²]+Δ[C(n, 2)²]²)/(n+1)-n²`
-/

namespace A037250.P15514435606462468136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2 : ℚ) / (n + 1 : ℚ) - (n ^ 2 : ℚ)

end

end A037250.P15514435606462468136

namespace A037250

/-- `(Δ[C(n, 2)²]+Δ[C(n, 2)²]²)/(n+1)-n²` -/
def P15514435606462468136.Spec : Prop :=
  ∀ n, P15514435606462468136.a n = (A037250 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15514435606462468136.correct : P15514435606462468136.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P15514435606462468136.f1, A037250.P15514435606462468136.f2, A037250.P15514435606462468136.a, A037250.P16915158763133105816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P12290089104729911439

`A191012(n)-n`
-/

namespace A037250.P12290089104729911439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191012 n - (n : ℤ)

end

end A037250.P12290089104729911439

namespace A037250

/-- `A191012(n)-n` -/
def P12290089104729911439.Spec : Prop :=
  ∀ n, P12290089104729911439.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P12290089104729911439.correct : P12290089104729911439.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P12290089104729911439.a, A037250.P16915158763133105816.a, A191012, A191012.P3049009521135598509.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P10176781756566247759

`A382612(n)-n²`
-/

namespace A037250.P10176781756566247759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382612 n - (n ^ 2 : ℤ)

end

end A037250.P10176781756566247759

namespace A037250

/-- `A382612(n)-n²` -/
def P10176781756566247759.Spec : Prop :=
  ∀ n, P10176781756566247759.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P10176781756566247759.correct : P10176781756566247759.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P10176781756566247759.a, A037250.P16915158763133105816.a, A382612, A382612.P15305136820978696030.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P11678956899648116120

`lcm(n², A062158(n))`
-/

namespace A037250.P11678956899648116120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 2 : ℤ) (A062158 n)

end

end A037250.P11678956899648116120

namespace A037250

/-- `lcm(n², A062158(n))` -/
def P11678956899648116120.Spec : Prop :=
  ∀ n, (P11678956899648116120.a n : ℤ) = A037250 n

end A037250

/-! ## A037250.P6890940336767183817

`A062159(n)+1-n`
-/

namespace A037250.P6890940336767183817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062159 n + (1 - (n : ℤ))

end

end A037250.P6890940336767183817

namespace A037250

/-- `A062159(n)+1-n` -/
def P6890940336767183817.Spec : Prop :=
  ∀ n, P6890940336767183817.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P6890940336767183817.correct : P6890940336767183817.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P6890940336767183817.a, A037250.P16915158763133105816.a, A062159, A062159.P693128724581151823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P10836895840793268550

`A136008(n)/(n+1)`
-/

namespace A037250.P10836895840793268550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136008 n : ℚ) / (n + 1 : ℚ)

end

end A037250.P10836895840793268550

namespace A037250

/-- `A136008(n)/(n+1)` -/
def P10836895840793268550.Spec : Prop :=
  ∀ n, P10836895840793268550.a n = (A037250 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10836895840793268550.correct : P10836895840793268550.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P10836895840793268550.a, A037250.P16915158763133105816.a, A136008, A136008.P6256269428496424843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P1710578550005610160

`A133072(n)-n²²`
-/

namespace A037250.P1710578550005610160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133072 n - ((n ^ 2) ^ 2 : ℤ)

end

end A037250.P1710578550005610160

namespace A037250

/-- `A133072(n)-n²²` -/
def P1710578550005610160.Spec : Prop :=
  ∀ n, P1710578550005610160.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P1710578550005610160.correct : P1710578550005610160.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P1710578550005610160.a, A037250.P16915158763133105816.a, A133072, A133072.P17384567826697917406.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P263536051620232605

`A131472(n)/(n+1)-n`
-/

namespace A037250.P263536051620232605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131472 n : ℚ) / (n + 1 : ℚ) - (n : ℚ)

end

end A037250.P263536051620232605

namespace A037250

/-- `A131472(n)/(n+1)-n` -/
def P263536051620232605.Spec : Prop :=
  ∀ n, P263536051620232605.a n = (A037250 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P263536051620232605.correct : P263536051620232605.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P263536051620232605.a, A037250.P16915158763133105816.a, A131472, A131472.P7274504250054804871.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P16666780187795354785

`n*A061167(n)/(n+1)`
-/

namespace A037250.P16666780187795354785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A061167 n : ℚ) / (n + 1 : ℚ)

end

end A037250.P16666780187795354785

namespace A037250

/-- `n*A061167(n)/(n+1)` -/
def P16666780187795354785.Spec : Prop :=
  ∀ n, P16666780187795354785.a n = (A037250 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16666780187795354785.correct : P16666780187795354785.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P16666780187795354785.a, A037250.P16915158763133105816.a, A061167, A061167.P10314290942309870978.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P7219577918497318033

`A085538(n)+A045991(n)`
-/

namespace A037250.P7219577918497318033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085538 n + A045991 n

end

end A037250.P7219577918497318033

namespace A037250

/-- `A085538(n)+A045991(n)` -/
def P7219577918497318033.Spec : Prop :=
  ∀ n, P7219577918497318033.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P7219577918497318033.correct : P7219577918497318033.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P7219577918497318033.a, A037250.P16915158763133105816.a, A045991, A045991.P16915764248010155243.a, A085538, A085538.P4728706090558992157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P17663021857986545005

`A152017(n)+A061317(n)`
-/

namespace A037250.P17663021857986545005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152017 n + A061317 n

end

end A037250.P17663021857986545005

namespace A037250

/-- `A152017(n)+A061317(n)` -/
def P17663021857986545005.Spec : Prop :=
  ∀ n, P17663021857986545005.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P17663021857986545005.correct : P17663021857986545005.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P17663021857986545005.a, A037250.P16915158763133105816.a, A061317, A061317.P8488168899613189018.a, A152017, A152017.P13729736122009059544.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P11651796994561426502

`A135497(n)-A085537(n)`
-/

namespace A037250.P11651796994561426502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135497 n - A085537 n

end

end A037250.P11651796994561426502

namespace A037250

/-- `A135497(n)-A085537(n)` -/
def P11651796994561426502.Spec : Prop :=
  ∀ n, P11651796994561426502.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P11651796994561426502.correct : P11651796994561426502.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P11651796994561426502.a, A037250.P16915158763133105816.a, A085537, A085537.P16655703013365461026.a, A135497, A135497.P15522374803762714202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P7664090514794410530

`A155977(n)-A071253(n)`
-/

namespace A037250.P7664090514794410530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155977 n - A071253 n

end

end A037250.P7664090514794410530

namespace A037250

/-- `A155977(n)-A071253(n)` -/
def P7664090514794410530.Spec : Prop :=
  ∀ n, P7664090514794410530.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P7664090514794410530.correct : P7664090514794410530.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P7664090514794410530.a, A037250.P16915158763133105816.a, A071253, A071253.P8759095852449772691.a, A155977, A155977.P18222476826860172301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P8477184901407720569

`A000584(n)-A309372(n)`
-/

namespace A037250.P8477184901407720569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n - A309372 n

end

end A037250.P8477184901407720569

namespace A037250

/-- `A000584(n)-A309372(n)` -/
def P8477184901407720569.Spec : Prop :=
  ∀ n, P8477184901407720569.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P8477184901407720569.correct : P8477184901407720569.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P8477184901407720569.a, A037250.P16915158763133105816.a, A000584, A000584.P5477385692209315495.a, A309372, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P6744533489381429586

`A272162(n)-A060884(n)`
-/

namespace A037250.P6744533489381429586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272162 n - A060884 n

end

end A037250.P6744533489381429586

namespace A037250

/-- `A272162(n)-A060884(n)` -/
def P6744533489381429586.Spec : Prop :=
  ∀ n, P6744533489381429586.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P6744533489381429586.correct : P6744533489381429586.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P6744533489381429586.a, A037250.P16915158763133105816.a, A060884, A060884.P17835107360669808419.a, A272162, A272162.P3521161050144454669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-! ## A037250.P15137804296962075882

`A133072(n)+A011379(n)-A100019(n)`
-/

namespace A037250.P15137804296962075882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133072 n + A011379 n - A100019 n

end

end A037250.P15137804296962075882

namespace A037250

/-- `A133072(n)+A011379(n)-A100019(n)` -/
def P15137804296962075882.Spec : Prop :=
  ∀ n, P15137804296962075882.a n = A037250 n

/-- Found by the tactic `unfold_references`. -/
theorem P15137804296962075882.correct : P15137804296962075882.Spec := by
  intro n
  simp only [A037250, Nat.add_sub_cancel, A037250.P15137804296962075882.a, A037250.P16915158763133105816.a, A011379, A011379.P13170028565952122956.a, A100019, A100019.P10475415265072854522.a, A133072, A133072.P17384567826697917406.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037250

/-!
# A037251: a(n) = n^3*(n^3 + 1)*(n-1).

The programs for A037251, the canonical program `A037251.P2363510451119139966` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037251 has offset 0).

The definition of A037251 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*(n^3+1)*(n-1)` (program `A037251.P2363510451119139966`, by `A037251.P2363510451119139966.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037251.P2363510451119139966

`n^3*(n^3+1)*(n-1)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037251

/-- `n^3*(n^3+1)*(n-1)` -/
def P2363510451119139966.Spec : Prop :=
  ∀ n, P2363510451119139966.a n = A037251 n

theorem P2363510451119139966.correct : P2363510451119139966.Spec := by
  intro n
  simp only [A037251]

end A037251

/-! ## A037251.P6494524872260987880

`2*(n-1)*C(n^3+1, 2)`
-/

namespace A037251.P6494524872260987880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - 1) * (Nat.choose (n ^ 3 + 1) 2 : ℤ)

end

end A037251.P6494524872260987880

namespace A037251

/-- `2*(n-1)*C(n^3+1, 2)` -/
def P6494524872260987880.Spec : Prop :=
  ∀ n, P6494524872260987880.a n = A037251 n

/-- Found by the tactic `unfold_references`. -/
theorem P6494524872260987880.correct : P6494524872260987880.Spec := by
  intro n
  simp only [A037251, Nat.add_sub_cancel, A037251.P6494524872260987880.a, A037251.P2363510451119139966.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A037251

/-! ## A037251.P7339962539664744325

`A240930(n)+(n-1)*n^3`
-/

namespace A037251.P7339962539664744325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240930 n + ((n : ℤ) - 1) * (n ^ 3 : ℤ)

end

end A037251.P7339962539664744325

namespace A037251

/-- `A240930(n)+(n-1)*n^3` -/
def P7339962539664744325.Spec : Prop :=
  ∀ n, P7339962539664744325.a n = A037251 n

/-- Found by the tactic `unfold_references`. -/
theorem P7339962539664744325.correct : P7339962539664744325.Spec := by
  intro n
  simp only [A037251, Nat.add_sub_cancel, A037251.P7339962539664744325.a, A037251.P2363510451119139966.a, A240930, A240930.P4459008851257504207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037251

/-! ## A037251.P2096989388360190133

`A085537(n)+n^6*(n-1)`
-/

namespace A037251.P2096989388360190133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085537 n + (n ^ 6 : ℤ) * ((n : ℤ) - 1)

end

end A037251.P2096989388360190133

namespace A037251

/-- `A085537(n)+n^6*(n-1)` -/
def P2096989388360190133.Spec : Prop :=
  ∀ n, P2096989388360190133.a n = A037251 n

/-- Found by the tactic `unfold_references`. -/
theorem P2096989388360190133.correct : P2096989388360190133.Spec := by
  intro n
  simp only [A037251, Nat.add_sub_cancel, A037251.P2096989388360190133.a, A037251.P2363510451119139966.a, A085537, A085537.P16655703013365461026.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037251

/-! ## A037251.P7421728826127937415

`abs((1-n)*A000578(n)²)+2*n*C(n², 2)/(n+1)`
-/

namespace A037251.P7421728826127937415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|(1 - (n : ℤ)) * A000578 n ^ 2| : ℚ) + (2 * n * Nat.choose (n ^ 2) 2 : ℚ) / (n + 1 : ℚ)

end

end A037251.P7421728826127937415

namespace A037251

/-- `abs((1-n)*A000578(n)²)+2*n*C(n², 2)/(n+1)` -/
def P7421728826127937415.Spec : Prop :=
  ∀ n, P7421728826127937415.a n = (A037251 n : ℚ)

end A037251

/-! ## A037251.P13220039632506501373

`lcm(A027441(n), A133754(n))`
-/

namespace A037251.P13220039632506501373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A027441 n) (A133754 n)

end

end A037251.P13220039632506501373

namespace A037251

/-- `lcm(A027441(n), A133754(n))` -/
def P13220039632506501373.Spec : Prop :=
  ∀ n, (P13220039632506501373.a n : ℤ) = A037251 n

end A037251

/-! ## A037251.P3246980644383125466

`A218132(n)/A002061(n+1)`
-/

namespace A037251.P3246980644383125466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218132 n : ℚ) / (A002061 (n + 1) : ℚ)

end

end A037251.P3246980644383125466

namespace A037251

/-- `A218132(n)/A002061(n+1)` -/
def P3246980644383125466.Spec : Prop :=
  ∀ n, P3246980644383125466.a n = (A037251 n : ℚ)

end A037251

/-! ## A037251.P3969285645655596326

`A218132(n)/(A002522(n)+n)`
-/

namespace A037251.P3969285645655596326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218132 n : ℚ) / (A002522 n + (n : ℤ) : ℚ)

end

end A037251.P3969285645655596326

namespace A037251

/-- `A218132(n)/(A002522(n)+n)` -/
def P3969285645655596326.Spec : Prop :=
  ∀ n, P3969285645655596326.a n = (A037251 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3969285645655596326.correct : P3969285645655596326.Spec := by
  intro n
  simp only [A037251, Nat.add_sub_cancel, A037251.P3969285645655596326.a, A037251.P2363510451119139966.a, A002522, A002522.P3778392011853271743.a, A218132, A218132.P14114599560491314620.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037251

/-! ## A037251.P9481241026374482108

`A001015(n)+A085537(n)-A001014(n)`
-/

namespace A037251.P9481241026374482108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001015 n + (A085537 n - A001014 n)

end

end A037251.P9481241026374482108

namespace A037251

/-- `A001015(n)+A085537(n)-A001014(n)` -/
def P9481241026374482108.Spec : Prop :=
  ∀ n, P9481241026374482108.a n = A037251 n

/-- Found by the tactic `unfold_references`. -/
theorem P9481241026374482108.correct : P9481241026374482108.Spec := by
  intro n
  simp only [A037251, Nat.add_sub_cancel, A037251.P9481241026374482108.a, A037251.P2363510451119139966.a, A001014, A001014.P10270364271630987481.a, A001015, A001015.P16876498052081657174.a, A085537, A085537.P16655703013365461026.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037251

/-! ## A037251.P10932605805046559471

`lcm(A000578(n)+A000578(n)², A258837(n))`
-/

namespace A037251.P10932605805046559471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000578 n + A000578 n ^ 2) (A258837 n)

end

end A037251.P10932605805046559471

namespace A037251

/-- `lcm(A000578(n)+A000578(n)², A258837(n))` -/
def P10932605805046559471.Spec : Prop :=
  ∀ n, (P10932605805046559471.a n : ℤ) = A037251 n

end A037251

/-! ## A037251.P1470165948245324008

`abs((1-n)*A000578(n²))+2*n*C(n², 2)/(n+1)`
-/

namespace A037251.P1470165948245324008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|(1 - (n : ℤ)) * A000578 (n ^ 2)| : ℚ) + (2 * n * Nat.choose (n ^ 2) 2 : ℚ) / (n + 1 : ℚ)

end

end A037251.P1470165948245324008

namespace A037251

/-- `abs((1-n)*A000578(n²))+2*n*C(n², 2)/(n+1)` -/
def P1470165948245324008.Spec : Prop :=
  ∀ n, P1470165948245324008.a n = (A037251 n : ℚ)

end A037251

/-! ## A037251.P9377243460726900638

`lcm(A000578(n)+A000578(n²), A258837(n))`
-/

namespace A037251.P9377243460726900638
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000578 n + A000578 (n ^ 2)) (A258837 n)

end

end A037251.P9377243460726900638

namespace A037251

/-- `lcm(A000578(n)+A000578(n²), A258837(n))` -/
def P9377243460726900638.Spec : Prop :=
  ∀ n, (P9377243460726900638.a n : ℤ) = A037251 n

end A037251

/-! ## A037251.P5884254145714865336

`A002061(n)*A218132(n)/A002061(A002522(n))`
-/

namespace A037251.P5884254145714865336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002061 n * A218132 n : ℚ) / (A002061 (A002522 n).toNat : ℚ)

end

end A037251.P5884254145714865336

namespace A037251

/-- `A002061(n)*A218132(n)/A002061(A002522(n))` -/
def P5884254145714865336.Spec : Prop :=
  ∀ n, P5884254145714865336.a n = (A037251 n : ℚ)

end A037251

/-!
# A037252: a(n) = n^12*(n^6 + 1)*(n^4 - 1)*(n^3 + 1)*(n-1).

The programs for A037252, the canonical program `A037252.P14184466525229113819` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037252 has offset 0).

The definition of A037252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^12*(n^6+1)*(n^4-1)*(n^3+1)*(n-1)` (program `A037252.P14184466525229113819`, by `A037252.P14184466525229113819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037252.P14184466525229113819

`n^12*(n^6+1)*(n^4-1)*(n^3+1)*(n-1)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037252

/-- `n^12*(n^6+1)*(n^4-1)*(n^3+1)*(n-1)` -/
def P14184466525229113819.Spec : Prop :=
  ∀ n, P14184466525229113819.a n = A037252 n

theorem P14184466525229113819.correct : P14184466525229113819.Spec := by
  intro n
  simp only [A037252]

end A037252

/-!
# A037253: a(n) = n^12*(n^8+n^4+1)*(n^6-1)*(n^2-1).

The programs for A037253, the canonical program `A037253.P5060817332047630722` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037253 has offset 0).

The definition of A037253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3728 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A037253.P5060817332047630722

`n^12*(n^8+n^4+1)*(n^6-1)*(n²-1)`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037253

/-- `n^12*(n^8+n^4+1)*(n^6-1)*(n²-1)` -/
def P5060817332047630722.Spec : Prop :=
  ∀ n, P5060817332047630722.a n = A037253 n

theorem P5060817332047630722.correct : P5060817332047630722.Spec := by
  intro n
  simp only [A037253]

end A037253

/-! ## A037253.P13573769134706590932

`A064587(n²)`
-/

namespace A037253.P13573769134706590932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064587 (n ^ 2)

end

end A037253.P13573769134706590932

namespace A037253

/-- `A064587(n²)` -/
def P13573769134706590932.Spec : Prop :=
  ∀ n, P13573769134706590932.a n = A037253 n

/-- Found by the tactic `unfold_references`. -/
theorem P13573769134706590932.correct : P13573769134706590932.Spec := by
  intro n
  simp only [A037253, Nat.add_sub_cancel, A037253.P13573769134706590932.a, A037253.P5060817332047630722.a, A064587, A064587.P17766132244439687028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A037253

/-!
# A037254: Triangle read by rows: T(n,k) (n >= 1, 1 <= k< = n) gives number of non-distorting tie-avoiding integer vote weights.

The programs for A037254, there is no canonical definition to state claims against.
-/

/-! ## A037254.P10628176797252153223

`A096858(n+1)+A035187(A000040(3*n+4)*A096858(n+1))`
-/

namespace A037254.P10628176797252153223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096858 (n + 1) + A035187 (A000040 (3 * n + 4) * A096858 (n + 1)).toNat

end

end A037254.P10628176797252153223

/-!
# A037255: For n weights, number of combinations when limited to two weights per pan.

The programs for A037255, the canonical program `A037255.P3827040668006305044` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037255 has offset 0).

The definition of A037255 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037255.P3827040668006305044

`ogf((x-x^2+2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037255

/-- `ogf((x-x^2+2x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3827040668006305044.Spec : Prop :=
  ∀ n, P3827040668006305044.a n = A037255 n

theorem P3827040668006305044.correct : P3827040668006305044.Spec := by
  intro n
  simp only [A037255]

end A037255

/-! ## A037255.P10452294254245880788

`(n^4-2*n^3+7*n²+2*n)/8`
-/

namespace A037255.P10452294254245880788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) - (2 * n ^ 3 : ℤ) + (7 * n ^ 2 : ℤ) + (2 * n : ℤ) : ℚ) / 8

end

end A037255.P10452294254245880788

namespace A037255

/-- `(n^4-2*n^3+7*n²+2*n)/8` -/
def P10452294254245880788.Spec : Prop :=
  ∀ n, P10452294254245880788.a n = (A037255 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10452294254245880788.correct : P10452294254245880788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037255, Nat.add_sub_cancel, A037255.P10452294254245880788.a, A037255.P3827040668006305044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A037255

/-! ## A037255.P8329373863309749644

`C(C(n, 2), 2)+n²`
-/

namespace A037255.P8329373863309749644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose n 2) 2 + n ^ 2

end

end A037255.P8329373863309749644

namespace A037255

/-- `C(C(n, 2), 2)+n²` -/
def P8329373863309749644.Spec : Prop :=
  ∀ n, (P8329373863309749644.a n : ℤ) = A037255 n

/-- Found by the tactic `generating_function`. -/
theorem P8329373863309749644.correct : P8329373863309749644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037255, Nat.add_sub_cancel, A037255.P8329373863309749644.a, A037255.P3827040668006305044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A037255

/-! ## A037255.P355354459139142787

`∑[n]+C(C(n, 2)+1, 2)`
-/

namespace A037255.P355354459139142787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (Nat.choose n 2 + 1) 2

end

end A037255.P355354459139142787

namespace A037255

/-- `∑[n]+C(C(n, 2)+1, 2)` -/
def P355354459139142787.Spec : Prop :=
  ∀ n, (P355354459139142787.a n : ℤ) = A037255 n

end A037255

/-! ## A037255.P17391584144282536094

`C(2+C(n, 2), 2)+n-1`
-/

namespace A037255.P17391584144282536094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 + Nat.choose n 2) 2 + n : ℤ) - 1

end

end A037255.P17391584144282536094

namespace A037255

/-- `C(2+C(n, 2), 2)+n-1` -/
def P17391584144282536094.Spec : Prop :=
  ∀ n, P17391584144282536094.a n = A037255 n

end A037255

/-! ## A037255.P8107812469007225868

`∑[∑[∑[a(n-1)+3]]]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A037255.P8107812469007225868
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 3] fun n f3 =>
  f3 (n - 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037255.P8107812469007225868

namespace A037255

/-- `∑[∑[∑[a(n-1)+3]]]` -/
def P8107812469007225868.Spec : Prop :=
  ∀ n, (P8107812469007225868.a n : ℤ) = A037255 n

end A037255

/-! ## A037255.P16260976238882372535

`n+2*C(n, 2)+3*C(n, 3)+3*C(n, 4)`
-/

namespace A037255.P16260976238882372535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 * Nat.choose n 2 + 3 * Nat.choose n 3 + 3 * Nat.choose n 4

end

end A037255.P16260976238882372535

namespace A037255

/-- `n+2*C(n, 2)+3*C(n, 3)+3*C(n, 4)` -/
def P16260976238882372535.Spec : Prop :=
  ∀ n, (P16260976238882372535.a n : ℤ) = A037255 n

/-- Found by the tactic `generating_function`. -/
theorem P16260976238882372535.correct : P16260976238882372535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037255, Nat.add_sub_cancel, A037255.P16260976238882372535.a, A037255.P3827040668006305044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A037255

/-! ## A037255.P3751977310857463913

`A050534(n)+n²`
-/

namespace A037255.P3751977310857463913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050534 n + (n ^ 2 : ℤ)

end

end A037255.P3751977310857463913

namespace A037255

/-- `A050534(n)+n²` -/
def P3751977310857463913.Spec : Prop :=
  ∀ n, P3751977310857463913.a n = A037255 n

end A037255

/-! ## A037255.P11604503240576869400

`A006528(n)-A086602(n)`
-/

namespace A037255.P11604503240576869400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006528 n - A086602 n

end

end A037255.P11604503240576869400

namespace A037255

/-- `A006528(n)-A086602(n)` -/
def P11604503240576869400.Spec : Prop :=
  ∀ n, P11604503240576869400.a n = A037255 n

end A037255

/-! ## A037255.P6681237268223042744

`A290312(n)-A001845(n)`
-/

namespace A037255.P6681237268223042744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290312 n - A001845 n

end

end A037255.P6681237268223042744

namespace A037255

/-- `A290312(n)-A001845(n)` -/
def P6681237268223042744.Spec : Prop :=
  ∀ n, P6681237268223042744.a n = A037255 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6681237268223042744.correct : P6681237268223042744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037255] [A037255.P6681237268223042744.a, A037255.P3827040668006305044.a] [A001845, A001845.P9018449198624787926.a, A290312, A290312.P15030326888209738730.a]

end A037255

/-! ## A037255.P10164062429064345238

`A215862(n)-A101165(n)`
-/

namespace A037255.P10164062429064345238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215862 n - A101165 n

end

end A037255.P10164062429064345238

namespace A037255

/-- `A215862(n)-A101165(n)` -/
def P10164062429064345238.Spec : Prop :=
  ∀ n, P10164062429064345238.a n = A037255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10164062429064345238.correct : P10164062429064345238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037255, Nat.add_sub_cancel, A037255.P10164062429064345238.a, A037255.P3827040668006305044.a, A101165, A101165.P6282767770251905788.a, A215862, A215862.P16699599028653009141.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1, 2, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A037255

/-! ## A037255.P263994234103925472

`A361099(n)-A000332(n)`
-/

namespace A037255.P263994234103925472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361099 n - A000332 n

end

end A037255.P263994234103925472

namespace A037255

/-- `A361099(n)-A000332(n)` -/
def P263994234103925472.Spec : Prop :=
  ∀ n, P263994234103925472.a n = A037255 n

end A037255

/-! ## A037255.P8606457965555322311

`A004255(n+1)-A218152(n)`
-/

namespace A037255.P8606457965555322311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004255 (n + 1) - A218152 n

end

end A037255.P8606457965555322311

namespace A037255

/-- `A004255(n+1)-A218152(n)` -/
def P8606457965555322311.Spec : Prop :=
  ∀ n, P8606457965555322311.a n = A037255 n

end A037255

/-! ## A037255.P9229819922651690835

`A100855(n)-A228317(n+1)`
-/

namespace A037255.P9229819922651690835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100855 n - A228317 (n + 1)

end

end A037255.P9229819922651690835

namespace A037255

/-- `A100855(n)-A228317(n+1)` -/
def P9229819922651690835.Spec : Prop :=
  ∀ n, P9229819922651690835.a n = A037255 n

end A037255

/-! ## A037255.P16956152325794892931

`A066375(n+1)-A267707(n)`
-/

namespace A037255.P16956152325794892931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066375 (n + 1) - A267707 n

end

end A037255.P16956152325794892931

namespace A037255

/-- `A066375(n+1)-A267707(n)` -/
def P16956152325794892931.Spec : Prop :=
  ∀ n, P16956152325794892931.a n = A037255 n

end A037255

/-! ## A037255.P2332478633576663910

`A130218(n+1)-A398517(n)`
-/

namespace A037255.P2332478633576663910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130218 (n + 1) - A398517 n

end

end A037255.P2332478633576663910

namespace A037255

/-- `A130218(n+1)-A398517(n)` -/
def P2332478633576663910.Spec : Prop :=
  ∀ n, P2332478633576663910.a n = A037255 n

end A037255

/-! ## A037255.P3873848449176061781

`∑[A028310(n)-(1-A060354(n))]`
-/

namespace A037255.P3873848449176061781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (1 - A060354 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037255.P3873848449176061781

namespace A037255

/-- `∑[A028310(n)-(1-A060354(n))]` -/
def P3873848449176061781.Spec : Prop :=
  ∀ n, P3873848449176061781.a n = A037255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3873848449176061781.correct : P3873848449176061781.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037255, Nat.add_sub_cancel, A037255.P3873848449176061781.f1, A037255.P3873848449176061781.a, A037255.P3827040668006305044.a, A028310, A028310.P18130301328277559831.a, A060354, A060354.P5541652509067826457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1, 2, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 1] [1, -2, 1] [1, -2, 1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A037255

/-! ## A037255.P4860047238379102721

`A352405(n+1)-A176145(n+3)`
-/

namespace A037255.P4860047238379102721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352405 (n + 1) - A176145 (n + 3)

end

end A037255.P4860047238379102721

namespace A037255

/-- `A352405(n+1)-A176145(n+3)` -/
def P4860047238379102721.Spec : Prop :=
  ∀ n, P4860047238379102721.a n = A037255 n

end A037255

/-! ## A037255.P6114224162385236272

`∑[∑[A139482(n+1)]-A139482(n+1)]`
-/

namespace A037255.P6114224162385236272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139482 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A139482 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037255.P6114224162385236272

namespace A037255

/-- `∑[∑[A139482(n+1)]-A139482(n+1)]` -/
def P6114224162385236272.Spec : Prop :=
  ∀ n, P6114224162385236272.a n = A037255 n

end A037255

/-! ## A037255.P17201991133545980691

`A001296(n)-(A051925(n)+A007290(n))`
-/

namespace A037255.P17201991133545980691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001296 n - (A051925 n + A007290 n)

end

end A037255.P17201991133545980691

namespace A037255

/-- `A001296(n)-(A051925(n)+A007290(n))` -/
def P17201991133545980691.Spec : Prop :=
  ∀ n, P17201991133545980691.a n = A037255 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17201991133545980691.correct : P17201991133545980691.Spec := by
  sequence_tactic Tactics.window7_closers_references [A037255] [A037255.P17201991133545980691.a, A037255.P3827040668006305044.a] [A001296, A001296.P17888477620408583946.a, A007290, A007290.P9295456119697579818.a, A051925, A051925.P17489283095479781563.a]

end A037255

/-!
# A037256: a(n) = n!*Sum_{i=0..n-1} (n-i)*(-2)^i/(i+1)!.

The programs for A037256, the canonical program `A037256.P15091177249955718764` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037256 has offset 0).

The definition of A037256 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037256.P15091177249955718764

`n!*∑{#}[n-1, (n-#)*(-2)^#/(#+1)!]`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037256

/-- `n!*∑{#}[n-1, (n-#)*(-2)^#/(#+1)!]` -/
def P15091177249955718764.Spec : Prop :=
  ∀ n, P15091177249955718764.a n = (A037256 n : ℚ)

end A037256

/-! ## A037256.P9821706079106865554

`A063083(n)+a(n-1)*n` with `a(0)=0`
-/

namespace A037256.P9821706079106865554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A063083 n + a (n - 1) * (n : ℤ)

end

end A037256.P9821706079106865554

namespace A037256

/-- `A063083(n)+a(n-1)*n` -/
def P9821706079106865554.Spec : Prop :=
  ∀ n, P9821706079106865554.a n = A037256 n

end A037256

/-! ## A037256.P14102083683786217863

`A088127(n)-A087981(n)`
-/

namespace A037256.P14102083683786217863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088127 n - A087981 n

end

end A037256.P14102083683786217863

namespace A037256

/-- `A088127(n)-A087981(n)` -/
def P14102083683786217863.Spec : Prop :=
  ∀ n, P14102083683786217863.a n = A037256 n

end A037256

/-! ## A037256.P12610530619592894308

`A063083(n+1)-A000023(n)`
-/

namespace A037256.P12610530619592894308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063083 (n + 1) - A000023 n

end

end A037256.P12610530619592894308

namespace A037256

/-- `A063083(n+1)-A000023(n)` -/
def P12610530619592894308.Spec : Prop :=
  ∀ n, P12610530619592894308.a n = A037256 n

end A037256

/-! ## A037256.P3299663682030878858

`A063083(n+1)+A063083(n)-A062282(n)`
-/

namespace A037256.P3299663682030878858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063083 (n + 1) + (A063083 n - A062282 n)

end

end A037256.P3299663682030878858

namespace A037256

/-- `A063083(n+1)+A063083(n)-A062282(n)` -/
def P3299663682030878858.Spec : Prop :=
  ∀ n, P3299663682030878858.a n = A037256 n

end A037256

/-! ## A037256.P13498575904540999595

`2*(n-1)*a(n-1)-(n-4)*(n-1)*a(n-2)-2*(n-2)*(n-1)*a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A037256.P13498575904540999595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  2 * (((n : ℤ) - 1) * a (n - 1)) - ((n : ℤ) - 4) * (((n : ℤ) - 1) * a (n - 2)) - 2 * (((n : ℤ) - 2) * (((n : ℤ) - 1) * a (n - 3)))

end

end A037256.P13498575904540999595

namespace A037256

/-- `2*(n-1)*a(n-1)-(n-4)*(n-1)*a(n-2)-2*(n-2)*(n-1)*a(n-3)` -/
def P13498575904540999595.Spec : Prop :=
  ∀ n, P13498575904540999595.a n = A037256 n

end A037256

/-! ## A037256.P16014376083223557995

`∏[n+1]-A088127(n)`
-/

namespace A037256.P16014376083223557995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A088127 n

end

end A037256.P16014376083223557995

namespace A037256

/-- `∏[n+1]-A088127(n)` -/
def P16014376083223557995.Spec : Prop :=
  ∀ n, P16014376083223557995.a n = A037256 n

end A037256

/-!
# A037257: a() = 1,3,... [ A037257 ], differences = 2,... [ A037258 ] and 2nd differences [ A037259 ] are disjoint and monotonic; adjoin next free number to 2nd differences unless it would produce a duplicate in which case ignore.

The programs for A037257, there is no canonical definition to state claims against.
-/

/-! ## A037257.P8997760993591283805

`A037258(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A037257.P8997760993591283805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A037258 (n - 1) + a (n - 1)

end

end A037257.P8997760993591283805

/-! ## A037257.P6301191463627054683

`∑[A037258(A028310(n)-1)]-1`
-/

namespace A037257.P6301191463627054683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A037257.P6301191463627054683

/-! ## A037257.P2729779526890576869

`∑[A037258(n)]+1-A037258(n)`
-/

namespace A037257.P2729779526890576869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A037258 n)

end

end A037257.P2729779526890576869

/-! ## A037257.P13657167099054063879

`∑[A037258(n-A057427(n))]-1`
-/

namespace A037257.P13657167099054063879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 ((n : ℤ) - A057427 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A037257.P13657167099054063879

/-! ## A037257.P5521499345290064067

`∑[A037258(n-a(A000038(n)))]` with `a(0)=1`
-/

namespace A037257.P5521499345290064067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A037258 ((n : ℤ) - f1 (A000038 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037257.P5521499345290064067

/-! ## A037257.P9716707639488062429

`∑[A037258(A065033(2*n)-1)]-1`
-/

namespace A037257.P9716707639488062429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 (A065033 (2 * n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A037257.P9716707639488062429

/-!
# A037258: First differences of A037257.

The programs for A037258, there is no canonical definition to state claims against.
-/

/-! ## A037258.P16816450482084736558

`A037257(n+1)-A037257(n)`
-/

namespace A037258.P16816450482084736558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 (n + 1) - A037257 n

end

end A037258.P16816450482084736558

/-! ## A037258.P13857944401519151383

`A037259(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A037258.P13857944401519151383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A037259 (n - 1) + a (n - 1)

end

end A037258.P13857944401519151383

/-! ## A037258.P11543728035132856666

`∑[A037259((n-1)%a(n-1))]` with `a(0)=2`
-/

namespace A037258.P11543728035132856666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A037259 (Int.tmod ((n : ℤ) - 1) (f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037258.P11543728035132856666

/-! ## A037258.P6447144568601490619

`∑[A037259(n)]+2-A037259(n)`
-/

namespace A037258.P6447144568601490619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A037259 n)

end

end A037258.P6447144568601490619

/-! ## A037258.P5316636588289508047

`∑[∪[A037259(n), A133013(n+1)]]`
-/

namespace A037258.P5316636588289508047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133013 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037258.P5316636588289508047

/-! ## A037258.P1116129492079273166

`∑[∪[A037259(n), A364337(3*n+1)]]`
-/

namespace A037258.P1116129492079273166
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364337 (3 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037258.P1116129492079273166

/-! ## A037258.P14746577374189047675

`∑[∪[A037259(n), A206830(3*n+2)]]`
-/

namespace A037258.P14746577374189047675
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037259 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206830 (3 * n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037258.P14746577374189047675

/-! ## A037258.P9742807277818285250

`Δ[A037257(n)]`
-/

namespace A037258.P9742807277818285250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037258.P9742807277818285250

/-! ## A037258.P17666698017339909753

`record[A037257(A263275(n))]-A037257(n)`
-/

namespace A037258.P17666698017339909753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 (A263275 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A037257 n

end

end A037258.P17666698017339909753

/-! ## A037258.P4105702736925118180

`A037259(n-1)-A001489(a(n-1))` with `a(0)=2`
-/

namespace A037258.P4105702736925118180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A037259 (n - 1) - A001489 (a (n - 1)).toNat

end

end A037258.P4105702736925118180

/-!
# A037259: Second differences of A037257.

The programs for A037259, there is no canonical definition to state claims against.
-/

/-! ## A037259.P616097687321325792

`A037257(n+2)-2*A037257(n+1)+A037257(n)`
-/

namespace A037259.P616097687321325792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 (n + 2) - 2 * A037257 (n + 1) + A037257 n

end

end A037259.P616097687321325792

/-! ## A037259.P2955715107283541959

`Δ[A037258(n)]`
-/

namespace A037259.P2955715107283541959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037259.P2955715107283541959

/-! ## A037259.P9281154145870994477

`A037258(1+n)-A037258(n)`
-/

namespace A037259.P9281154145870994477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037258 (1 + n) - A037258 n

end

end A037259.P9281154145870994477

/-! ## A037259.P7835213075041441904

`Δ[Δ[A037257(n)]]`
-/

namespace A037259.P7835213075041441904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037259.P7835213075041441904

/-! ## A037259.P12522862286090897114

`A225387(comp[2*A045943(n)²])`
-/

namespace A037259.P12522862286090897114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045943 n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225387 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A037259.P12522862286090897114

/-!
# A037260: a()=A037260 and its first [ A037261 ], 2nd [ A037262 ] and 3rd [ A037263 ] differences together include every number at most once and are monotonic and minimal.

The programs for A037260, there is no canonical definition to state claims against.
-/

/-! ## A037260.P3496468895292920283

`A037261(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A037260.P3496468895292920283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A037261 (n - 1) + a (n - 1)

end

end A037260.P3496468895292920283

/-! ## A037260.P5201152774149371667

`∑[A037261(round(sqrt(n²+1))-1)]-1`
-/

namespace A037260.P5201152774149371667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A037260.P5201152774149371667

/-! ## A037260.P18162990765497070489

`A020725(∑[A037261(n)])-A037261(n)`
-/

namespace A037260.P18162990765497070489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A037261 n

end

end A037260.P18162990765497070489

/-!
# A037261: First differences of A037260.

The programs for A037261, there is no canonical definition to state claims against.
-/

/-! ## A037261.P5454789084398775662

`A037262(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A037261.P5454789084398775662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A037262 (n - 1) + a (n - 1)

end

end A037261.P5454789084398775662

/-! ## A037261.P5652692341680478769

`∑[A037262(n)]+2-A037262(n)`
-/

namespace A037261.P5652692341680478769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A037262 n)

end

end A037261.P5652692341680478769

/-! ## A037261.P4956895873906388575

`Δ[A037260(n)]`
-/

namespace A037261.P4956895873906388575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037260 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037261.P4956895873906388575

/-! ## A037261.P7331748142971374850

`A037260(1+n)-A037260(n)`
-/

namespace A037261.P7331748142971374850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037260 (1 + n) - A037260 n

end

end A037261.P7331748142971374850

/-! ## A037261.P4852664465023499875

`A037260(n+2)%(A037262(n)+A037260(n+1))`
-/

namespace A037261.P4852664465023499875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037260 (n + 2)) (A037262 n + A037260 (n + 1))

end

end A037261.P4852664465023499875

/-!
# A037262: Second differences of A037260.

The programs for A037262, there is no canonical definition to state claims against.
-/

/-! ## A037262.P6514215082957198163

`A037263(n-1)+a(n-1)` with `a(0)=4`
-/

namespace A037262.P6514215082957198163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A037263 (n - 1) + a (n - 1)

end

end A037262.P6514215082957198163

/-! ## A037262.P16507569652754508641

`∑[A037263(n)]+4-A037263(n)`
-/

namespace A037262.P16507569652754508641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (4 - A037263 n)

end

end A037262.P16507569652754508641

/-! ## A037262.P4700711026641638420

`Δ[A037261(n)]`
-/

namespace A037262.P4700711026641638420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037262.P4700711026641638420

/-! ## A037262.P8383560817541471800

`A037261(n+1)-A037261(n)`
-/

namespace A037262.P8383560817541471800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 (n + 1) - A037261 n

end

end A037262.P8383560817541471800

/-! ## A037262.P6109236211327505115

`Δ[Δ[A037260(n)]]`
-/

namespace A037262.P6109236211327505115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037260 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037262.P6109236211327505115

/-! ## A037262.P6633044708691569246

`record[A037261(A126759(n))]-A037261(n)`
-/

namespace A037262.P6633044708691569246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 (A126759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A037261 n

end

end A037262.P6633044708691569246

/-!
# A037263: Third differences of A037260.

The programs for A037263, there is no canonical definition to state claims against.
-/

/-! ## A037263.P6780321456519410410

`Δ[A037262(n)]`
-/

namespace A037263.P6780321456519410410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037263.P6780321456519410410

/-! ## A037263.P4483814422439797427

`A037262(1+n)-A037262(n)`
-/

namespace A037263.P4483814422439797427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037262 (1 + n) - A037262 n

end

end A037263.P4483814422439797427

/-! ## A037263.P13367909210520888309

`Δ[Δ[A037261(n)]]`
-/

namespace A037263.P13367909210520888309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037261 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037263.P13367909210520888309

/-! ## A037263.P15482935418763228928

`A037261(n+2)%(A037262(n)+A037261(n+1))`
-/

namespace A037263.P15482935418763228928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037261 (n + 2)) (A037262 n + A037261 (n + 1))

end

end A037263.P15482935418763228928

/-! ## A037263.P12989645232777143486

`Δ[Δ[Δ[A037260(n)]]]`
-/

namespace A037263.P12989645232777143486
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037260 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A037263.P12989645232777143486

/-! ## A037263.P10623633103631313284

`record[A037262(A193592(n))]-A037262(n)`
-/

namespace A037263.P10623633103631313284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037262 (A193592 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A037262 n

end

end A037263.P10623633103631313284

/-!
# A037264: Numbers whose sum of reciprocals of digits is the reciprocal of an integer.

The programs for A037264, there is no canonical definition to state claims against.
-/

/-! ## A037264.P12823835333325781417

`∩[A062179(n+1), A214958(n+1)]`
-/

namespace A037264.P12823835333325781417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037264.P12823835333325781417

/-! ## A037264.P561634950797968610

`record[A004719(A214958(1+n))]`
-/

namespace A037264.P561634950797968610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A214958 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037264.P561634950797968610

/-! ## A037264.P6885842258920384682

`record[A004719(eq[1, A214949(n)])]`
-/

namespace A037264.P6885842258920384682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214949 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037264.P6885842258920384682

/-! ## A037264.P1070661154801117407

`filter[A214958(n+1), A168046(#)]`
-/

namespace A037264.P1070661154801117407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214958 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A037264.P1070661154801117407

/-! ## A037264.P4907859451072373345

`eq[1, A214949(n*A168046(n))]`
-/

namespace A037264.P4907859451072373345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214949 ((n : ℤ) * A168046 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037264.P4907859451072373345

/-! ## A037264.P4874206672930009691

`eq[2, A168046(n)+A214949(n)²]`
-/

namespace A037264.P4874206672930009691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n + A214949 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A037264.P4874206672930009691

/-! ## A037264.P16737062541683641085

`∩[A052382(n+1), A214958(n+1)]`
-/

namespace A037264.P16737062541683641085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037264.P16737062541683641085

/-! ## A037264.P9927195275948113443

`∩[A062998(n+1), A214958(n+1)]`
-/

namespace A037264.P9927195275948113443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037264.P9927195275948113443

/-! ## A037264.P6307431365355595392

`eq[A168046(n+1), A214949(n+1)]+1`
-/

namespace A037264.P6307431365355595392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214949 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A037264.P6307431365355595392

/-! ## A037264.P1912771055337147056

`record[A004719(n+1)/A214949(n+1)²]`
-/

namespace A037264.P1912771055337147056
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004719 (n + 1) : ℚ) / (A214949 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037264.P1912771055337147056

/-!
# A037265: Integers arising from A037264.

The programs for A037265, there is no canonical definition to state claims against.
-/

/-! ## A037265.P17135015044215472154

`A214950(∪[A214959(3*n+4)², A037264(n+1)])`
-/

namespace A037265.P17135015044215472154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214959 (3 * n + 4) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037264 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214950 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A037265.P17135015044215472154

/-!
# A037267: Number of Boolean functions on n inputs with representing polynomial of max degree n.

The programs for A037267, the canonical program `A037267.P18310968918639958944` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037267 has offset 0).

The definition of A037267 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037267.P18310968918639958944

`A045621(2^n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A037267

/-- `A045621(2^n)` -/
def P18310968918639958944.Spec : Prop :=
  ∀ n, P18310968918639958944.a n = A037267 n

theorem P18310968918639958944.correct : P18310968918639958944.Spec := by
  intro n
  simp only [A037267]

end A037267

/-! ## A037267.P11614662959067061715

`A307768(A011782(n+1)+1)/2`
-/

namespace A037267.P11614662959067061715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307768 (A011782 (n + 1) + 1).toNat : ℚ) / 2

end

end A037267.P11614662959067061715

namespace A037267

/-- `A307768(A011782(n+1)+1)/2` -/
def P11614662959067061715.Spec : Prop :=
  ∀ n, P11614662959067061715.a n = (A037267 n : ℚ)

end A037267

/-! ## A037267.P17096731933121341916

`A307768(A131577(n+1)+1)/2`
-/

namespace A037267.P17096731933121341916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307768 (A131577 (n + 1) + 1).toNat : ℚ) / 2

end

end A037267.P17096731933121341916

namespace A037267

/-- `A307768(A131577(n+1)+1)/2` -/
def P17096731933121341916.Spec : Prop :=
  ∀ n, P17096731933121341916.a n = (A037267 n : ℚ)

end A037267

/-! ## A037267.P400419718311560527

`A000079(A000079(n))-A037293(n)`
-/

namespace A037267.P400419718311560527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000079 n).toNat - A037293 n

end

end A037267.P400419718311560527

namespace A037267

/-- `A000079(A000079(n))-A037293(n)` -/
def P400419718311560527.Spec : Prop :=
  ∀ n, P400419718311560527.a n = A037267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P400419718311560527.correct : P400419718311560527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037267] [A037267.P400419718311560527.a, A037267.P18310968918639958944.a] [A000079, A000079.P10855139691139572931.a, A037293, A037293.P6104022534626570522.a, A045621, A045621.P8822809560474784251.a, A001405, A001405.P5205018418992951678.a]

end A037267

/-! ## A037267.P12444893164863277183

`A020639(A008574(n))*A058622(2^n)`
-/

namespace A037267.P12444893164863277183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008574 n).toNat * A058622 (2 ^ n)

end

end A037267.P12444893164863277183

namespace A037267

/-- `A020639(A008574(n))*A058622(2^n)` -/
def P12444893164863277183.Spec : Prop :=
  ∀ n, P12444893164863277183.a n = A037267 n

end A037267

/-!
# A037268: Sum of reciprocals of digits = 1.

The programs for A037268, there is no canonical definition to state claims against.
-/

/-! ## A037268.P10351994786994505607

`record[A037264(n+1)/A037265(n+1)²]`
-/

namespace A037268.P10351994786994505607
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037264 (n + 1) : ℚ) / (A037265 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037268.P10351994786994505607

/-! ## A037268.P2718842775950481133

`∩[A037264(n+1), A214959(n+1)]`
-/

namespace A037268.P2718842775950481133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P2718842775950481133

/-! ## A037268.P244374475424286947

`∩[A034708(n+1), A037264(n+1)]`
-/

namespace A037268.P244374475424286947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P244374475424286947

/-! ## A037268.P13470556737666817166

`∩[A034708(n+1), A214958(n+1)]`
-/

namespace A037268.P13470556737666817166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P13470556737666817166

/-! ## A037268.P7289764462132621653

`∩[A034708(n+1), A214959(n+1)]`
-/

namespace A037268.P7289764462132621653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P7289764462132621653

/-! ## A037268.P7197117884047819108

`∩[A037264(n+1), A214957(n+1)]`
-/

namespace A037268.P7197117884047819108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P7197117884047819108

/-! ## A037268.P8394678788584067696

`∩[A062179(n+1), A214959(n+1)]`
-/

namespace A037268.P8394678788584067696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A037268.P8394678788584067696

/-!
# A037269: Expansion of (1+x^30)/((1-x^4)(1-x^5)(1-x^6)(1-x^12)).

The programs for A037269, there is no canonical definition to state claims against.
-/

/-! ## A037269.P5420264620863829412

`A091446(A034549(n+1))+A029331(n)`
-/

namespace A037269.P5420264620863829412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091446 (A034549 (n + 1)).toNat + A029331 n

end

end A037269.P5420264620863829412

/-! ## A037269.P17839889701065610787

`A029331(n)+A025456(A185255(n))`
-/

namespace A037269.P17839889701065610787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029331 n + A025456 (A185255 n).toNat

end

end A037269.P17839889701065610787

/-! ## A037269.P11922616879262122233

`A029331(A351078(A185255(n))+n)`
-/

namespace A037269.P11922616879262122233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029331 (A351078 (A185255 n).toNat + (n : ℤ)).toNat

end

end A037269.P11922616879262122233

/-!
# A037270: a(n) = n^2*(n^2 + 1)/2.

The programs for A037270, the canonical program `A037270.P2151832567254615611` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037270 has offset 0).

The definition of A037270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(n²+1)/2` (program `A037270.P12224807082477183145`, by `A037270.P12224807082477183145.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A037270.P12739326728085085049

`C(n²+1, 2)`
-/

namespace A037270.P12739326728085085049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2 + 1) 2

end

end A037270.P12739326728085085049

namespace A037270

/-- `C(n²+1, 2)` -/
def P12739326728085085049.Spec : Prop :=
  ∀ n, (P12739326728085085049.a n : ℤ) = A037270 n

end A037270

/-! ## A037270.P18374666177325929419

`(n^4+n²)/2`
-/

namespace A037270.P18374666177325929419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 + n ^ 2 : ℚ) / 2

end

end A037270.P18374666177325929419

namespace A037270

/-- `(n^4+n²)/2` -/
def P18374666177325929419.Spec : Prop :=
  ∀ n, P18374666177325929419.a n = (A037270 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P18374666177325929419.correct : P18374666177325929419.Spec := by
  intro n
  induction n with
  | zero => simp [A037270, A037270.P18374666177325929419.a, A037270.P2151832567254615611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A037270, Nat.add_sub_cancel, A037270.P18374666177325929419.a, A037270.P2151832567254615611.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A037270

/-! ## A037270.P12224807082477183145

`n²*(n²+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A037270.P12224807082477183145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 * (n ^ 2 + 1) : ℚ) / 2

end

end A037270.P12224807082477183145

namespace A037270

/-- `n²*(n²+1)/2` -/
def P12224807082477183145.Spec : Prop :=
  ∀ n, P12224807082477183145.a n = (A037270 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P12224807082477183145.correct : P12224807082477183145.Spec := by
  intro n
  induction n with
  | zero => simp [A037270, A037270.P12224807082477183145.a, A037270.P2151832567254615611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A037270, Nat.add_sub_cancel, A037270.P12224807082477183145.a, A037270.P2151832567254615611.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A037270

/-! ## A037270.P15723058428815991828

`ogf((x+5x^2+5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A037270.P15723058428815991828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 5, 1] [1, -5, 10, -10, 5, -1] n

end

end A037270.P15723058428815991828

namespace A037270

/-- `ogf((x+5x^2+5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15723058428815991828.Spec : Prop :=
  ∀ n, P15723058428815991828.a n = A037270 n

/-- Found by the tactic `generating_function`. -/
theorem P15723058428815991828.correct : P15723058428815991828.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A037270, Nat.add_sub_cancel, A037270.P15723058428815991828.a, A037270.P2151832567254615611.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A037270

/-! ## A037270.P2151832567254615611

`a(n-1)+n^3+(n-1)^3` with `a(0)=0`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A037270

/-- `a(n-1)+n^3+(n-1)^3` -/
def P2151832567254615611.Spec : Prop :=
  ∀ n, P2151832567254615611.a n = A037270 n

theorem P2151832567254615611.correct : P2151832567254615611.Spec := by
  intro n
  simp only [A037270]

end A037270

/-! ## A037270.P13008776209522357173

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=10, a(3)=45, a(4)=136`
-/

namespace A037270.P13008776209522357173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 10, 45, 136] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A037270.P13008776209522357173

namespace A037270

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P13008776209522357173.Spec : Prop :=
  ∀ n, P13008776209522357173.a n = A037270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13008776209522357173.correct : P13008776209522357173.Spec := by
  sequence_tactic Tactics.keepers_merged [A037270] [A037270.P13008776209522357173.a, A037270.P2151832567254615611.a] []

end A037270

/-! ## A037270.P16273467520815630497

`n*A006003(n)`
-/

namespace A037270.P16273467520815630497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A006003 n

end

end A037270.P16273467520815630497

namespace A037270

/-- `n*A006003(n)` -/
def P16273467520815630497.Spec : Prop :=
  ∀ n, P16273467520815630497.a n = A037270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16273467520815630497.correct : P16273467520815630497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037270] [A037270.P16273467520815630497.a, A037270.P2151832567254615611.a] [A006003, A006003.P11212673743670392388.a]

end A037270

/-! ## A037270.P14625927372167340682

`a(n-1)+A005898(n-1)` with `a(0)=0`
-/

namespace A037270.P14625927372167340682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A005898 (n - 1)

end

end A037270.P14625927372167340682

namespace A037270

/-- `a(n-1)+A005898(n-1)` -/
def P14625927372167340682.Spec : Prop :=
  ∀ n, P14625927372167340682.a n = A037270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14625927372167340682.correct : P14625927372167340682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037270] [A037270.P14625927372167340682.a, A037270.P2151832567254615611.a] [A005898, A005898.P8127451400230703254.a]

end A037270

/-! ## A037270.P15508313849739543305

`A000217(n²)`
-/

namespace A037270.P15508313849739543305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n ^ 2)

end

end A037270.P15508313849739543305

namespace A037270

/-- `A000217(n²)` -/
def P15508313849739543305.Spec : Prop :=
  ∀ n, P15508313849739543305.a n = A037270 n

end A037270

/-! ## A037270.P16275649245117911219

`∑{#}[n-1, A317617(C(n, 2)+#+1)]`
-/

namespace A037270.P16275649245117911219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A317617 (Nat.choose n 2 + (k + 1))

end

end A037270.P16275649245117911219

namespace A037270

/-- `∑{#}[n-1, A317617(C(n, 2)+#+1)]` -/
def P16275649245117911219.Spec : Prop :=
  ∀ n, P16275649245117911219.a n = A037270 n

end A037270

/-! ## A037270.P537053800551682724

`n^4-C(n², 2)`
-/

namespace A037270.P537053800551682724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℤ) - (Nat.choose (n ^ 2) 2 : ℤ)

end

end A037270.P537053800551682724

namespace A037270

/-- `n^4-C(n², 2)` -/
def P537053800551682724.Spec : Prop :=
  ∀ n, P537053800551682724.a n = A037270 n

end A037270

/-! ## A037270.P7539860856054971010

`C(n*n, 2)+n*n`
-/

namespace A037270.P7539860856054971010
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n * n) 2 + n * n

end

end A037270.P7539860856054971010

namespace A037270

/-- `C(n*n, 2)+n*n` -/
def P7539860856054971010.Spec : Prop :=
  ∀ n, (P7539860856054971010.a n : ℤ) = A037270 n

end A037270

/-! ## A037270.P13666694251776954655

`∑[2*n]-(n-C(n², 2))`
-/

namespace A037270.P13666694251776954655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - (Nat.choose (n ^ 2) 2 : ℤ))

end

end A037270.P13666694251776954655

namespace A037270

/-- `∑[2*n]-(n-C(n², 2))` -/
def P13666694251776954655.Spec : Prop :=
  ∀ n, P13666694251776954655.a n = A037270 n

end A037270

/-! ## A037270.P15330480297357048809

`n²+lcm(n, n-1)*∑[n]`
-/

namespace A037270.P15330480297357048809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + Int.lcm (n : ℤ) ((n : ℤ) - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A037270.P15330480297357048809

namespace A037270

/-- `n²+lcm(n, n-1)*∑[n]` -/
def P15330480297357048809.Spec : Prop :=
  ∀ n, (P15330480297357048809.a n : ℤ) = A037270 n

end A037270

/-! ## A037270.P2070138126152876334

`n*∑[∑[a(n-1)+3]]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A037270.P2070138126152876334
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A037270.P2070138126152876334

namespace A037270

/-- `n*∑[∑[a(n-1)+3]]` -/
def P2070138126152876334.Spec : Prop :=
  ∀ n, (P2070138126152876334.a n : ℤ) = A037270 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2070138126152876334.correct : P2070138126152876334.Spec := by
  sequence_tactic Tactics.offset_window_closers [A037270] [A037270.P2070138126152876334.f2, A037270.P2070138126152876334.f1, A037270.P2070138126152876334.a, A037270.P2151832567254615611.a] []

end A037270

/-! ## A037270.P9232171099126805461

`floor(A059826(n)/2)`
-/

namespace A037270.P9232171099126805461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A059826 n : ℚ) / 2⌋

end

end A037270.P9232171099126805461

namespace A037270

/-- `floor(A059826(n)/2)` -/
def P9232171099126805461.Spec : Prop :=
  ∀ n, P9232171099126805461.a n = A037270 n

end A037270

/-! ## A037270.P13996741585621130038

`2*A006528(n)-n`
-/

namespace A037270.P13996741585621130038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006528 n - (n : ℤ)

end

end A037270.P13996741585621130038

namespace A037270

/-- `2*A006528(n)-n` -/
def P13996741585621130038.Spec : Prop :=
  ∀ n, P13996741585621130038.a n = A037270 n

end A037270

/-! ## A037270.P548375337323286149

`A054603(n)/2-n`
-/

namespace A037270.P548375337323286149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054603 n : ℚ) / 2 - (n : ℚ)

end

end A037270.P548375337323286149

namespace A037270

/-- `A054603(n)/2-n` -/
def P548375337323286149.Spec : Prop :=
  ∀ n, P548375337323286149.a n = (A037270 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P548375337323286149.correct : P548375337323286149.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A037270, Nat.add_sub_cancel, A037270.P548375337323286149.a, A037270.P2151832567254615611.a, A054603, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A037270, Nat.add_sub_cancel, A037270.P548375337323286149.a, A037270.P2151832567254615611.a, A054603, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A037270

/-! ## A037270.P7628937633839787413

`A071252(n)+A006003(n)`
-/

namespace A037270.P7628937633839787413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071252 n + A006003 n

end

end A037270.P7628937633839787413

namespace A037270

/-- `A071252(n)+A006003(n)` -/
def P7628937633839787413.Spec : Prop :=
  ∀ n, P7628937633839787413.a n = A037270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7628937633839787413.correct : P7628937633839787413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A037270] [A037270.P7628937633839787413.a, A037270.P2151832567254615611.a] [A006003, A006003.P11212673743670392388.a, A071252, A071252.P13937739183146272210.a]

end A037270

/-!
# A037271: Number of steps to reach a prime under "replace n with concatenation of its prime factors" when applied to n-th composite number, or -1 if no such number exists.

The programs for A037271, there is no canonical definition to state claims against.
-/

/-! ## A037271.P13737566231540607199

`A037273(lt[2, ∏{e}[n², #]])`
-/

namespace A037271.P13737566231540607199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037273 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A037271.P13737566231540607199

/-! ## A037271.P4928952869707243003

`filter[A037273(n+2), A079421(#)]`
-/

namespace A037271.P4928952869707243003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037273 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079421 (f1 j).toNat = 1) n)

end

end A037271.P4928952869707243003

/-! ## A037271.P2498551129717184703

`filter[A037273(n+2), A109720(#)]`
-/

namespace A037271.P2498551129717184703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037273 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A109720 (f1 j).toNat = 1) n)

end

end A037271.P2498551129717184703

/-! ## A037271.P15824296810890883007

`filter[A037273(n+2), A145568(#)]`
-/

namespace A037271.P15824296810890883007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037273 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145568 (f1 j).toNat = 1) n)

end

end A037271.P15824296810890883007

/-! ## A037271.P18424026672409979958

`filter[A037273(n+2), A168046(#)]`
-/

namespace A037271.P18424026672409979958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037273 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A037271.P18424026672409979958

/-!
# A037272: Primes reached in A037271, or -1 if no such prime exists.

The programs for A037272, there is no canonical definition to state claims against.
-/

/-! ## A037272.P12738131266169909052

`A037274(A002808(n+1))`
-/

namespace A037272.P12738131266169909052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037274 (A002808 (n + 1)).toNat

end

end A037272.P12738131266169909052

/-!
# A037275: Subsequence of record holders in A037274.

The programs for A037275, there is no canonical definition to state claims against.
-/

/-! ## A037275.P4036643148213995233

`record[A037274(n+1)]`
-/

namespace A037275.P4036643148213995233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037275.P4036643148213995233

/-!
# A037276: Start with 1; for n>1, replace n with the concatenation of its prime factors in increasing order.

The programs for A037276, there is no canonical definition to state claims against.
-/

/-! ## A037276.P11505563667467008006

`A289660(1+n)+1+n`
-/

namespace A037276.P11505563667467008006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289660 (1 + n) + 1 + (n : ℤ)

end

end A037276.P11505563667467008006

/-! ## A037276.P12662789396726130894

`A087712(A064988(n+1))`
-/

namespace A037276.P12662789396726130894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (A064988 (n + 1)).toNat

end

end A037276.P12662789396726130894

/-! ## A037276.P7434655849363546928

`A073647(A078213(n+1))`
-/

namespace A037276.P7434655849363546928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073647 (A078213 (n + 1)).toNat

end

end A037276.P7434655849363546928

/-!
# A037277: Replace n with concatenation of its divisors >1.

The programs for A037277, there is no canonical definition to state claims against.
-/

/-! ## A037277.P15210328358721668556

`A048794(A034729(n+1)-1)`
-/

namespace A037277.P15210328358721668556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048794 (A034729 (n + 1) - 1).toNat

end

end A037277.P15210328358721668556

/-! ## A037277.P17919724074994713895

`A004176(A037278(n+1))`
-/

namespace A037277.P17919724074994713895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004176 (A037278 (n + 1)).toNat

end

end A037277.P17919724074994713895

/-!
# A037278: Replace n with concatenation of its divisors.

The programs for A037278, there is no canonical definition to state claims against.
-/

/-! ## A037278.P3652506323966442508

`A048794(∑{d}[n+1, 2^(#-1)])`
-/

namespace A037278.P3652506323966442508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048794 (SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f1 n), (2 : ℚ) ^ ((d : ℤ) - 1 : ℤ))).toNat

end

end A037278.P3652506323966442508

/-! ## A037278.P3925947741715509919

`A087712(A275700(n+1))`
-/

namespace A037278.P3925947741715509919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087712 (A275700 (n + 1)).toNat

end

end A037278.P3925947741715509919

/-! ## A037278.P5441080608921597687

`A129476(A004928(n+1))`
-/

namespace A037278.P5441080608921597687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129476 (A004928 (n + 1)).toNat

end

end A037278.P5441080608921597687

/-! ## A037278.P10112733402435124484

`A086068(A055895(n+1))`
-/

namespace A037278.P10112733402435124484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086068 (A055895 (n + 1)).toNat

end

end A037278.P10112733402435124484

/-!
# A037279: If n is composite, replace n with the concatenation of its nontrivial divisors, otherwise a(n) = n.

The programs for A037279, there is no canonical definition to state claims against.
-/

/-! ## A037279.P13172421567217807058

`A106708(n+1)+C(A006530(n+1), n)`
-/

namespace A037279.P13172421567217807058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106708 (n + 1) + (Nat.choose (A006530 (n + 1)).toNat n : ℤ)

end

end A037279.P13172421567217807058

/-! ## A037279.P5809632480833577072

`A106708(n+1)+C(A014963(n+1), n)`
-/

namespace A037279.P5809632480833577072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106708 (n + 1) + (Nat.choose (A014963 (n + 1)).toNat n : ℤ)

end

end A037279.P5809632480833577072

/-! ## A037279.P4712777590231487346

`A106708(n+1)+C(A020639(n+1), n)`
-/

namespace A037279.P4712777590231487346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106708 (n + 1) + (Nat.choose (A020639 (n + 1)).toNat n : ℤ)

end

end A037279.P4712777590231487346

/-! ## A037279.P18040795588028343780

`A014963(n+1)+A106708(n+1)-A182936(n+1)`
-/

namespace A037279.P18040795588028343780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1) + (A106708 (n + 1) - A182936 (n + 1))

end

end A037279.P18040795588028343780

/-!
# A037280: If n is composite replace n with the concatenation of its nontrivial divisors [ A037279 ] then divide out any factors of 2.

The programs for A037280, there is no canonical definition to state claims against.
-/

/-! ## A037280.P12728545598173782189

`A037279(n+1)/gcd(A000079(n), A037279(n+1))`
-/

namespace A037280.P12728545598173782189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037279 (n + 1) : ℚ) / (Int.gcd (A000079 n) (A037279 (n + 1)) : ℚ)

end

end A037280.P12728545598173782189

/-! ## A037280.P845968013132069510

`lcm(A000079(n), A037279(n+1))/A000079(n)`
-/

namespace A037280.P845968013132069510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000079 n) (A037279 (n + 1)) : ℚ) / (A000079 n : ℚ)

end

end A037280.P845968013132069510

/-! ## A037280.P18054932063260388196

`A000265(A037279(n+1))`
-/

namespace A037280.P18054932063260388196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A037279 (n + 1)).toNat

end

end A037280.P18054932063260388196

/-! ## A037280.P7639700861395715696

`A171435(2*A037279(n+1))`
-/

namespace A037280.P7639700861395715696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (2 * A037279 (n + 1)).toNat

end

end A037280.P7639700861395715696

/-! ## A037280.P11743309044388428173

`A302044(2*A037279(n+1))`
-/

namespace A037280.P11743309044388428173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (2 * A037279 (n + 1)).toNat

end

end A037280.P11743309044388428173

/-!
# A037282: Scan n from left to right once, erasing any primes.

The programs for A037282, there is no canonical definition to state claims against.
-/

/-! ## A037282.P15542647650522657951

`(n+1)%A099375(A324158(n+1))`
-/

namespace A037282.P15542647650522657951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A099375 (A324158 (n + 1)).toNat)

end

end A037282.P15542647650522657951

/-! ## A037282.P6853519765027300625

`A191558(n+1)^A038769(A000016(n))`
-/

namespace A037282.P6853519765027300625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191558 (n + 1) : ℚ) ^ (A038769 (A000016 n).toNat : ℤ)

end

end A037282.P6853519765027300625

/-! ## A037282.P8828448692645798262

`gcd(A016389(A347798(n)), A191558(n+1))`
-/

namespace A037282.P8828448692645798262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016389 (A347798 n).toNat) (A191558 (n + 1))

end

end A037282.P8828448692645798262

/-! ## A037282.P8058340039950440557

`A191558(n+1)%A029912(A127542(or(2, n)))`
-/

namespace A037282.P8058340039950440557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191558 (n + 1)) (A029912 (A127542 (Nat.lor 2 n)).toNat)

end

end A037282.P8058340039950440557

/-! ## A037282.P18057156904522492077

`A191558(n+1)^A382080(A029447(n+1))`
-/

namespace A037282.P18057156904522492077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191558 (n + 1) : ℚ) ^ (A382080 (A029447 (n + 1)).toNat : ℤ)

end

end A037282.P18057156904522492077

/-!
# A037283: Replace n with concatenation of its odd divisors.

The programs for A037283, there is no canonical definition to state claims against.
-/

/-! ## A037283.P11662686995074308608

`A037286(A025480(n))`
-/

namespace A037283.P11662686995074308608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037286 (A025480 n).toNat

end

end A037283.P11662686995074308608

/-! ## A037283.P377719639270641592

`A037278((n+1)/and(n+1, -(n+1)))`
-/

namespace A037283.P377719639270641592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037278 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

end

end A037283.P377719639270641592

/-!
# A037284: Replace n with concatenation of its odd divisors >1.

The programs for A037284, there is no canonical definition to state claims against.
-/

/-! ## A037284.P5779774387810495870

`A037287(((n+1)/2^val(n+1, 2)+1)/2-1)`
-/

namespace A037284.P5779774387810495870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037287 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1) / 2 - 1)).toNat

end

end A037284.P5779774387810495870

/-! ## A037284.P1318896821668724386

`A037285(2*(n+1))`
-/

namespace A037284.P1318896821668724386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037285 (2 * (n + 1))

end

end A037284.P1318896821668724386

/-! ## A037284.P4512556950752165815

`A037277(A000265(n+1))`
-/

namespace A037284.P4512556950752165815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037277 (A000265 (n + 1)).toNat

end

end A037284.P4512556950752165815

/-! ## A037284.P7795479368773873516

`A217657(A037283(n+1))`
-/

namespace A037284.P7795479368773873516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217657 (A037283 (n + 1)).toNat

end

end A037284.P7795479368773873516

/-!
# A037285: Replace n with concatenation of its nontrivial odd divisors.

The programs for A037285, there is no canonical definition to state claims against.
-/

/-! ## A037285.P6469048761031072584

`min(A037284(n+1), A106708(n+1))`
-/

namespace A037285.P6469048761031072584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A037284 (n + 1)) (A106708 (n + 1))

end

end A037285.P6469048761031072584

/-! ## A037285.P8328064087506302483

`A084317(A171435(n+1)^A227578(n))`
-/

namespace A037285.P8328064087506302483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084317 (SequenceMachineLib.roundAway ((A171435 (n + 1) : ℚ) ^ (A227578 n : ℤ))).toNat

end

end A037285.P8328064087506302483

/-!
# A037286: Replace 2n+1 with concatenation of its divisors.

The programs for A037286, there is no canonical definition to state claims against.
-/

/-! ## A037286.P5568095054894914526

`A037283(Δ[n²])`
-/

namespace A037286.P5568095054894914526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037283 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037286.P5568095054894914526

/-! ## A037286.P13181992998044597199

`A037278(Δ[n²])`
-/

namespace A037286.P13181992998044597199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037278 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037286.P13181992998044597199

/-!
# A037287: Replace 2n+1 with concatenation of its divisors >1.

The programs for A037287, there is no canonical definition to state claims against.
-/

/-! ## A037287.P6437887322614205653

`A037284(Δ[n²])`
-/

namespace A037287.P6437887322614205653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037284 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037287.P6437887322614205653

/-! ## A037287.P15449591229704207949

`A037285(4*n+2)`
-/

namespace A037287.P15449591229704207949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037285 (4 * n + 2)

end

end A037287.P15449591229704207949

/-! ## A037287.P14210718343837297701

`A037277(Δ[n²])`
-/

namespace A037287.P14210718343837297701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037277 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037287.P14210718343837297701

/-!
# A037288: Replace 2n+1 with concatenation of its nontrivial divisors.

The programs for A037288, there is no canonical definition to state claims against.
-/

/-! ## A037288.P9395152173803800354

`A037285(Δ[n²])`
-/

namespace A037288.P9395152173803800354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037285 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037288.P9395152173803800354

/-! ## A037288.P14034070458347773828

`A106708(2*n+1-A096501(2*n+1))`
-/

namespace A037288.P14034070458347773828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106708 ((2 * n + 1 : ℤ) - A096501 (2 * n + 1)).toNat

end

end A037288.P14034070458347773828

/-! ## A037288.P5672481716189589644

`A106708(Δ[n²])`
-/

namespace A037288.P5672481716189589644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106708 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A037288.P5672481716189589644

/-! ## A037288.P9082329560922091926

`A037279(2*n+1)*A066247(2*n+1)`
-/

namespace A037288.P9082329560922091926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037279 (2 * n + 1) * A066247 (2 * n + 1)

end

end A037288.P9082329560922091926

/-! ## A037288.P1693294693064856558

`lcm(A037279(2*n+1), A182936(2*n+1))`
-/

namespace A037288.P1693294693064856558
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A037279 (2 * n + 1)) (A182936 (2 * n + 1))

end

end A037288.P1693294693064856558

/-! ## A037288.P1409626660668401025

`floor(atan(A325765(2*n)))*A037279(2*n+1)`
-/

namespace A037288.P1409626660668401025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A325765 (2 * n) : ℝ)⌋ * A037279 (2 * n + 1)

end

end A037288.P1409626660668401025

/-! ## A037288.P8211002353507258833

`A001222(A085392(2*n+1))*A037279(2*n+1)`
-/

namespace A037288.P8211002353507258833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A085392 (2 * n + 1)).toNat * A037279 (2 * n + 1)

end

end A037288.P8211002353507258833

/-! ## A037288.P3958743081124911551

`A037279(2*n+1)*A284939(A281118(2*n+1))`
-/

namespace A037288.P3958743081124911551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037279 (2 * n + 1) * A284939 (A281118 (2 * n + 1)).toNat

end

end A037288.P3958743081124911551

/-!
# A037289: Number of commutative rings with n elements.

The programs for A037289, there is no canonical definition to state claims against.
-/

/-! ## A037289.P7418035550647874396

`A342375(n+1)+A127707(n+1)`
-/

namespace A037289.P7418035550647874396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342375 (n + 1) + A127707 (n + 1)

end

end A037289.P7418035550647874396

/-! ## A037289.P13504293841335528039

`A027623(n+1)-A209401(n+1)`
-/

namespace A037289.P13504293841335528039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 (n + 1) - A209401 (n + 1)

end

end A037289.P13504293841335528039

/-! ## A037289.P8418377045814922571

`A037234(n+1)-A209401(n+1)`
-/

namespace A037289.P8418377045814922571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037234 (n + 1) - A209401 (n + 1)

end

end A037289.P8418377045814922571

/-! ## A037289.P5535020475163873122

`A342375(n+1)+A061069(A037291(n+1))`
-/

namespace A037289.P5535020475163873122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342375 (n + 1) + A061069 (A037291 (n + 1)).toNat

end

end A037289.P5535020475163873122

/-! ## A037289.P2021543050084924892

`A027623(n+1)-(A342376(n+1)+A127708(n+1))`
-/

namespace A037289.P2021543050084924892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 (n + 1) - (A342376 (n + 1) + A127708 (n + 1))

end

end A037289.P2021543050084924892

/-!
# A037290: Number of self-converse rings (isomorphic to inverse) with n elements.

The programs for A037290, there is no canonical definition to state claims against.
-/

/-! ## A037290.P6170260321063158721

`2*A038036(n+1)-A027623(n+1)`
-/

namespace A037290.P6170260321063158721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038036 (n + 1) - A027623 (n + 1)

end

end A037290.P6170260321063158721

/-! ## A037290.P4469304283128089079

`2*A038036(n+1)-A037234(n+1)`
-/

namespace A037290.P4469304283128089079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038036 (n + 1) - A037234 (n + 1)

end

end A037290.P4469304283128089079

/-! ## A037290.P14014217575377835277

`A005843(A038036(n+1))-A037234(n+1)`
-/

namespace A037290.P14014217575377835277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A038036 (n + 1)).toNat - A037234 (n + 1)

end

end A037290.P14014217575377835277

/-! ## A037290.P6907476734840166245

`A104464(A038036(n+1))`
-/

namespace A037290.P6907476734840166245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104464 (A038036 (n + 1)).toNat

end

end A037290.P6907476734840166245

/-! ## A037290.P12130450221903032714

`A117923(A037289(n+1))`
-/

namespace A037290.P12130450221903032714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117923 (A037289 (n + 1)).toNat

end

end A037290.P12130450221903032714

/-!
# A037291: Number of rings with 1 containing n elements.

The programs for A037291, there is no canonical definition to state claims against.
-/

/-! ## A037291.P4207270229809452446

`A127708(n+1)+A127707(n+1)`
-/

namespace A037291.P4207270229809452446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127708 (n + 1) + A127707 (n + 1)

end

end A037291.P4207270229809452446

/-! ## A037291.P10674942129341949195

`A127707(1+n)+A034270(A396548(n+1))`
-/

namespace A037291.P10674942129341949195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127707 (1 + n) + A034270 (A396548 (n + 1)).toNat

end

end A037291.P10674942129341949195

/-! ## A037291.P6534315044909397948

`A127707(n+1)+A112624(n+1)-A071521(A112624(n+1))`
-/

namespace A037291.P6534315044909397948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127707 (n + 1) + (A112624 (n + 1) - A071521 (A112624 (n + 1)).toNat)

end

end A037291.P6534315044909397948

/-! ## A037291.P11259999684797315494

`A207333(A127707(n+1))`
-/

namespace A037291.P11259999684797315494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207333 (A127707 (n + 1)).toNat

end

end A037291.P11259999684797315494

/-! ## A037291.P15475966474028482492

`A101771(A127707(n+1)-1)`
-/

namespace A037291.P15475966474028482492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101771 (A127707 (n + 1) - 1).toNat

end

end A037291.P15475966474028482492

/-!
# A037292: Number of nonassociative rings with n elements.

The programs for A037292, there is no canonical definition to state claims against.
-/

/-! ## A037292.P5991936859584365904

`A000007(n)+Δ[A118477(A028310(n))]`
-/

namespace A037292.P5991936859584365904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118477 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A037292.P5991936859584365904

/-! ## A037292.P11032980265869098998

`Δ[A118477(A028310(n))]^(A000040(n+1)%2)`
-/

namespace A037292.P11032980265869098998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118477 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ)

end

end A037292.P11032980265869098998

/-! ## A037292.P13773279973683568552

`A118477(n+1)+A000007(n)-A118477(A028310(n))`
-/

namespace A037292.P13773279973683568552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118477 (n + 1) + (A000007 n - A118477 (A028310 n).toNat)

end

end A037292.P13773279973683568552

/-!
# A037293: a(n) = Sum_{i=0..2^(n-1)} binomial(2^(n-1), i)^2.

The programs for A037293, the canonical program `A037293.P6104022534626570522` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A037293 has offset 0).

The definition of A037293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A037293.P6104022534626570522

`A001405(2^n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A037293

/-- `A001405(2^n)` -/
def P6104022534626570522.Spec : Prop :=
  ∀ n, P6104022534626570522.a n = A037293 n

theorem P6104022534626570522.correct : P6104022534626570522.Spec := by
  intro n
  simp only [A037293]

end A037293

/-! ## A037293.P200687491534014051

`record[C(2*n, and(n, -n))]`
-/

namespace A037293.P200687491534014051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) (Int.land (n : ℤ) (-(n : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037293.P200687491534014051

namespace A037293

/-- `record[C(2*n, and(n, -n))]` -/
def P200687491534014051.Spec : Prop :=
  ∀ n, (P200687491534014051.a n : ℤ) = A037293 n

end A037293

/-! ## A037293.P7661706742916173998

`C(2^n, floor(2^(n-1)))`
-/

namespace A037293.P7661706742916173998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ n) ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat

end

end A037293.P7661706742916173998

namespace A037293

/-- `C(2^n, floor(2^(n-1)))` -/
def P7661706742916173998.Spec : Prop :=
  ∀ n, (P7661706742916173998.a n : ℤ) = A037293 n

end A037293

/-! ## A037293.P10860915957566425709

`record[C(2^ceil(log2(n+1)), n)]`
-/

namespace A037293.P10860915957566425709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A037293.P10860915957566425709

namespace A037293

/-- `record[C(2^ceil(log2(n+1)), n)]` -/
def P10860915957566425709.Spec : Prop :=
  ∀ n, (P10860915957566425709.a n : ℤ) = A037293 n

end A037293

/-! ## A037293.P1136806896704044821

`A056040(2^n)`
-/

namespace A037293.P1136806896704044821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (2 ^ n)

end

end A037293.P1136806896704044821

namespace A037293

/-- `A056040(2^n)` -/
def P1136806896704044821.Spec : Prop :=
  ∀ n, P1136806896704044821.a n = A037293 n

end A037293

/-!
# A037294: Number of (s,2) gates.

The programs for A037294, there is no canonical definition to state claims against.
-/

/-! ## A037294.P8667394196792001425

`A360489(n+2)-1`
-/

namespace A037294.P8667394196792001425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360489 (n + 2) - 1

end

end A037294.P8667394196792001425

/-! ## A037294.P13671555744281715900

`∑[A091360(1+n)]`
-/

namespace A037294.P13671555744281715900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091360 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037294.P13671555744281715900

/-! ## A037294.P8834933300429409341

`∑[1+∑[A000219(n+1)]]`
-/

namespace A037294.P8834933300429409341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000219 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037294.P8834933300429409341

/-! ## A037294.P2915759173952331711

`A391486(n+1)+∑[n+1]`
-/

namespace A037294.P2915759173952331711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391486 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A037294.P2915759173952331711

/-! ## A037294.P10925692565441830412

`∑[∑[∑[A191659(n)]+1]+1]`
-/

namespace A037294.P10925692565441830412
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191659 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037294.P10925692565441830412

/-! ## A037294.P15468252384540285724

`A091360(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A037294.P15468252384540285724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A091360 (n + 1) + a (n - 1)

end

end A037294.P15468252384540285724

/-! ## A037294.P11050006833339869673

`∑[A091355(2*(n+1)²)]`
-/

namespace A037294.P11050006833339869673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091355 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A037294.P11050006833339869673

/-!
# A037295: Number of (s,3) gates.

The programs for A037295, there is no canonical definition to state claims against.
-/

/-! ## A037295.P18377942780783280054

`A391484(A167614(n+1))`
-/

namespace A037295.P18377942780783280054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391484 (A167614 (n + 1)).toNat

end

end A037295.P18377942780783280054

/-!
# A037296: Number of (s,4) gates.

The programs for A037296, there is no canonical definition to state claims against.
-/

/-! ## A037296.P12376104460912607112

`A391484(A374004(n+1))`
-/

namespace A037296.P12376104460912607112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391484 (A374004 (n + 1)).toNat

end

end A037296.P12376104460912607112

/-!
# A037297: Number of (s,5) gates.

The programs for A037297, there is no canonical definition to state claims against.
-/

/-! ## A037297.P1879078894789197419

`A391484(A374005(n+1))`
-/

namespace A037297.P1879078894789197419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391484 (A374005 (n + 1)).toNat

end

end A037297.P1879078894789197419

/-!
# A037298: Number of (s,6) gates.

The programs for A037298, there is no canonical definition to state claims against.
-/

/-! ## A037298.P4526479549101864558

`A391484(A374007(n+1))`
-/

namespace A037298.P4526479549101864558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391484 (A374007 (n + 1)).toNat

end

end A037298.P4526479549101864558

