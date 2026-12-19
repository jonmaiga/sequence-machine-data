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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A163602: First differences of A161753.

The programs for A163602, the canonical program `A163602.P924882261121524970` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163602 has offset 1).

The definition of A163602 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A161753, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163602.P924882261121524970

`A161753(n+2)-A161753(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A163602

/-- `A161753(n+2)-A161753(n+1)` -/
def P924882261121524970.Spec : Prop :=
  ∀ n, P924882261121524970.a n = A163602 (n + 1)

theorem P924882261121524970.correct : P924882261121524970.Spec := by
  intro n
  simp only [A163602, Nat.add_sub_cancel]

end A163602

/-! ## A163602.P13105635471712428497

`Δ[comp[record[∏{p}[2*n+1, #-1]]+1]^2]`
-/

namespace A163602.P13105635471712428497
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P13105635471712428497

namespace A163602

/-- `Δ[comp[record[∏{p}[2*n+1, #-1]]+1]^2]` -/
def P13105635471712428497.Spec : Prop :=
  ∀ n, P13105635471712428497.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P8579345581804560619

`Δ[comp[A060264(n)]²]`
-/

namespace A163602.P8579345581804560619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060264 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P8579345581804560619

namespace A163602

/-- `Δ[comp[A060264(n)]²]` -/
def P8579345581804560619.Spec : Prop :=
  ∀ n, P8579345581804560619.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P468858654457461471

`Δ[comp[A129543(n)]²]`
-/

namespace A163602.P468858654457461471
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129543 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P468858654457461471

namespace A163602

/-- `Δ[comp[A129543(n)]²]` -/
def P468858654457461471.Spec : Prop :=
  ∀ n, P468858654457461471.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P14680607223830319401

`Δ[comp[A134204(n)]²]`
-/

namespace A163602.P14680607223830319401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134204 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P14680607223830319401

namespace A163602

/-- `Δ[comp[A134204(n)]²]` -/
def P14680607223830319401.Spec : Prop :=
  ∀ n, P14680607223830319401.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P18072386883640697052

`Δ[comp[A151800(n)]²]`
-/

namespace A163602.P18072386883640697052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P18072386883640697052

namespace A163602

/-- `Δ[comp[A151800(n)]²]` -/
def P18072386883640697052.Spec : Prop :=
  ∀ n, P18072386883640697052.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P14124623382605567116

`Δ[comp[A162753(n)]²]`
-/

namespace A163602.P14124623382605567116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P14124623382605567116

namespace A163602

/-- `Δ[comp[A162753(n)]²]` -/
def P14124623382605567116.Spec : Prop :=
  ∀ n, P14124623382605567116.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P13487047073216194479

`Δ[A141468(1+n)²]`
-/

namespace A163602.P13487047073216194479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163602.P13487047073216194479

namespace A163602

/-- `Δ[A141468(1+n)²]` -/
def P13487047073216194479.Spec : Prop :=
  ∀ n, P13487047073216194479.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P9320676712908485478

`Δ[comp[Δ[A007504(n)]]²]`
-/

namespace A163602.P9320676712908485478
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P9320676712908485478

namespace A163602

/-- `Δ[comp[Δ[A007504(n)]]²]` -/
def P9320676712908485478.Spec : Prop :=
  ∀ n, P9320676712908485478.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P7592642747001837152

`Δ[A141468(n+1)^2]`
-/

namespace A163602.P7592642747001837152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163602.P7592642747001837152

namespace A163602

/-- `Δ[A141468(n+1)^2]` -/
def P7592642747001837152.Spec : Prop :=
  ∀ n, P7592642747001837152.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P4896379001409157677

`Δ[comp[A000040(n+1)]²]`
-/

namespace A163602.P4896379001409157677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P4896379001409157677

namespace A163602

/-- `Δ[comp[A000040(n+1)]²]` -/
def P4896379001409157677.Spec : Prop :=
  ∀ n, P4896379001409157677.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P5450996107474655127

`Δ[comp[A108546(n+1)]²]`
-/

namespace A163602.P5450996107474655127
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108546 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P5450996107474655127

namespace A163602

/-- `Δ[comp[A108546(n+1)]²]` -/
def P5450996107474655127.Spec : Prop :=
  ∀ n, P5450996107474655127.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P17100219734082509092

`Δ[comp[A387143(n+1)]²]`
-/

namespace A163602.P17100219734082509092
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387143 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P17100219734082509092

namespace A163602

/-- `Δ[comp[A387143(n+1)]²]` -/
def P17100219734082509092.Spec : Prop :=
  ∀ n, P17100219734082509092.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P14918754727494216988

`Δ[comp[A008578(n+2)]²]`
-/

namespace A163602.P14918754727494216988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P14918754727494216988

namespace A163602

/-- `Δ[comp[A008578(n+2)]²]` -/
def P14918754727494216988.Spec : Prop :=
  ∀ n, P14918754727494216988.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P9879338612332913309

`Δ[comp[A020639(n+2)]²]`
-/

namespace A163602.P9879338612332913309
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P9879338612332913309

namespace A163602

/-- `Δ[comp[A020639(n+2)]²]` -/
def P9879338612332913309.Spec : Prop :=
  ∀ n, P9879338612332913309.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P13025373123875459956

`Δ[comp[A151799(n+3)]²]`
-/

namespace A163602.P13025373123875459956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (n + 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P13025373123875459956

namespace A163602

/-- `Δ[comp[A151799(n+3)]²]` -/
def P13025373123875459956.Spec : Prop :=
  ∀ n, P13025373123875459956.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P11638614969831009659

`Δ[comp[A006530(2*(n+1))]²]`
-/

namespace A163602.P11638614969831009659
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P11638614969831009659

namespace A163602

/-- `Δ[comp[A006530(2*(n+1))]²]` -/
def P11638614969831009659.Spec : Prop :=
  ∀ n, P11638614969831009659.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P4661817002044590616

`Δ[comp[A014692(n+1)+n]²]`
-/

namespace A163602.P4661817002044590616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014692 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P4661817002044590616

namespace A163602

/-- `Δ[comp[A014692(n+1)+n]²]` -/
def P4661817002044590616.Spec : Prop :=
  ∀ n, P4661817002044590616.a n = A163602 (n + 1)

end A163602

/-! ## A163602.P11507963433889242827

`Δ[∪[A018252(n+1), n²]²]`
-/

namespace A163602.P11507963433889242827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A163602.P11507963433889242827

namespace A163602

/-- `Δ[∪[A018252(n+1), n²]²]` -/
def P11507963433889242827.Spec : Prop :=
  ∀ n, P11507963433889242827.a n = A163602 (n + 1)

end A163602

/-!
# A163603: Numbers k such that prime(k) == 5 (mod 7).

The programs for A163603, the canonical program `A163603.P6748960401507520383` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163603 has offset 1).

The definition of A163603 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A045458, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163603.P6748960401507520383

`A000720(A045458(n+1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163603

/-- `A000720(A045458(n+1))` -/
def P6748960401507520383.Spec : Prop :=
  ∀ n, P6748960401507520383.a n = A163603 (n + 1)

theorem P6748960401507520383.correct : P6748960401507520383.Spec := by
  intro n
  simp only [A163603, Nat.add_sub_cancel]

end A163603

/-! ## A163603.P8569565948633479315

`eq[5, A000040(n+1)%7]+1`
-/

namespace A163603.P8569565948633479315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A163603.P8569565948633479315

namespace A163603

/-- `eq[5, A000040(n+1)%7]+1` -/
def P8569565948633479315.Spec : Prop :=
  ∀ n, (P8569565948633479315.a n : ℤ) = A163603 (n + 1)

end A163603

/-! ## A163603.P17517673168897090904

`A000720(p?[7*n-2])`
-/

namespace A163603.P17517673168897090904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P17517673168897090904

namespace A163603

/-- `A000720(p?[7*n-2])` -/
def P17517673168897090904.Spec : Prop :=
  ∀ n, P17517673168897090904.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P15343572393021739726

`A061395(p?[7*n-2])`
-/

namespace A163603.P15343572393021739726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P15343572393021739726

namespace A163603

/-- `A061395(p?[7*n-2])` -/
def P15343572393021739726.Spec : Prop :=
  ∀ n, P15343572393021739726.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P11863339901989774234

`record[A061395(7*n+5)]`
-/

namespace A163603.P11863339901989774234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (7 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163603.P11863339901989774234

namespace A163603

/-- `record[A061395(7*n+5)]` -/
def P11863339901989774234.Spec : Prop :=
  ∀ n, P11863339901989774234.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P16866491164915378137

`record[A303753(A016969(n)+n)]`
-/

namespace A163603.P16866491164915378137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303753 (A016969 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163603.P16866491164915378137

namespace A163603

/-- `record[A303753(A016969(n)+n)]` -/
def P16866491164915378137.Spec : Prop :=
  ∀ n, P16866491164915378137.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P580779311917537984

`lt[1, A268354(A052147(n+1))]+1`
-/

namespace A163603.P580779311917537984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268354 (A052147 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A163603.P580779311917537984

namespace A163603

/-- `lt[1, A268354(A052147(n+1))]+1` -/
def P580779311917537984.Spec : Prop :=
  ∀ n, (P580779311917537984.a n : ℤ) = A163603 (n + 1)

end A163603

/-! ## A163603.P5715055703091043176

`lt[1, A268354(A048974(n+1))]+2`
-/

namespace A163603.P5715055703091043176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268354 (A048974 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A163603.P5715055703091043176

namespace A163603

/-- `lt[1, A268354(A048974(n+1))]+2` -/
def P5715055703091043176.Spec : Prop :=
  ∀ n, (P5715055703091043176.a n : ℤ) = A163603 (n + 1)

end A163603

/-! ## A163603.P573709938439153375

`record[A289508(A017041(n))]`
-/

namespace A163603.P573709938439153375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A017041 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163603.P573709938439153375

namespace A163603

/-- `record[A289508(A017041(n))]` -/
def P573709938439153375.Spec : Prop :=
  ∀ n, P573709938439153375.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P12757155532015625999

`record[A049084(6*n+5+n)]`
-/

namespace A163603.P12757155532015625999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (6 * n + 5 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163603.P12757155532015625999

namespace A163603

/-- `record[A049084(6*n+5+n)]` -/
def P12757155532015625999.Spec : Prop :=
  ∀ n, P12757155532015625999.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P2333835592006549045

`A230980(p?[6*n+5+n])`
-/

namespace A163603.P2333835592006549045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 5 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A163603.P2333835592006549045

namespace A163603

/-- `A230980(p?[6*n+5+n])` -/
def P2333835592006549045.Spec : Prop :=
  ∀ n, P2333835592006549045.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P5362829236229904726

`A003963(p?[A017017(n)+2])`
-/

namespace A163603.P5362829236229904726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P5362829236229904726

namespace A163603

/-- `A003963(p?[A017017(n)+2])` -/
def P5362829236229904726.Spec : Prop :=
  ∀ n, P5362829236229904726.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P5203898614862108168

`A026233(p?[A017017(n)+2])`
-/

namespace A163603.P5203898614862108168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026233 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P5203898614862108168

namespace A163603

/-- `A026233(p?[A017017(n)+2])` -/
def P5203898614862108168.Spec : Prop :=
  ∀ n, P5203898614862108168.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P4803912762710453589

`A026238(p?[A017017(n)+2])`
-/

namespace A163603.P4803912762710453589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P4803912762710453589

namespace A163603

/-- `A026238(p?[A017017(n)+2])` -/
def P4803912762710453589.Spec : Prop :=
  ∀ n, P4803912762710453589.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P4476401947965258959

`A049084(p?[A017017(n)+2])`
-/

namespace A163603.P4476401947965258959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P4476401947965258959

namespace A163603

/-- `A049084(p?[A017017(n)+2])` -/
def P4476401947965258959.Spec : Prop :=
  ∀ n, P4476401947965258959.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P9933261483759686026

`A055396(p?[A017017(n)+2])`
-/

namespace A163603.P9933261483759686026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P9933261483759686026

namespace A163603

/-- `A055396(p?[A017017(n)+2])` -/
def P9933261483759686026.Spec : Prop :=
  ∀ n, P9933261483759686026.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P901060164789958708

`A056239(p?[A017017(n)+2])`
-/

namespace A163603.P901060164789958708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017017 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A163603.P901060164789958708

namespace A163603

/-- `A056239(p?[A017017(n)+2])` -/
def P901060164789958708.Spec : Prop :=
  ∀ n, P901060164789958708.a n = A163603 (n + 1)

end A163603

/-! ## A163603.P13389188054717502052

`record[A324729(A016969(n)+n)]`
-/

namespace A163603.P13389188054717502052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324729 (A016969 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163603.P13389188054717502052

namespace A163603

/-- `record[A324729(A016969(n)+n)]` -/
def P13389188054717502052.Spec : Prop :=
  ∀ n, P13389188054717502052.a n = A163603 (n + 1)

end A163603

/-!
# A163604: a(n) = ((3+2*sqrt(2))*(4+sqrt(2))^n + (3-2*sqrt(2))*(4-sqrt(2))^n)/2.

The programs for A163604, the canonical program `A163604.P3823398551746103365` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163604 has offset 0).

The definition of A163604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((3+2*sqrt(2))*(4+sqrt(2))^n+(3-2*sqrt(2))*(4-sqrt(2))^n)/2` (program `A163604.P15834864374396931026`, by `A163604.P15834864374396931026.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163604.P8676530434498847246

`ogf((3-8x)/(1-8x+14x^2))`
-/

namespace A163604.P8676530434498847246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -8] [1, -8, 14] n

end

end A163604.P8676530434498847246

namespace A163604

/-- `ogf((3-8x)/(1-8x+14x^2))` -/
def P8676530434498847246.Spec : Prop :=
  ∀ n, P8676530434498847246.a n = A163604 n

/-- Found by the tactic `generating_function`. -/
theorem P8676530434498847246.correct : P8676530434498847246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163604, Nat.add_sub_cancel, A163604.P8676530434498847246.a, A163604.P3823398551746103365.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163604

/-! ## A163604.P3823398551746103365

`8*a(n-1)-14*a(n-2)` with `a(0)=3, a(1)=16`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163604

/-- `8*a(n-1)-14*a(n-2)` -/
def P3823398551746103365.Spec : Prop :=
  ∀ n, P3823398551746103365.a n = A163604 n

theorem P3823398551746103365.correct : P3823398551746103365.Spec := by
  intro n
  simp only [A163604]

end A163604

/-! ## A163604.P15834864374396931026

`((3+2*sqrt(2))*(4+sqrt(2))^n+(3-2*sqrt(2))*(4-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163604.P15834864374396931026
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (2 : ℝ)) * (4 + Real.sqrt (2 : ℝ)) ^ n + (3 - 2 * Real.sqrt (2 : ℝ)) * (4 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163604.P15834864374396931026

namespace A163604

/-- `((3+2*sqrt(2))*(4+sqrt(2))^n+(3-2*sqrt(2))*(4-sqrt(2))^n)/2` -/
def P15834864374396931026.Spec : Prop :=
  ∀ n, P15834864374396931026.a n = (A163604 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15834864374396931026.correct : P15834864374396931026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163604, Nat.add_sub_cancel, A163604.P15834864374396931026.a, A163604.P3823398551746103365.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163604, Nat.add_sub_cancel, A163604.P15834864374396931026.a, A163604.P3823398551746103365.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163604

/-! ## A163604.P2380759277538046531

`∑{#}[n, C(n, #)*A163606(#)]`
-/

namespace A163604.P2380759277538046531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163606 k

end

end A163604.P2380759277538046531

namespace A163604

/-- `∑{#}[n, C(n, #)*A163606(#)]` -/
def P2380759277538046531.Spec : Prop :=
  ∀ n, P2380759277538046531.a n = A163604 n

end A163604

/-! ## A163604.P14083199445698353901

`Δ[A161731(n)]-A161731(n)`
-/

namespace A163604.P14083199445698353901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A161731 n

end

end A163604.P14083199445698353901

namespace A163604

/-- `Δ[A161731(n)]-A161731(n)` -/
def P14083199445698353901.Spec : Prop :=
  ∀ n, P14083199445698353901.a n = A163604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14083199445698353901.correct : P14083199445698353901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163604] [A163604.P14083199445698353901.f1, A163604.P14083199445698353901.a, A163604.P3823398551746103365.a] [A161731, A161731.P8224761327095385122.a]

end A163604

/-! ## A163604.P1739225242235095310

`A163350(n)+2*A161731(n)`
-/

namespace A163604.P1739225242235095310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163350 n + 2 * A161731 n

end

end A163604.P1739225242235095310

namespace A163604

/-- `A163350(n)+2*A161731(n)` -/
def P1739225242235095310.Spec : Prop :=
  ∀ n, P1739225242235095310.a n = A163604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1739225242235095310.correct : P1739225242235095310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163604] [A163604.P1739225242235095310.a, A163604.P3823398551746103365.a] [A161731, A161731.P8224761327095385122.a, A163350, A163350.P994586948647026021.a]

end A163604

/-! ## A163604.P6285233878203685392

`A081180(n)+3*A161731(n)`
-/

namespace A163604.P6285233878203685392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081180 n + 3 * A161731 n

end

end A163604.P6285233878203685392

namespace A163604

/-- `A081180(n)+3*A161731(n)` -/
def P6285233878203685392.Spec : Prop :=
  ∀ n, P6285233878203685392.a n = A163604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6285233878203685392.correct : P6285233878203685392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163604] [A163604.P6285233878203685392.a, A163604.P3823398551746103365.a] [A081180, A081180.P2827415332566419833.a, A161731, A161731.P8224761327095385122.a]

end A163604

/-! ## A163604.P3547831717365237729

`A164535(n)-4*A081180(n)`
-/

namespace A163604.P3547831717365237729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164535 n - 4 * A081180 n

end

end A163604.P3547831717365237729

namespace A163604

/-- `A164535(n)-4*A081180(n)` -/
def P3547831717365237729.Spec : Prop :=
  ∀ n, P3547831717365237729.a n = A163604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3547831717365237729.correct : P3547831717365237729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163604] [A163604.P3547831717365237729.a, A163604.P3823398551746103365.a] [A081180, A081180.P2827415332566419833.a, A164535, A164535.P10695555516728367104.a]

end A163604

/-! ## A163604.P3472829634781491817

`A161731(n+1)-2*A161731(n)`
-/

namespace A163604.P3472829634781491817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 (n + 1) - 2 * A161731 n

end

end A163604.P3472829634781491817

namespace A163604

/-- `A161731(n+1)-2*A161731(n)` -/
def P3472829634781491817.Spec : Prop :=
  ∀ n, P3472829634781491817.a n = A163604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3472829634781491817.correct : P3472829634781491817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163604] [A163604.P3472829634781491817.a, A163604.P3823398551746103365.a] [A161731, A161731.P8224761327095385122.a]

end A163604

/-! ## A163604.P9626435540039151963

`∑{#}[n, (-1)^(n-#)*C(n, #)*A163605(#)]`
-/

namespace A163604.P9626435540039151963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A163605 k : ℚ)

end

end A163604.P9626435540039151963

namespace A163604

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A163605(#)]` -/
def P9626435540039151963.Spec : Prop :=
  ∀ n, P9626435540039151963.a n = (A163604 n : ℚ)

end A163604

/-!
# A163605: a(n) = ((3+2*sqrt(2))*(5+sqrt(2))^n + (3-2*sqrt(2))*(5-sqrt(2))^n)/2.

The programs for A163605, the canonical program `A163605.P2247594589615427050` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163605 has offset 0).

The definition of A163605 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((3+2*sqrt(2))*(5+sqrt(2))^n+(3-2*sqrt(2))*(5-sqrt(2))^n)/2` (program `A163605.P12017227789576545493`, by `A163605.P12017227789576545493.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163605.P18408928877812799245

`ogf((3-11x)/(1-10x+23x^2))`
-/

namespace A163605.P18408928877812799245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -11] [1, -10, 23] n

end

end A163605.P18408928877812799245

namespace A163605

/-- `ogf((3-11x)/(1-10x+23x^2))` -/
def P18408928877812799245.Spec : Prop :=
  ∀ n, P18408928877812799245.a n = A163605 n

/-- Found by the tactic `generating_function`. -/
theorem P18408928877812799245.correct : P18408928877812799245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163605, Nat.add_sub_cancel, A163605.P18408928877812799245.a, A163605.P2247594589615427050.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163605

/-! ## A163605.P2247594589615427050

`10*a(n-1)-23*a(n-2)` with `a(0)=3, a(1)=19`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163605

/-- `10*a(n-1)-23*a(n-2)` -/
def P2247594589615427050.Spec : Prop :=
  ∀ n, P2247594589615427050.a n = A163605 n

theorem P2247594589615427050.correct : P2247594589615427050.Spec := by
  intro n
  simp only [A163605]

end A163605

/-! ## A163605.P12017227789576545493

`((3+2*sqrt(2))*(5+sqrt(2))^n+(3-2*sqrt(2))*(5-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163605.P12017227789576545493
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (2 : ℝ)) * (5 + Real.sqrt (2 : ℝ)) ^ n + (3 - 2 * Real.sqrt (2 : ℝ)) * (5 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163605.P12017227789576545493

namespace A163605

/-- `((3+2*sqrt(2))*(5+sqrt(2))^n+(3-2*sqrt(2))*(5-sqrt(2))^n)/2` -/
def P12017227789576545493.Spec : Prop :=
  ∀ n, P12017227789576545493.a n = (A163605 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12017227789576545493.correct : P12017227789576545493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163605, Nat.add_sub_cancel, A163605.P12017227789576545493.a, A163605.P2247594589615427050.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163605, Nat.add_sub_cancel, A163605.P12017227789576545493.a, A163605.P2247594589615427050.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163605

/-! ## A163605.P7012189823684180739

`∑{#}[n, C(n, #)*A163604(#)]`
-/

namespace A163605.P7012189823684180739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163604 k

end

end A163605.P7012189823684180739

namespace A163605

/-- `∑{#}[n, C(n, #)*A163604(#)]` -/
def P7012189823684180739.Spec : Prop :=
  ∀ n, P7012189823684180739.a n = A163605 n

end A163605

/-! ## A163605.P4345504319991388136

`A164035(n)+A161734(n)`
-/

namespace A163605.P4345504319991388136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164035 n + A161734 n

end

end A163605.P4345504319991388136

namespace A163605

/-- `A164035(n)+A161734(n)` -/
def P4345504319991388136.Spec : Prop :=
  ∀ n, P4345504319991388136.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4345504319991388136.correct : P4345504319991388136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P4345504319991388136.a, A163605.P2247594589615427050.a] [A161734, A161734.P17907890004486119413.a, A164035, A164035.P9036332813467205424.a]

end A163605

/-! ## A163605.P5282394739754237500

`A163346(n)+2*A161734(n)`
-/

namespace A163605.P5282394739754237500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163346 n + 2 * A161734 n

end

end A163605.P5282394739754237500

namespace A163605

/-- `A163346(n)+2*A161734(n)` -/
def P5282394739754237500.Spec : Prop :=
  ∀ n, P5282394739754237500.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5282394739754237500.correct : P5282394739754237500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P5282394739754237500.a, A163605.P2247594589615427050.a] [A161734, A161734.P17907890004486119413.a, A163346, A163346.P6694761611504199943.a]

end A163605

/-! ## A163605.P18202240189991130869

`A081182(n)+3*A161734(n)`
-/

namespace A163605.P18202240189991130869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081182 n + 3 * A161734 n

end

end A163605.P18202240189991130869

namespace A163605

/-- `A081182(n)+3*A161734(n)` -/
def P18202240189991130869.Spec : Prop :=
  ∀ n, P18202240189991130869.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18202240189991130869.correct : P18202240189991130869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P18202240189991130869.a, A163605.P2247594589615427050.a] [A081182, A081182.P1222866382750923493.a, A161734, A161734.P17907890004486119413.a]

end A163605

/-! ## A163605.P9929046438254959014

`A164038(n)-2*A161734(n)`
-/

namespace A163605.P9929046438254959014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164038 n - 2 * A161734 n

end

end A163605.P9929046438254959014

namespace A163605

/-- `A164038(n)-2*A161734(n)` -/
def P9929046438254959014.Spec : Prop :=
  ∀ n, P9929046438254959014.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9929046438254959014.correct : P9929046438254959014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P9929046438254959014.a, A163605.P2247594589615427050.a] [A161734, A161734.P17907890004486119413.a, A164038, A164038.P14058139703454652454.a]

end A163605

/-! ## A163605.P13518087165918017562

`2*A164035(n)-A163346(n)`
-/

namespace A163605.P13518087165918017562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A164035 n - A163346 n

end

end A163605.P13518087165918017562

namespace A163605

/-- `2*A164035(n)-A163346(n)` -/
def P13518087165918017562.Spec : Prop :=
  ∀ n, P13518087165918017562.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13518087165918017562.correct : P13518087165918017562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P13518087165918017562.a, A163605.P2247594589615427050.a] [A163346, A163346.P6694761611504199943.a, A164035, A164035.P9036332813467205424.a]

end A163605

/-! ## A163605.P14171225730251740462

`A164536(n)-4*A081182(n)`
-/

namespace A163605.P14171225730251740462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164536 n - 4 * A081182 n

end

end A163605.P14171225730251740462

namespace A163605

/-- `A164536(n)-4*A081182(n)` -/
def P14171225730251740462.Spec : Prop :=
  ∀ n, P14171225730251740462.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14171225730251740462.correct : P14171225730251740462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P14171225730251740462.a, A163605.P2247594589615427050.a] [A081182, A081182.P1222866382750923493.a, A164536, A164536.P17129536928590548975.a]

end A163605

/-! ## A163605.P1928221891571875962

`A163346(n)+A164035(n)-A081182(n)`
-/

namespace A163605.P1928221891571875962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163346 n + (A164035 n - A081182 n)

end

end A163605.P1928221891571875962

namespace A163605

/-- `A163346(n)+A164035(n)-A081182(n)` -/
def P1928221891571875962.Spec : Prop :=
  ∀ n, P1928221891571875962.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1928221891571875962.correct : P1928221891571875962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P1928221891571875962.a, A163605.P2247594589615427050.a] [A081182, A081182.P1222866382750923493.a, A163346, A163346.P6694761611504199943.a, A164035, A164035.P9036332813467205424.a]

end A163605

/-! ## A163605.P1294130542725929812

`Δ[A161947(n)]-2*A161940(n)`
-/

namespace A163605.P1294130542725929812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161947 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A161940 n

end

end A163605.P1294130542725929812

namespace A163605

/-- `Δ[A161947(n)]-2*A161940(n)` -/
def P1294130542725929812.Spec : Prop :=
  ∀ n, P1294130542725929812.a n = A163605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1294130542725929812.correct : P1294130542725929812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163605] [A163605.P1294130542725929812.f1, A163605.P1294130542725929812.a, A163605.P2247594589615427050.a] [A161940, A161940.P16933620252695616613.a, A161947, A161947.P2424963393875316085.a]

end A163605

/-!
# A163606: a(n) = ((3 + 2*sqrt(2))*(3 + sqrt(2))^n + (3 - 2*sqrt(2))*(3 - sqrt(2))^n)/2.

The programs for A163606, the canonical program `A163606.P404356851543253425` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163606 has offset 0).

The definition of A163606 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163606.P14663474018281281803

`ogf((3-5x)/(1-6x+7x^2))`
-/

namespace A163606.P14663474018281281803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5] [1, -6, 7] n

end

end A163606.P14663474018281281803

namespace A163606

/-- `ogf((3-5x)/(1-6x+7x^2))` -/
def P14663474018281281803.Spec : Prop :=
  ∀ n, P14663474018281281803.a n = A163606 n

/-- Found by the tactic `generating_function`. -/
theorem P14663474018281281803.correct : P14663474018281281803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163606, Nat.add_sub_cancel, A163606.P14663474018281281803.a, A163606.P404356851543253425.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163606

/-! ## A163606.P404356851543253425

`6*a(n-1)-7*a(n-2)` with `a(0)=3, a(1)=13`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163606

/-- `6*a(n-1)-7*a(n-2)` -/
def P404356851543253425.Spec : Prop :=
  ∀ n, P404356851543253425.a n = A163606 n

theorem P404356851543253425.correct : P404356851543253425.Spec := by
  intro n
  simp only [A163606]

end A163606

/-! ## A163606.P9922725865178098052

`Δ[A086351(n)]`
-/

namespace A163606.P9922725865178098052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163606.P9922725865178098052

namespace A163606

/-- `Δ[A086351(n)]` -/
def P9922725865178098052.Spec : Prop :=
  ∀ n, P9922725865178098052.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9922725865178098052.correct : P9922725865178098052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P9922725865178098052.f1, A163606.P9922725865178098052.a, A163606.P404356851543253425.a] [A086351, A086351.P5732003736721579715.a, A081179, A081179.P11786165712224295539.a]

end A163606

/-! ## A163606.P2584365117299131346

`∑{#}[n, C(n, #)*A048580(#)]`
-/

namespace A163606.P2584365117299131346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A048580 k

end

end A163606.P2584365117299131346

namespace A163606

/-- `∑{#}[n, C(n, #)*A048580(#)]` -/
def P2584365117299131346.Spec : Prop :=
  ∀ n, P2584365117299131346.a n = A163606 n

end A163606

/-! ## A163606.P2080843716212723264

`∑{#}[n+1, C(n+1, #)*A052543(#)]`
-/

namespace A163606.P2080843716212723264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A052543 k

end

end A163606.P2080843716212723264

namespace A163606

/-- `∑{#}[n+1, C(n+1, #)*A052543(#)]` -/
def P2080843716212723264.Spec : Prop :=
  ∀ n, P2080843716212723264.a n = A163606 n

end A163606

/-! ## A163606.P1143826860887438495

`A164033(n)+A086351(n)`
-/

namespace A163606.P1143826860887438495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164033 n + A086351 n

end

end A163606.P1143826860887438495

namespace A163606

/-- `A164033(n)+A086351(n)` -/
def P1143826860887438495.Spec : Prop :=
  ∀ n, P1143826860887438495.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1143826860887438495.correct : P1143826860887438495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P1143826860887438495.a, A163606.P404356851543253425.a] [A086351, A086351.P5732003736721579715.a, A164033, A164033.P16803040542595088710.a, A081179, A081179.P11786165712224295539.a]

end A163606

/-! ## A163606.P3511371292825230721

`Δ[A083878(n)+A081179(n)]`
-/

namespace A163606.P3511371292825230721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083878 n + A081179 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163606.P3511371292825230721

namespace A163606

/-- `Δ[A083878(n)+A081179(n)]` -/
def P3511371292825230721.Spec : Prop :=
  ∀ n, P3511371292825230721.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3511371292825230721.correct : P3511371292825230721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P3511371292825230721.f1, A163606.P3511371292825230721.a, A163606.P404356851543253425.a] [A081179, A081179.P11786165712224295539.a, A083878, A083878.P9255728644352349424.a]

end A163606

/-! ## A163606.P1083471504068755169

`A102285(n)+A034999(n+1)`
-/

namespace A163606.P1083471504068755169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n + A034999 (n + 1)

end

end A163606.P1083471504068755169

namespace A163606

/-- `A102285(n)+A034999(n+1)` -/
def P1083471504068755169.Spec : Prop :=
  ∀ n, P1083471504068755169.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1083471504068755169.correct : P1083471504068755169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P1083471504068755169.a, A163606.P404356851543253425.a] [A034999, A034999.P17711535715265857596.a, A102285, A102285.P2644579289363652315.a]

end A163606

/-! ## A163606.P1328385931779071378

`A086351(n+1)-A086351(n)`
-/

namespace A163606.P1328385931779071378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086351 (n + 1) - A086351 n

end

end A163606.P1328385931779071378

namespace A163606

/-- `A086351(n+1)-A086351(n)` -/
def P1328385931779071378.Spec : Prop :=
  ∀ n, P1328385931779071378.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1328385931779071378.correct : P1328385931779071378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P1328385931779071378.a, A163606.P404356851543253425.a] [A086351, A086351.P5732003736721579715.a, A081179, A081179.P11786165712224295539.a]

end A163606

/-! ## A163606.P6021036936965801927

`A102285(n)+2*A086351(n)`
-/

namespace A163606.P6021036936965801927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n + 2 * A086351 n

end

end A163606.P6021036936965801927

namespace A163606

/-- `A102285(n)+2*A086351(n)` -/
def P6021036936965801927.Spec : Prop :=
  ∀ n, P6021036936965801927.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6021036936965801927.correct : P6021036936965801927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P6021036936965801927.a, A163606.P404356851543253425.a] [A086351, A086351.P5732003736721579715.a, A102285, A102285.P2644579289363652315.a, A081179, A081179.P11786165712224295539.a]

end A163606

/-! ## A163606.P7974525958486732398

`A163609(n)-2*A083878(n)`
-/

namespace A163606.P7974525958486732398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163609 n - 2 * A083878 n

end

end A163606.P7974525958486732398

namespace A163606

/-- `A163609(n)-2*A083878(n)` -/
def P7974525958486732398.Spec : Prop :=
  ∀ n, P7974525958486732398.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7974525958486732398.correct : P7974525958486732398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P7974525958486732398.a, A163606.P404356851543253425.a] [A083878, A083878.P9255728644352349424.a, A163609, A163609.P5453406577255148823.a]

end A163606

/-! ## A163606.P13140602987952570216

`A164037(n)-2*A086351(n)`
-/

namespace A163606.P13140602987952570216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164037 n - 2 * A086351 n

end

end A163606.P13140602987952570216

namespace A163606

/-- `A164037(n)-2*A086351(n)` -/
def P13140602987952570216.Spec : Prop :=
  ∀ n, P13140602987952570216.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13140602987952570216.correct : P13140602987952570216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P13140602987952570216.a, A163606.P404356851543253425.a] [A086351, A086351.P5732003736721579715.a, A164037, A164037.P11886895226651760235.a, A081179, A081179.P11786165712224295539.a]

end A163606

/-! ## A163606.P6523987051900435465

`2*A164033(n)-A102285(n)`
-/

namespace A163606.P6523987051900435465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A164033 n - A102285 n

end

end A163606.P6523987051900435465

namespace A163606

/-- `2*A164033(n)-A102285(n)` -/
def P6523987051900435465.Spec : Prop :=
  ∀ n, P6523987051900435465.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6523987051900435465.correct : P6523987051900435465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P6523987051900435465.a, A163606.P404356851543253425.a] [A102285, A102285.P2644579289363652315.a, A164033, A164033.P16803040542595088710.a]

end A163606

/-! ## A163606.P4432271279419999611

`A164305(n)-4*A081179(n)`
-/

namespace A163606.P4432271279419999611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164305 n - 4 * A081179 n

end

end A163606.P4432271279419999611

namespace A163606

/-- `A164305(n)-4*A081179(n)` -/
def P4432271279419999611.Spec : Prop :=
  ∀ n, P4432271279419999611.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4432271279419999611.correct : P4432271279419999611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P4432271279419999611.a, A163606.P404356851543253425.a] [A081179, A081179.P11786165712224295539.a, A164305, A164305.P8256042817506642899.a]

end A163606

/-! ## A163606.P15007400271595387013

`4*A102285(n)-A163348(n)`
-/

namespace A163606.P15007400271595387013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A102285 n - A163348 n

end

end A163606.P15007400271595387013

namespace A163606

/-- `4*A102285(n)-A163348(n)` -/
def P15007400271595387013.Spec : Prop :=
  ∀ n, P15007400271595387013.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15007400271595387013.correct : P15007400271595387013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P15007400271595387013.a, A163606.P404356851543253425.a] [A102285, A102285.P2644579289363652315.a, A163348, A163348.P6387643395593519922.a]

end A163606

/-! ## A163606.P7044266829076415243

`A083878(n+1)+2*A081179(n)`
-/

namespace A163606.P7044266829076415243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083878 (n + 1) + 2 * A081179 n

end

end A163606.P7044266829076415243

namespace A163606

/-- `A083878(n+1)+2*A081179(n)` -/
def P7044266829076415243.Spec : Prop :=
  ∀ n, P7044266829076415243.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7044266829076415243.correct : P7044266829076415243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P7044266829076415243.a, A163606.P404356851543253425.a] [A081179, A081179.P11786165712224295539.a, A083878, A083878.P9255728644352349424.a]

end A163606

/-! ## A163606.P11875367607026102144

`A102285(n)+A164033(n)-A081179(n)`
-/

namespace A163606.P11875367607026102144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n + (A164033 n - A081179 n)

end

end A163606.P11875367607026102144

namespace A163606

/-- `A102285(n)+A164033(n)-A081179(n)` -/
def P11875367607026102144.Spec : Prop :=
  ∀ n, P11875367607026102144.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11875367607026102144.correct : P11875367607026102144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P11875367607026102144.a, A163606.P404356851543253425.a] [A081179, A081179.P11786165712224295539.a, A102285, A102285.P2644579289363652315.a, A164033, A164033.P16803040542595088710.a]

end A163606

/-! ## A163606.P7063288437133624606

`((3+2*sqrt(2))*(sqrt(2)+3)^n+(3-2*sqrt(2))*(3-sqrt(2))^n)/2`
-/

namespace A163606.P7063288437133624606
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (2 : ℝ)) * (Real.sqrt (2 : ℝ) + 3) ^ n + (3 - 2 * Real.sqrt (2 : ℝ)) * (3 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163606.P7063288437133624606

namespace A163606

/-- `((3+2*sqrt(2))*(sqrt(2)+3)^n+(3-2*sqrt(2))*(3-sqrt(2))^n)/2` -/
def P7063288437133624606.Spec : Prop :=
  ∀ n, P7063288437133624606.a n = (A163606 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7063288437133624606.correct : P7063288437133624606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163606, Nat.add_sub_cancel, A163606.P7063288437133624606.a, A163606.P404356851543253425.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163606, Nat.add_sub_cancel, A163606.P7063288437133624606.a, A163606.P404356851543253425.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163606

/-! ## A163606.P17288783382697414215

`Δ[A102285(n)]-A102285(n)`
-/

namespace A163606.P17288783382697414215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A102285 n

end

end A163606.P17288783382697414215

namespace A163606

/-- `Δ[A102285(n)]-A102285(n)` -/
def P17288783382697414215.Spec : Prop :=
  ∀ n, P17288783382697414215.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17288783382697414215.correct : P17288783382697414215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P17288783382697414215.f1, A163606.P17288783382697414215.a, A163606.P404356851543253425.a] [A102285, A102285.P2644579289363652315.a]

end A163606

/-! ## A163606.P5019630805827266510

`A102285(n+1)-2*A102285(n)`
-/

namespace A163606.P5019630805827266510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 (n + 1) - 2 * A102285 n

end

end A163606.P5019630805827266510

namespace A163606

/-- `A102285(n+1)-2*A102285(n)` -/
def P5019630805827266510.Spec : Prop :=
  ∀ n, P5019630805827266510.a n = A163606 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5019630805827266510.correct : P5019630805827266510.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163606] [A163606.P5019630805827266510.a, A163606.P404356851543253425.a] [A102285, A102285.P2644579289363652315.a]

end A163606

/-!
# A163607: a(n) = ((5 + 2*sqrt(2))*(1 + sqrt(2))^n + (5 - 2*sqrt(2))*(1 - sqrt(2))^n)/2.

The programs for A163607, the canonical program `A163607.P8543922765040950589` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163607 has offset 0).

The definition of A163607 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163607.P11156483615852287940

`ogf((5-x)/(1-2x-x^2))`
-/

namespace A163607.P11156483615852287940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -1] [1, -2, -1] n

end

end A163607.P11156483615852287940

namespace A163607

/-- `ogf((5-x)/(1-2x-x^2))` -/
def P11156483615852287940.Spec : Prop :=
  ∀ n, P11156483615852287940.a n = A163607 n

/-- Found by the tactic `generating_function`. -/
theorem P11156483615852287940.correct : P11156483615852287940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163607, Nat.add_sub_cancel, A163607.P11156483615852287940.a, A163607.P8543922765040950589.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163607

/-! ## A163607.P8543922765040950589

`2*a(n-1)+a(n-2)` with `a(0)=5, a(1)=9`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163607

/-- `2*a(n-1)+a(n-2)` -/
def P8543922765040950589.Spec : Prop :=
  ∀ n, (P8543922765040950589.a n : ℤ) = A163607 n

theorem P8543922765040950589.correct : P8543922765040950589.Spec := by
  intro n
  simp only [A163607]

end A163607

/-! ## A163607.P10645439760529871137

`2*A001333(n)+A001333(n+2)`
-/

namespace A163607.P10645439760529871137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 n + A001333 (n + 2)

end

end A163607.P10645439760529871137

namespace A163607

/-- `2*A001333(n)+A001333(n+2)` -/
def P10645439760529871137.Spec : Prop :=
  ∀ n, P10645439760529871137.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10645439760529871137.correct : P10645439760529871137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P10645439760529871137.a, A163607.P8543922765040950589.a] [A001333, A001333.P7655660048620087713.a]

end A163607

/-! ## A163607.P12200469267592012568

`5*A000129(n+1)-A000129(n)`
-/

namespace A163607.P12200469267592012568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000129 (n + 1) - A000129 n

end

end A163607.P12200469267592012568

namespace A163607

/-- `5*A000129(n+1)-A000129(n)` -/
def P12200469267592012568.Spec : Prop :=
  ∀ n, P12200469267592012568.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12200469267592012568.correct : P12200469267592012568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P12200469267592012568.a, A163607.P8543922765040950589.a] [A000129, A000129.P3563729298025900801.a]

end A163607

/-! ## A163607.P15022153282367693222

`a(n-2)+lcm(2, a(n-1))` with `a(0)=5, a(1)=9`
-/

namespace A163607.P15022153282367693222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 9] fun n a =>
  a (n - 2) + Nat.lcm 2 (a (n - 1))

end

end A163607.P15022153282367693222

namespace A163607

/-- `a(n-2)+lcm(2, a(n-1))` -/
def P15022153282367693222.Spec : Prop :=
  ∀ n, (P15022153282367693222.a n : ℤ) = A163607 n

end A163607

/-! ## A163607.P13234441103722272440

`a(n-1)+a(n-1)+a(n-2)` with `a(0)=5, a(1)=9`
-/

namespace A163607.P13234441103722272440
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 9] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2))

end

end A163607.P13234441103722272440

namespace A163607

/-- `a(n-1)+a(n-1)+a(n-2)` -/
def P13234441103722272440.Spec : Prop :=
  ∀ n, (P13234441103722272440.a n : ℤ) = A163607 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13234441103722272440.correct : P13234441103722272440.Spec := by
  intro n
  simp only [A163607, Nat.add_sub_cancel, A163607.P13234441103722272440.a, A163607.P8543922765040950589.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A163607

/-! ## A163607.P3530911395082066008

`∑{#}[n, C(n, #)*A163888(#+1)]`
-/

namespace A163607.P3530911395082066008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163888 (k + 1)

end

end A163607.P3530911395082066008

namespace A163607

/-- `∑{#}[n, C(n, #)*A163888(#+1)]` -/
def P3530911395082066008.Spec : Prop :=
  ∀ n, P3530911395082066008.a n = A163607 n

end A163607

/-! ## A163607.P10627955833769323612

`A277369(n)+A000129(n)`
-/

namespace A163607.P10627955833769323612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277369 n + A000129 n

end

end A163607.P10627955833769323612

namespace A163607

/-- `A277369(n)+A000129(n)` -/
def P10627955833769323612.Spec : Prop :=
  ∀ n, P10627955833769323612.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10627955833769323612.correct : P10627955833769323612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P10627955833769323612.a, A163607.P8543922765040950589.a] [A000129, A000129.P3563729298025900801.a, A277369, A277369.P4730007283509321833.a]

end A163607

/-! ## A163607.P11630892046622806814

`A078057(n+1)+A002203(n)`
-/

namespace A163607.P11630892046622806814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 (n + 1) + A002203 n

end

end A163607.P11630892046622806814

namespace A163607

/-- `A078057(n+1)+A002203(n)` -/
def P11630892046622806814.Spec : Prop :=
  ∀ n, P11630892046622806814.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11630892046622806814.correct : P11630892046622806814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P11630892046622806814.a, A163607.P8543922765040950589.a] [A002203, A002203.P17775519618444720850.a, A078057, A078057.P11711622473166393026.a]

end A163607

/-! ## A163607.P17777458186543811690

`A221173(n+1)+A048654(n)`
-/

namespace A163607.P17777458186543811690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221173 (n + 1) + A048654 n

end

end A163607.P17777458186543811690

namespace A163607

/-- `A221173(n+1)+A048654(n)` -/
def P17777458186543811690.Spec : Prop :=
  ∀ n, P17777458186543811690.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17777458186543811690.correct : P17777458186543811690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P17777458186543811690.a, A163607.P8543922765040950589.a] [A048654, A048654.P7288807868170625605.a, A221173, A221173.P527901785213544140.a]

end A163607

/-! ## A163607.P2690867063644360790

`A221175(n+1)+A078343(n)`
-/

namespace A163607.P2690867063644360790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221175 (n + 1) + A078343 n

end

end A163607.P2690867063644360790

namespace A163607

/-- `A221175(n+1)+A078343(n)` -/
def P2690867063644360790.Spec : Prop :=
  ∀ n, P2690867063644360790.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2690867063644360790.correct : P2690867063644360790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P2690867063644360790.a, A163607.P8543922765040950589.a] [A078343, A078343.P1646667795740139049.a, A221175, A221175.P10304542904889826448.a]

end A163607

/-! ## A163607.P17830407570749409750

`A163271(n+1)+A162268(n)`
-/

namespace A163607.P17830407570749409750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (n + 1) + A162268 n

end

end A163607.P17830407570749409750

namespace A163607

/-- `A163271(n+1)+A162268(n)` -/
def P17830407570749409750.Spec : Prop :=
  ∀ n, P17830407570749409750.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17830407570749409750.correct : P17830407570749409750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P17830407570749409750.a, A163607.P8543922765040950589.a] [A162268, A162268.P1063532603326040866.a, A163271, A163271.P2867311970684229473.a]

end A163607

/-! ## A163607.P15608011530531025113

`A371596(n+1)+A001333(n)`
-/

namespace A163607.P15608011530531025113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371596 (n + 1) + A001333 n

end

end A163607.P15608011530531025113

namespace A163607

/-- `A371596(n+1)+A001333(n)` -/
def P15608011530531025113.Spec : Prop :=
  ∀ n, P15608011530531025113.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15608011530531025113.correct : P15608011530531025113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P15608011530531025113.a, A163607.P8543922765040950589.a] [A001333, A001333.P7655660048620087713.a, A371596, A371596.P15969821183237881701.a]

end A163607

/-! ## A163607.P15161306649474813180

`A002203(n)+A001333(n+2)`
-/

namespace A163607.P15161306649474813180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n + A001333 (n + 2)

end

end A163607.P15161306649474813180

namespace A163607

/-- `A002203(n)+A001333(n+2)` -/
def P15161306649474813180.Spec : Prop :=
  ∀ n, P15161306649474813180.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15161306649474813180.correct : P15161306649474813180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P15161306649474813180.a, A163607.P8543922765040950589.a] [A001333, A001333.P7655660048620087713.a, A002203, A002203.P17775519618444720850.a]

end A163607

/-! ## A163607.P2091753106299867039

`A048693(n+1)-A048654(n)`
-/

namespace A163607.P2091753106299867039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048693 (n + 1) - A048654 n

end

end A163607.P2091753106299867039

namespace A163607

/-- `A048693(n+1)-A048654(n)` -/
def P2091753106299867039.Spec : Prop :=
  ∀ n, P2091753106299867039.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2091753106299867039.correct : P2091753106299867039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P2091753106299867039.a, A163607.P8543922765040950589.a] [A048654, A048654.P7288807868170625605.a, A048693, A048693.P4696771100022917895.a]

end A163607

/-! ## A163607.P5012888844876824835

`A002203(n+2)-A048655(n)`
-/

namespace A163607.P5012888844876824835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 2) - A048655 n

end

end A163607.P5012888844876824835

namespace A163607

/-- `A002203(n+2)-A048655(n)` -/
def P5012888844876824835.Spec : Prop :=
  ∀ n, P5012888844876824835.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5012888844876824835.correct : P5012888844876824835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P5012888844876824835.a, A163607.P8543922765040950589.a] [A002203, A002203.P17775519618444720850.a, A048655, A048655.P1606543997500894648.a]

end A163607

/-! ## A163607.P9197415667415438439

`A221174(n+2)-A048695(n)`
-/

namespace A163607.P9197415667415438439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221174 (n + 2) - A048695 n

end

end A163607.P9197415667415438439

namespace A163607

/-- `A221174(n+2)-A048695(n)` -/
def P9197415667415438439.Spec : Prop :=
  ∀ n, P9197415667415438439.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9197415667415438439.correct : P9197415667415438439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P9197415667415438439.a, A163607.P8543922765040950589.a] [A048695, A048695.P12312906506144184987.a, A221174, A221174.P4972038113141812308.a]

end A163607

/-! ## A163607.P13035986780069337780

`A221172(n+2)-A078343(n)`
-/

namespace A163607.P13035986780069337780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221172 (n + 2) - A078343 n

end

end A163607.P13035986780069337780

namespace A163607

/-- `A221172(n+2)-A078343(n)` -/
def P13035986780069337780.Spec : Prop :=
  ∀ n, P13035986780069337780.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13035986780069337780.correct : P13035986780069337780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P13035986780069337780.a, A163607.P8543922765040950589.a] [A078343, A078343.P1646667795740139049.a, A221172, A221172.P17748078903909291642.a]

end A163607

/-! ## A163607.P17896748468001674093

`A048655(n)+2*A002203(n)`
-/

namespace A163607.P17896748468001674093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048655 n + 2 * A002203 n

end

end A163607.P17896748468001674093

namespace A163607

/-- `A048655(n)+2*A002203(n)` -/
def P17896748468001674093.Spec : Prop :=
  ∀ n, P17896748468001674093.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17896748468001674093.correct : P17896748468001674093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P17896748468001674093.a, A163607.P8543922765040950589.a] [A002203, A002203.P17775519618444720850.a, A048655, A048655.P1606543997500894648.a]

end A163607

/-! ## A163607.P14619664224873818718

`A162268(n)+2*A000129(n)`
-/

namespace A163607.P14619664224873818718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162268 n + 2 * A000129 n

end

end A163607.P14619664224873818718

namespace A163607

/-- `A162268(n)+2*A000129(n)` -/
def P14619664224873818718.Spec : Prop :=
  ∀ n, P14619664224873818718.a n = A163607 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14619664224873818718.correct : P14619664224873818718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163607] [A163607.P14619664224873818718.a, A163607.P8543922765040950589.a] [A000129, A000129.P3563729298025900801.a, A162268, A162268.P1063532603326040866.a]

end A163607

/-!
# A163608: a(n) = ((5 + 2*sqrt(2))*(2 + sqrt(2))^n + (5 - 2*sqrt(2))*(2 - sqrt(2))^n)/2.

The programs for A163608, the canonical program `A163608.P1663082391884477451` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163608 has offset 0).

The definition of A163608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163608.P14182135331772941588

`ogf((5-6x)/(1-4x+2x^2))`
-/

namespace A163608.P14182135331772941588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -6] [1, -4, 2] n

end

end A163608.P14182135331772941588

namespace A163608

/-- `ogf((5-6x)/(1-4x+2x^2))` -/
def P14182135331772941588.Spec : Prop :=
  ∀ n, P14182135331772941588.a n = A163608 n

/-- Found by the tactic `generating_function`. -/
theorem P14182135331772941588.correct : P14182135331772941588.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163608, Nat.add_sub_cancel, A163608.P14182135331772941588.a, A163608.P1663082391884477451.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163608

/-! ## A163608.P1663082391884477451

`4*a(n-1)-2*a(n-2)` with `a(0)=5, a(1)=14`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163608

/-- `4*a(n-1)-2*a(n-2)` -/
def P1663082391884477451.Spec : Prop :=
  ∀ n, P1663082391884477451.a n = A163608 n

theorem P1663082391884477451.correct : P1663082391884477451.Spec := by
  intro n
  simp only [A163608]

end A163608

/-! ## A163608.P14740174936053486284

`∑{#}[n, C(n, #)*A163607(#)]`
-/

namespace A163608.P14740174936053486284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163607 k

end

end A163608.P14740174936053486284

namespace A163608

/-- `∑{#}[n, C(n, #)*A163607(#)]` -/
def P14740174936053486284.Spec : Prop :=
  ∀ n, P14740174936053486284.a n = A163608 n

end A163608

/-! ## A163608.P18225330850975921070

`A056236(n)+A048580(n)`
-/

namespace A163608.P18225330850975921070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 n + A048580 n

end

end A163608.P18225330850975921070

namespace A163608

/-- `A056236(n)+A048580(n)` -/
def P18225330850975921070.Spec : Prop :=
  ∀ n, P18225330850975921070.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18225330850975921070.correct : P18225330850975921070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P18225330850975921070.a, A163608.P1663082391884477451.a] [A048580, A048580.P9275668782280333019.a, A056236, A056236.P4307867653412060877.a]

end A163608

/-! ## A163608.P3707843934785085397

`A265185(n)+A111566(n)`
-/

namespace A163608.P3707843934785085397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265185 n + A111566 n

end

end A163608.P3707843934785085397

namespace A163608

/-- `A265185(n)+A111566(n)` -/
def P3707843934785085397.Spec : Prop :=
  ∀ n, P3707843934785085397.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3707843934785085397.correct : P3707843934785085397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P3707843934785085397.a, A163608.P1663082391884477451.a] [A111566, A111566.P8945683267204842856.a, A265185, A265185.P13911797425153417806.a, A056236, A056236.P4307867653412060877.a]

end A163608

/-! ## A163608.P12452056116067346755

`A162269(n)-A106731(n)`
-/

namespace A163608.P12452056116067346755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n - A106731 n

end

end A163608.P12452056116067346755

namespace A163608

/-- `A162269(n)-A106731(n)` -/
def P12452056116067346755.Spec : Prop :=
  ∀ n, P12452056116067346755.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12452056116067346755.correct : P12452056116067346755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P12452056116067346755.a, A163608.P1663082391884477451.a] [A106731, A106731.P2851070938052538552.a, A162269, A162269.P14473438648630511739.a]

end A163608

/-! ## A163608.P7569362204390129605

`A056236(n+1)+A006012(n)`
-/

namespace A163608.P7569362204390129605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 (n + 1) + A006012 n

end

end A163608.P7569362204390129605

namespace A163608

/-- `A056236(n+1)+A006012(n)` -/
def P7569362204390129605.Spec : Prop :=
  ∀ n, P7569362204390129605.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7569362204390129605.correct : P7569362204390129605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P7569362204390129605.a, A163608.P1663082391884477451.a] [A006012, A006012.P2662888881248971976.a, A056236, A056236.P4307867653412060877.a]

end A163608

/-! ## A163608.P12927339975086453824

`A056236(n)+A007052(n+1)`
-/

namespace A163608.P12927339975086453824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 n + A007052 (n + 1)

end

end A163608.P12927339975086453824

namespace A163608

/-- `A056236(n)+A007052(n+1)` -/
def P12927339975086453824.Spec : Prop :=
  ∀ n, P12927339975086453824.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12927339975086453824.correct : P12927339975086453824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P12927339975086453824.a, A163608.P1663082391884477451.a] [A007052, A007052.P1028179172353174515.a, A056236, A056236.P4307867653412060877.a]

end A163608

/-! ## A163608.P1055639813356443860

`A161938(n)+A006012(n+1)`
-/

namespace A163608.P1055639813356443860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161938 n + A006012 (n + 1)

end

end A163608.P1055639813356443860

namespace A163608

/-- `A161938(n)+A006012(n+1)` -/
def P1055639813356443860.Spec : Prop :=
  ∀ n, P1055639813356443860.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1055639813356443860.correct : P1055639813356443860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P1055639813356443860.a, A163608.P1663082391884477451.a] [A006012, A006012.P2662888881248971976.a, A161938, A161938.P6161511071247587815.a]

end A163608

/-! ## A163608.P17855698010552824783

`A162269(n)+A060995(n+1)`
-/

namespace A163608.P17855698010552824783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n + A060995 (n + 1)

end

end A163608.P17855698010552824783

namespace A163608

/-- `A162269(n)+A060995(n+1)` -/
def P17855698010552824783.Spec : Prop :=
  ∀ n, P17855698010552824783.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17855698010552824783.correct : P17855698010552824783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P17855698010552824783.a, A163608.P1663082391884477451.a] [A060995, A060995.P18033901739238950703.a, A162269, A162269.P14473438648630511739.a]

end A163608

/-! ## A163608.P14045306032906998553

`A161941(n+1)+A106731(n)`
-/

namespace A163608.P14045306032906998553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 (n + 1) + A106731 n

end

end A163608.P14045306032906998553

namespace A163608

/-- `A161941(n+1)+A106731(n)` -/
def P14045306032906998553.Spec : Prop :=
  ∀ n, P14045306032906998553.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14045306032906998553.correct : P14045306032906998553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P14045306032906998553.a, A163608.P1663082391884477451.a] [A106731, A106731.P2851070938052538552.a, A161941, A161941.P13477428835857928440.a]

end A163608

/-! ## A163608.P15749163100998948508

`A006012(n+2)-A111566(n)`
-/

namespace A163608.P15749163100998948508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006012 (n + 2) - A111566 n

end

end A163608.P15749163100998948508

namespace A163608

/-- `A006012(n+2)-A111566(n)` -/
def P15749163100998948508.Spec : Prop :=
  ∀ n, P15749163100998948508.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15749163100998948508.correct : P15749163100998948508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P15749163100998948508.a, A163608.P1663082391884477451.a] [A006012, A006012.P2662888881248971976.a, A111566, A111566.P8945683267204842856.a]

end A163608

/-! ## A163608.P12839294098661929166

`A111566(n)+2*A056236(n)`
-/

namespace A163608.P12839294098661929166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111566 n + 2 * A056236 n

end

end A163608.P12839294098661929166

namespace A163608

/-- `A111566(n)+2*A056236(n)` -/
def P12839294098661929166.Spec : Prop :=
  ∀ n, P12839294098661929166.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12839294098661929166.correct : P12839294098661929166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P12839294098661929166.a, A163608.P1663082391884477451.a] [A056236, A056236.P4307867653412060877.a, A111566, A111566.P8945683267204842856.a]

end A163608

/-! ## A163608.P11194290182516329223

`A161938(n)+2*A007052(n)`
-/

namespace A163608.P11194290182516329223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161938 n + 2 * A007052 n

end

end A163608.P11194290182516329223

namespace A163608

/-- `A161938(n)+2*A007052(n)` -/
def P11194290182516329223.Spec : Prop :=
  ∀ n, P11194290182516329223.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11194290182516329223.correct : P11194290182516329223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P11194290182516329223.a, A163608.P1663082391884477451.a] [A007052, A007052.P1028179172353174515.a, A161938, A161938.P6161511071247587815.a]

end A163608

/-! ## A163608.P7120509398939788925

`A007070(n)+2*A161941(n)`
-/

namespace A163608.P7120509398939788925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 n + 2 * A161941 n

end

end A163608.P7120509398939788925

namespace A163608

/-- `A007070(n)+2*A161941(n)` -/
def P7120509398939788925.Spec : Prop :=
  ∀ n, P7120509398939788925.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7120509398939788925.correct : P7120509398939788925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P7120509398939788925.a, A163608.P1663082391884477451.a] [A007070, A007070.P13442380677436507997.a, A161941, A161941.P13477428835857928440.a]

end A163608

/-! ## A163608.P17746213379270651569

`2*A048580(n)-A111566(n)`
-/

namespace A163608.P17746213379270651569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A048580 n - A111566 n

end

end A163608.P17746213379270651569

namespace A163608

/-- `2*A048580(n)-A111566(n)` -/
def P17746213379270651569.Spec : Prop :=
  ∀ n, P17746213379270651569.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17746213379270651569.correct : P17746213379270651569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P17746213379270651569.a, A163608.P1663082391884477451.a] [A048580, A048580.P9275668782280333019.a, A111566, A111566.P8945683267204842856.a]

end A163608

/-! ## A163608.P4641727813663268764

`2*A161938(n)-A006012(n)`
-/

namespace A163608.P4641727813663268764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161938 n - A006012 n

end

end A163608.P4641727813663268764

namespace A163608

/-- `2*A161938(n)-A006012(n)` -/
def P4641727813663268764.Spec : Prop :=
  ∀ n, P4641727813663268764.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4641727813663268764.correct : P4641727813663268764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P4641727813663268764.a, A163608.P1663082391884477451.a] [A006012, A006012.P2662888881248971976.a, A161938, A161938.P6161511071247587815.a]

end A163608

/-! ## A163608.P14707332427752538977

`6*A007052(n)-A007070(n)`
-/

namespace A163608.P14707332427752538977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A007052 n - A007070 n

end

end A163608.P14707332427752538977

namespace A163608

/-- `6*A007052(n)-A007070(n)` -/
def P14707332427752538977.Spec : Prop :=
  ∀ n, P14707332427752538977.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14707332427752538977.correct : P14707332427752538977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P14707332427752538977.a, A163608.P1663082391884477451.a] [A007052, A007052.P1028179172353174515.a, A007070, A007070.P13442380677436507997.a]

end A163608

/-! ## A163608.P8444279004367431363

`A161941(n+1)-A060995(n+1)`
-/

namespace A163608.P8444279004367431363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 (n + 1) - A060995 (n + 1)

end

end A163608.P8444279004367431363

namespace A163608

/-- `A161941(n+1)-A060995(n+1)` -/
def P8444279004367431363.Spec : Prop :=
  ∀ n, P8444279004367431363.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8444279004367431363.correct : P8444279004367431363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P8444279004367431363.a, A163608.P1663082391884477451.a] [A060995, A060995.P18033901739238950703.a, A161941, A161941.P13477428835857928440.a]

end A163608

/-! ## A163608.P18436545168383099216

`A007052(n+1)+2*A006012(n)`
-/

namespace A163608.P18436545168383099216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007052 (n + 1) + 2 * A006012 n

end

end A163608.P18436545168383099216

namespace A163608

/-- `A007052(n+1)+2*A006012(n)` -/
def P18436545168383099216.Spec : Prop :=
  ∀ n, P18436545168383099216.a n = A163608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18436545168383099216.correct : P18436545168383099216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163608] [A163608.P18436545168383099216.a, A163608.P1663082391884477451.a] [A006012, A006012.P2662888881248971976.a, A007052, A007052.P1028179172353174515.a]

end A163608

/-!
# A163609: a(n) = ((5 + 2*sqrt(2))*(3 + sqrt(2))^n + (5 - 2*sqrt(2))*(3 - sqrt(2))^n)/2.

The programs for A163609, the canonical program `A163609.P5453406577255148823` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163609 has offset 0).

The definition of A163609 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163609.P17977272455563215777

`ogf((5-11x)/(1-6x+7x^2))`
-/

namespace A163609.P17977272455563215777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -11] [1, -6, 7] n

end

end A163609.P17977272455563215777

namespace A163609

/-- `ogf((5-11x)/(1-6x+7x^2))` -/
def P17977272455563215777.Spec : Prop :=
  ∀ n, P17977272455563215777.a n = A163609 n

/-- Found by the tactic `generating_function`. -/
theorem P17977272455563215777.correct : P17977272455563215777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163609, Nat.add_sub_cancel, A163609.P17977272455563215777.a, A163609.P5453406577255148823.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163609

/-! ## A163609.P5453406577255148823

`6*a(n-1)-7*a(n-2)` with `a(0)=5, a(1)=19`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163609

/-- `6*a(n-1)-7*a(n-2)` -/
def P5453406577255148823.Spec : Prop :=
  ∀ n, P5453406577255148823.a n = A163609 n

theorem P5453406577255148823.correct : P5453406577255148823.Spec := by
  intro n
  simp only [A163609]

end A163609

/-! ## A163609.P1595953161619060624

`5*A081179(n+1)-11*A081179(n)`
-/

namespace A163609.P1595953161619060624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A081179 (n + 1) - 11 * A081179 n

end

end A163609.P1595953161619060624

namespace A163609

/-- `5*A081179(n+1)-11*A081179(n)` -/
def P1595953161619060624.Spec : Prop :=
  ∀ n, P1595953161619060624.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1595953161619060624.correct : P1595953161619060624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P1595953161619060624.a, A163609.P5453406577255148823.a] [A081179, A081179.P11786165712224295539.a]

end A163609

/-! ## A163609.P17840164626067818177

`∑{#}[n, C(n, #)*A163608(#)]`
-/

namespace A163609.P17840164626067818177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163608 k

end

end A163609.P17840164626067818177

namespace A163609

/-- `∑{#}[n, C(n, #)*A163608(#)]` -/
def P17840164626067818177.Spec : Prop :=
  ∀ n, P17840164626067818177.a n = A163609 n

end A163609

/-! ## A163609.P14474646860181577514

`A162270(n)+2*A081179(n)`
-/

namespace A163609.P14474646860181577514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162270 n + 2 * A081179 n

end

end A163609.P14474646860181577514

namespace A163609

/-- `A162270(n)+2*A081179(n)` -/
def P14474646860181577514.Spec : Prop :=
  ∀ n, P14474646860181577514.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14474646860181577514.correct : P14474646860181577514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P14474646860181577514.a, A163609.P5453406577255148823.a] [A081179, A081179.P11786165712224295539.a, A162270, A162270.P299828216089557535.a]

end A163609

/-! ## A163609.P15604915093069652592

`A102285(n)+2*A161944(n)`
-/

namespace A163609.P15604915093069652592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n + 2 * A161944 n

end

end A163609.P15604915093069652592

namespace A163609

/-- `A102285(n)+2*A161944(n)` -/
def P15604915093069652592.Spec : Prop :=
  ∀ n, P15604915093069652592.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15604915093069652592.correct : P15604915093069652592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P15604915093069652592.a, A163609.P5453406577255148823.a] [A102285, A102285.P2644579289363652315.a, A161944, A161944.P3131211168790516510.a]

end A163609

/-! ## A163609.P1267032309223552542

`A083878(n+1)+Δ[A083878(n)]`
-/

namespace A163609.P1267032309223552542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083878 (n + 1) + (f1 (n + 1) - f1 n)

end

end A163609.P1267032309223552542

namespace A163609

/-- `A083878(n+1)+Δ[A083878(n)]` -/
def P1267032309223552542.Spec : Prop :=
  ∀ n, P1267032309223552542.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1267032309223552542.correct : P1267032309223552542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P1267032309223552542.f1, A163609.P1267032309223552542.a, A163609.P5453406577255148823.a] [A083878, A083878.P9255728644352349424.a]

end A163609

/-! ## A163609.P9523712618351086725

`A163606(n)+A163606(n)-A163348(n)`
-/

namespace A163609.P9523712618351086725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163606 n + (A163606 n - A163348 n)

end

end A163609.P9523712618351086725

namespace A163609

/-- `A163606(n)+A163606(n)-A163348(n)` -/
def P9523712618351086725.Spec : Prop :=
  ∀ n, P9523712618351086725.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9523712618351086725.correct : P9523712618351086725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P9523712618351086725.a, A163609.P5453406577255148823.a] [A163348, A163348.P6387643395593519922.a, A163606, A163606.P404356851543253425.a]

end A163609

/-! ## A163609.P1334835027302138030

`((5+2*sqrt(2))*(sqrt(2)+3)^n+(5-2*sqrt(2))*(3-sqrt(2))^n)/2`
-/

namespace A163609.P1334835027302138030
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + 2 * Real.sqrt (2 : ℝ)) * (Real.sqrt (2 : ℝ) + 3) ^ n + (5 - 2 * Real.sqrt (2 : ℝ)) * (3 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163609.P1334835027302138030

namespace A163609

/-- `((5+2*sqrt(2))*(sqrt(2)+3)^n+(5-2*sqrt(2))*(3-sqrt(2))^n)/2` -/
def P1334835027302138030.Spec : Prop :=
  ∀ n, P1334835027302138030.a n = (A163609 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1334835027302138030.correct : P1334835027302138030.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163609, Nat.add_sub_cancel, A163609.P1334835027302138030.a, A163609.P5453406577255148823.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163609, Nat.add_sub_cancel, A163609.P1334835027302138030.a, A163609.P5453406577255148823.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163609

/-! ## A163609.P13325853023190308241

`Δ[A163348(n)]-A163614(n)`
-/

namespace A163609.P13325853023190308241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A163614 n

end

end A163609.P13325853023190308241

namespace A163609

/-- `Δ[A163348(n)]-A163614(n)` -/
def P13325853023190308241.Spec : Prop :=
  ∀ n, P13325853023190308241.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13325853023190308241.correct : P13325853023190308241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P13325853023190308241.f1, A163609.P13325853023190308241.a, A163609.P5453406577255148823.a] [A163348, A163348.P6387643395593519922.a, A163614, A163614.P10482562429390466359.a]

end A163609

/-! ## A163609.P9476912428224063799

`2*A163606(n)-A163348(n)`
-/

namespace A163609.P9476912428224063799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163606 n - A163348 n

end

end A163609.P9476912428224063799

namespace A163609

/-- `2*A163606(n)-A163348(n)` -/
def P9476912428224063799.Spec : Prop :=
  ∀ n, P9476912428224063799.a n = A163609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9476912428224063799.correct : P9476912428224063799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163609] [A163609.P9476912428224063799.a, A163609.P5453406577255148823.a] [A163348, A163348.P6387643395593519922.a, A163606, A163606.P404356851543253425.a]

end A163609

/-! ## A163609.P16231787204847465742

`A102285(n+2)%(A102285(n+1)+A102285(n))`
-/

namespace A163609.P16231787204847465742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102285 (n + 2)) (A102285 (n + 1) + A102285 n)

end

end A163609.P16231787204847465742

namespace A163609

/-- `A102285(n+2)%(A102285(n+1)+A102285(n))` -/
def P16231787204847465742.Spec : Prop :=
  ∀ n, P16231787204847465742.a n = A163609 n

end A163609

/-! ## A163609.P5887158027050033831

`∑{#}[n, (-1)^(n-#)*C(n, #)*A163610(#)]`
-/

namespace A163609.P5887158027050033831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A163610 k : ℚ)

end

end A163609.P5887158027050033831

namespace A163609

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A163610(#)]` -/
def P5887158027050033831.Spec : Prop :=
  ∀ n, P5887158027050033831.a n = (A163609 n : ℚ)

end A163609

/-!
# A163610: a(n) = ((5 + 2*sqrt(2))*(4 + sqrt(2))^n + (5 - 2*sqrt(2))*(4 - sqrt(2))^n)/2.

The programs for A163610, the canonical program `A163610.P11225952386309572997` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163610 has offset 0).

The definition of A163610 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163610.P17219837708925042212

`ogf((5-16x)/(1-8x+14x^2))`
-/

namespace A163610.P17219837708925042212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -16] [1, -8, 14] n

end

end A163610.P17219837708925042212

namespace A163610

/-- `ogf((5-16x)/(1-8x+14x^2))` -/
def P17219837708925042212.Spec : Prop :=
  ∀ n, P17219837708925042212.a n = A163610 n

/-- Found by the tactic `generating_function`. -/
theorem P17219837708925042212.correct : P17219837708925042212.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163610, Nat.add_sub_cancel, A163610.P17219837708925042212.a, A163610.P11225952386309572997.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163610

/-! ## A163610.P11225952386309572997

`8*a(n-1)-14*a(n-2)` with `a(0)=5, a(1)=24`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163610

/-- `8*a(n-1)-14*a(n-2)` -/
def P11225952386309572997.Spec : Prop :=
  ∀ n, P11225952386309572997.a n = A163610 n

theorem P11225952386309572997.correct : P11225952386309572997.Spec := by
  intro n
  simp only [A163610]

end A163610

/-! ## A163610.P1451242055917559052

`((5+2*sqrt(2))*(sqrt(2)+4)^n+(5-2*sqrt(2))*(4-sqrt(2))^n)/2`
-/

namespace A163610.P1451242055917559052
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + 2 * Real.sqrt (2 : ℝ)) * (Real.sqrt (2 : ℝ) + 4) ^ n + (5 - 2 * Real.sqrt (2 : ℝ)) * (4 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163610.P1451242055917559052

namespace A163610

/-- `((5+2*sqrt(2))*(sqrt(2)+4)^n+(5-2*sqrt(2))*(4-sqrt(2))^n)/2` -/
def P1451242055917559052.Spec : Prop :=
  ∀ n, P1451242055917559052.a n = (A163610 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1451242055917559052.correct : P1451242055917559052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163610, Nat.add_sub_cancel, A163610.P1451242055917559052.a, A163610.P11225952386309572997.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163610, Nat.add_sub_cancel, A163610.P1451242055917559052.a, A163610.P11225952386309572997.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163610

/-! ## A163610.P3920259842765731516

`∑{#}[n, C(n, #)*A163609(#)]`
-/

namespace A163610.P3920259842765731516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163609 k

end

end A163610.P3920259842765731516

namespace A163610

/-- `∑{#}[n, C(n, #)*A163609(#)]` -/
def P3920259842765731516.Spec : Prop :=
  ∀ n, P3920259842765731516.a n = A163610 n

end A163610

/-! ## A163610.P7073161171831837687

`A163350(n+1)-A163615(n)`
-/

namespace A163610.P7073161171831837687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163350 (n + 1) - A163615 n

end

end A163610.P7073161171831837687

namespace A163610

/-- `A163350(n+1)-A163615(n)` -/
def P7073161171831837687.Spec : Prop :=
  ∀ n, P7073161171831837687.a n = A163610 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7073161171831837687.correct : P7073161171831837687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163610] [A163610.P7073161171831837687.a, A163610.P11225952386309572997.a] [A163350, A163350.P994586948647026021.a, A163615, A163615.P9526934099632185611.a]

end A163610

/-! ## A163610.P16993262015451908663

`6*A161731(n)-A163350(n)`
-/

namespace A163610.P16993262015451908663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A161731 n - A163350 n

end

end A163610.P16993262015451908663

namespace A163610

/-- `6*A161731(n)-A163350(n)` -/
def P16993262015451908663.Spec : Prop :=
  ∀ n, P16993262015451908663.a n = A163610 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16993262015451908663.correct : P16993262015451908663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163610] [A163610.P16993262015451908663.a, A163610.P11225952386309572997.a] [A161731, A161731.P8224761327095385122.a, A163350, A163350.P994586948647026021.a]

end A163610

/-! ## A163610.P14584387348475233504

`Δ[2*A083879(n)]-A083879(n)`
-/

namespace A163610.P14584387348475233504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A083879 n

end

end A163610.P14584387348475233504

namespace A163610

/-- `Δ[2*A083879(n)]-A083879(n)` -/
def P14584387348475233504.Spec : Prop :=
  ∀ n, P14584387348475233504.a n = A163610 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14584387348475233504.correct : P14584387348475233504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163610] [A163610.P14584387348475233504.f1, A163610.P14584387348475233504.a, A163610.P11225952386309572997.a] [A083879, A083879.P7453172027590524861.a]

end A163610

/-! ## A163610.P9361315513329111034

`A161731(n+1)-2*A081180(n)`
-/

namespace A163610.P9361315513329111034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 (n + 1) - 2 * A081180 n

end

end A163610.P9361315513329111034

namespace A163610

/-- `A161731(n+1)-2*A081180(n)` -/
def P9361315513329111034.Spec : Prop :=
  ∀ n, P9361315513329111034.a n = A163610 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9361315513329111034.correct : P9361315513329111034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163610] [A163610.P9361315513329111034.a, A163610.P11225952386309572997.a] [A081180, A081180.P2827415332566419833.a, A161731, A161731.P8224761327095385122.a]

end A163610

/-! ## A163610.P14544962446994034547

`∑{#}[n, (-1)^(n-#)*C(n, #)*A163611(#)]`
-/

namespace A163610.P14544962446994034547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A163611 k : ℚ)

end

end A163610.P14544962446994034547

namespace A163610

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A163611(#)]` -/
def P14544962446994034547.Spec : Prop :=
  ∀ n, P14544962446994034547.a n = (A163610 n : ℚ)

end A163610

/-!
# A163611: a(n) = ((5 + 2*sqrt(2))*(5 + sqrt(2))^n + (5 - 2*sqrt(2))*(5 - sqrt(2))^n)/2.

The programs for A163611, the canonical program `A163611.P13470172246636587633` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163611 has offset 0).

The definition of A163611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((5+2*sqrt(2))*(5+sqrt(2))^n+(5-2*sqrt(2))*(5-sqrt(2))^n)/2` (program `A163611.P11448119888075336505`, by `A163611.P11448119888075336505.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163611.P15116131452601964150

`ogf((5-21x)/(1-10x+23x^2))`
-/

namespace A163611.P15116131452601964150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -21] [1, -10, 23] n

end

end A163611.P15116131452601964150

namespace A163611

/-- `ogf((5-21x)/(1-10x+23x^2))` -/
def P15116131452601964150.Spec : Prop :=
  ∀ n, P15116131452601964150.a n = A163611 n

/-- Found by the tactic `generating_function`. -/
theorem P15116131452601964150.correct : P15116131452601964150.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163611, Nat.add_sub_cancel, A163611.P15116131452601964150.a, A163611.P13470172246636587633.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163611

/-! ## A163611.P13470172246636587633

`10*a(n-1)-23*a(n-2)` with `a(0)=5, a(1)=29`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163611

/-- `10*a(n-1)-23*a(n-2)` -/
def P13470172246636587633.Spec : Prop :=
  ∀ n, P13470172246636587633.a n = A163611 n

theorem P13470172246636587633.correct : P13470172246636587633.Spec := by
  intro n
  simp only [A163611]

end A163611

/-! ## A163611.P11448119888075336505

`((5+2*sqrt(2))*(5+sqrt(2))^n+(5-2*sqrt(2))*(5-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163611.P11448119888075336505
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + 2 * Real.sqrt (2 : ℝ)) * (5 + Real.sqrt (2 : ℝ)) ^ n + (5 - 2 * Real.sqrt (2 : ℝ)) * (5 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163611.P11448119888075336505

namespace A163611

/-- `((5+2*sqrt(2))*(5+sqrt(2))^n+(5-2*sqrt(2))*(5-sqrt(2))^n)/2` -/
def P11448119888075336505.Spec : Prop :=
  ∀ n, P11448119888075336505.a n = (A163611 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11448119888075336505.correct : P11448119888075336505.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163611, Nat.add_sub_cancel, A163611.P11448119888075336505.a, A163611.P13470172246636587633.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163611, Nat.add_sub_cancel, A163611.P11448119888075336505.a, A163611.P13470172246636587633.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163611

/-! ## A163611.P10867281855556854143

`∑{#}[n, C(n, #)*A163610(#)]`
-/

namespace A163611.P10867281855556854143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163610 k

end

end A163611.P10867281855556854143

namespace A163611

/-- `∑{#}[n, C(n, #)*A163610(#)]` -/
def P10867281855556854143.Spec : Prop :=
  ∀ n, P10867281855556854143.a n = A163611 n

end A163611

/-! ## A163611.P2145982382906385796

`5*A161734(n)-A081182(n)`
-/

namespace A163611.P2145982382906385796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A161734 n - A081182 n

end

end A163611.P2145982382906385796

namespace A163611

/-- `5*A161734(n)-A081182(n)` -/
def P2145982382906385796.Spec : Prop :=
  ∀ n, P2145982382906385796.a n = A163611 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2145982382906385796.correct : P2145982382906385796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163611] [A163611.P2145982382906385796.a, A163611.P13470172246636587633.a] [A081182, A081182.P1222866382750923493.a, A161734, A161734.P17907890004486119413.a]

end A163611

/-! ## A163611.P15494197367044288054

`6*A161734(n)-A163346(n)`
-/

namespace A163611.P15494197367044288054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A161734 n - A163346 n

end

end A163611.P15494197367044288054

namespace A163611

/-- `6*A161734(n)-A163346(n)` -/
def P15494197367044288054.Spec : Prop :=
  ∀ n, P15494197367044288054.a n = A163611 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15494197367044288054.correct : P15494197367044288054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163611] [A163611.P15494197367044288054.a, A163611.P13470172246636587633.a] [A161734, A161734.P17907890004486119413.a, A163346, A163346.P6694761611504199943.a]

end A163611

/-! ## A163611.P18371225018986021104

`A161734(n+1)-A164031(n)`
-/

namespace A163611.P18371225018986021104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161734 (n + 1) - A164031 n

end

end A163611.P18371225018986021104

namespace A163611

/-- `A161734(n+1)-A164031(n)` -/
def P18371225018986021104.Spec : Prop :=
  ∀ n, P18371225018986021104.a n = A163611 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18371225018986021104.correct : P18371225018986021104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163611] [A163611.P18371225018986021104.a, A163611.P13470172246636587633.a] [A161734, A161734.P17907890004486119413.a, A164031, A164031.P2951985782430388968.a]

end A163611

/-! ## A163611.P8463896494448567075

`7*A161734(n)-A164035(n)`
-/

namespace A163611.P8463896494448567075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A161734 n - A164035 n

end

end A163611.P8463896494448567075

namespace A163611

/-- `7*A161734(n)-A164035(n)` -/
def P8463896494448567075.Spec : Prop :=
  ∀ n, P8463896494448567075.a n = A163611 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8463896494448567075.correct : P8463896494448567075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163611] [A163611.P8463896494448567075.a, A163611.P13470172246636587633.a] [A161734, A161734.P17907890004486119413.a, A164035, A164035.P9036332813467205424.a]

end A163611

/-! ## A163611.P17558530824201254949

`A163346(n+1)-(A164031(n)+A081182(n+1))`
-/

namespace A163611.P17558530824201254949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163346 (n + 1) - (A164031 n + A081182 (n + 1))

end

end A163611.P17558530824201254949

namespace A163611

/-- `A163346(n+1)-(A164031(n)+A081182(n+1))` -/
def P17558530824201254949.Spec : Prop :=
  ∀ n, P17558530824201254949.a n = A163611 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17558530824201254949.correct : P17558530824201254949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163611] [A163611.P17558530824201254949.a, A163611.P13470172246636587633.a] [A081182, A081182.P1222866382750923493.a, A163346, A163346.P6694761611504199943.a, A164031, A164031.P2951985782430388968.a]

end A163611

/-! ## A163611.P13796071692807292549

`A164035(n+2)%A164035(n+1)-A164031(n)`
-/

namespace A163611.P13796071692807292549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A164035 (n + 2)) (A164035 (n + 1)) - A164031 n

end

end A163611.P13796071692807292549

namespace A163611

/-- `A164035(n+2)%A164035(n+1)-A164031(n)` -/
def P13796071692807292549.Spec : Prop :=
  ∀ n, P13796071692807292549.a n = A163611 n

end A163611

/-!
# A163613: a(n) = ((1 + 3*sqrt(2))*(2 + sqrt(2))^n + (1 - 3*sqrt(2))*(2 - sqrt(2))^n)/2.

The programs for A163613, the canonical program `A163613.P3604274273288887266` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163613 has offset 0).

The definition of A163613 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163613.P7059155304835760461

`ogf((1+4x)/(1-4x+2x^2))`
-/

namespace A163613.P7059155304835760461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -4, 2] n

end

end A163613.P7059155304835760461

namespace A163613

/-- `ogf((1+4x)/(1-4x+2x^2))` -/
def P7059155304835760461.Spec : Prop :=
  ∀ n, P7059155304835760461.a n = A163613 n

/-- Found by the tactic `generating_function`. -/
theorem P7059155304835760461.correct : P7059155304835760461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163613, Nat.add_sub_cancel, A163613.P7059155304835760461.a, A163613.P3604274273288887266.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163613

/-! ## A163613.P3604274273288887266

`4*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163613

/-- `4*a(n-1)-2*a(n-2)` -/
def P3604274273288887266.Spec : Prop :=
  ∀ n, P3604274273288887266.a n = A163613 n

theorem P3604274273288887266.correct : P3604274273288887266.Spec := by
  intro n
  simp only [A163613]

end A163613

/-! ## A163613.P17823340136836719638

`2*(2*a(n-1)-a(n-2))` with `a(0)=1, a(1)=8`
-/

namespace A163613.P17823340136836719638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  2 * (2 * a (n - 1) - a (n - 2))

end

end A163613.P17823340136836719638

namespace A163613

/-- `2*(2*a(n-1)-a(n-2))` -/
def P17823340136836719638.Spec : Prop :=
  ∀ n, P17823340136836719638.a n = A163613 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17823340136836719638.correct : P17823340136836719638.Spec := by
  intro n
  simp only [A163613, Nat.add_sub_cancel, A163613.P17823340136836719638.a, A163613.P3604274273288887266.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A163613

/-! ## A163613.P2450195142348005626

`((1+3*sqrt(2))*(2+sqrt(2))^n+(1-3*sqrt(2))*(2-sqrt(2))^n)/2`
-/

namespace A163613.P2450195142348005626
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + 3 * Real.sqrt (2 : ℝ)) * (2 + Real.sqrt (2 : ℝ)) ^ n + (1 - 3 * Real.sqrt (2 : ℝ)) * (2 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163613.P2450195142348005626

namespace A163613

/-- `((1+3*sqrt(2))*(2+sqrt(2))^n+(1-3*sqrt(2))*(2-sqrt(2))^n)/2` -/
def P2450195142348005626.Spec : Prop :=
  ∀ n, P2450195142348005626.a n = (A163613 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2450195142348005626.correct : P2450195142348005626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163613, Nat.add_sub_cancel, A163613.P2450195142348005626.a, A163613.P3604274273288887266.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163613, Nat.add_sub_cancel, A163613.P2450195142348005626.a, A163613.P3604274273288887266.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163613

/-! ## A163613.P14982442769929920727

`∑{#}[n, C(n, #)*A048694(#)]`
-/

namespace A163613.P14982442769929920727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A048694 k

end

end A163613.P14982442769929920727

namespace A163613

/-- `∑{#}[n, C(n, #)*A048694(#)]` -/
def P14982442769929920727.Spec : Prop :=
  ∀ n, P14982442769929920727.a n = A163613 n

end A163613

/-! ## A163613.P13604100935431506572

`∑{#}[n+1, C(n+1, #)*A221172(#)]`
-/

namespace A163613.P13604100935431506572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A221172 k

end

end A163613.P13604100935431506572

namespace A163613

/-- `∑{#}[n+1, C(n+1, #)*A221172(#)]` -/
def P13604100935431506572.Spec : Prop :=
  ∀ n, P13604100935431506572.a n = A163613 n

end A163613

/-! ## A163613.P17245673782583097633

`A164298(n)+A106731(n)`
-/

namespace A163613.P17245673782583097633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164298 n + A106731 n

end

end A163613.P17245673782583097633

namespace A163613

/-- `A164298(n)+A106731(n)` -/
def P17245673782583097633.Spec : Prop :=
  ∀ n, P17245673782583097633.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17245673782583097633.correct : P17245673782583097633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P17245673782583097633.a, A163613.P3604274273288887266.a] [A106731, A106731.P2851070938052538552.a, A164298, A164298.P15462841741568578987.a]

end A163613

/-! ## A163613.P8248933493149037698

`A111566(n)-A106731(n)`
-/

namespace A163613.P8248933493149037698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111566 n - A106731 n

end

end A163613.P8248933493149037698

namespace A163613

/-- `A111566(n)-A106731(n)` -/
def P8248933493149037698.Spec : Prop :=
  ∀ n, P8248933493149037698.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8248933493149037698.correct : P8248933493149037698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P8248933493149037698.a, A163613.P3604274273288887266.a] [A106731, A106731.P2851070938052538552.a, A111566, A111566.P8945683267204842856.a]

end A163613

/-! ## A163613.P1224363656715766176

`A111566(n)+A060995(n+1)`
-/

namespace A163613.P1224363656715766176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111566 n + A060995 (n + 1)

end

end A163613.P1224363656715766176

namespace A163613

/-- `A111566(n)+A060995(n+1)` -/
def P1224363656715766176.Spec : Prop :=
  ∀ n, P1224363656715766176.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1224363656715766176.correct : P1224363656715766176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P1224363656715766176.a, A163613.P3604274273288887266.a] [A060995, A060995.P18033901739238950703.a, A111566, A111566.P8945683267204842856.a]

end A163613

/-! ## A163613.P10203733969666286631

`A164298(n)-A060995(n+1)`
-/

namespace A163613.P10203733969666286631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164298 n - A060995 (n + 1)

end

end A163613.P10203733969666286631

namespace A163613

/-- `A164298(n)-A060995(n+1)` -/
def P10203733969666286631.Spec : Prop :=
  ∀ n, P10203733969666286631.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10203733969666286631.correct : P10203733969666286631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P10203733969666286631.a, A163613.P3604274273288887266.a] [A060995, A060995.P18033901739238950703.a, A164298, A164298.P15462841741568578987.a]

end A163613

/-! ## A163613.P2147364017466532371

`A161941(n+1)-A265185(n)`
-/

namespace A163613.P2147364017466532371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 (n + 1) - A265185 n

end

end A163613.P2147364017466532371

namespace A163613

/-- `A161941(n+1)-A265185(n)` -/
def P2147364017466532371.Spec : Prop :=
  ∀ n, P2147364017466532371.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2147364017466532371.correct : P2147364017466532371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P2147364017466532371.a, A163613.P3604274273288887266.a] [A161941, A161941.P13477428835857928440.a, A265185, A265185.P13911797425153417806.a, A056236, A056236.P4307867653412060877.a]

end A163613

/-! ## A163613.P8666123898676109922

`A007070(n)-2*A106731(n)`
-/

namespace A163613.P8666123898676109922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 n - 2 * A106731 n

end

end A163613.P8666123898676109922

namespace A163613

/-- `A007070(n)-2*A106731(n)` -/
def P8666123898676109922.Spec : Prop :=
  ∀ n, P8666123898676109922.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8666123898676109922.correct : P8666123898676109922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P8666123898676109922.a, A163613.P3604274273288887266.a] [A007070, A007070.P13442380677436507997.a, A106731, A106731.P2851070938052538552.a]

end A163613

/-! ## A163613.P6990275042096026404

`2*A111567(n)-A006012(n)`
-/

namespace A163613.P6990275042096026404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111567 n - A006012 n

end

end A163613.P6990275042096026404

namespace A163613

/-- `2*A111567(n)-A006012(n)` -/
def P6990275042096026404.Spec : Prop :=
  ∀ n, P6990275042096026404.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6990275042096026404.correct : P6990275042096026404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P6990275042096026404.a, A163613.P3604274273288887266.a] [A006012, A006012.P2662888881248971976.a, A111567, A111567.P5018651694238807994.a]

end A163613

/-! ## A163613.P6918110368826576192

`2*A111566(n)-A007070(n)`
-/

namespace A163613.P6918110368826576192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111566 n - A007070 n

end

end A163613.P6918110368826576192

namespace A163613

/-- `2*A111566(n)-A007070(n)` -/
def P6918110368826576192.Spec : Prop :=
  ∀ n, P6918110368826576192.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6918110368826576192.correct : P6918110368826576192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P6918110368826576192.a, A163613.P3604274273288887266.a] [A007070, A007070.P13442380677436507997.a, A111566, A111566.P8945683267204842856.a]

end A163613

/-! ## A163613.P10009625890074017853

`3*A007070(n)-A056236(n)`
-/

namespace A163613.P10009625890074017853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A007070 n - A056236 n

end

end A163613.P10009625890074017853

namespace A163613

/-- `3*A007070(n)-A056236(n)` -/
def P10009625890074017853.Spec : Prop :=
  ∀ n, P10009625890074017853.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10009625890074017853.correct : P10009625890074017853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P10009625890074017853.a, A163613.P3604274273288887266.a] [A007070, A007070.P13442380677436507997.a, A056236, A056236.P4307867653412060877.a]

end A163613

/-! ## A163613.P3763297887836866736

`∑[A056236(n)+A007052(n)]-2`
-/

namespace A163613.P3763297887836866736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 n + A007052 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A163613.P3763297887836866736

namespace A163613

/-- `∑[A056236(n)+A007052(n)]-2` -/
def P3763297887836866736.Spec : Prop :=
  ∀ n, P3763297887836866736.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3763297887836866736.correct : P3763297887836866736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P3763297887836866736.f1, A163613.P3763297887836866736.a, A163613.P3604274273288887266.a] [A007052, A007052.P1028179172353174515.a, A056236, A056236.P4307867653412060877.a]

end A163613

/-! ## A163613.P12630438984663397049

`∑[A007052(n)]-2*A106731(n)`
-/

namespace A163613.P12630438984663397049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007052 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A106731 n

end

end A163613.P12630438984663397049

namespace A163613

/-- `∑[A007052(n)]-2*A106731(n)` -/
def P12630438984663397049.Spec : Prop :=
  ∀ n, P12630438984663397049.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12630438984663397049.correct : P12630438984663397049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P12630438984663397049.f1, A163613.P12630438984663397049.a, A163613.P3604274273288887266.a] [A007052, A007052.P1028179172353174515.a, A106731, A106731.P2851070938052538552.a]

end A163613

/-! ## A163613.P779088735388980573

`A007070(n)+2*A060995(n+1)`
-/

namespace A163613.P779088735388980573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 n + 2 * A060995 (n + 1)

end

end A163613.P779088735388980573

namespace A163613

/-- `A007070(n)+2*A060995(n+1)` -/
def P779088735388980573.Spec : Prop :=
  ∀ n, P779088735388980573.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P779088735388980573.correct : P779088735388980573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P779088735388980573.a, A163613.P3604274273288887266.a] [A007070, A007070.P13442380677436507997.a, A060995, A060995.P18033901739238950703.a]

end A163613

/-! ## A163613.P5679387650242319849

`A007070(n+1)-3*A006012(n)`
-/

namespace A163613.P5679387650242319849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 (n + 1) - 3 * A006012 n

end

end A163613.P5679387650242319849

namespace A163613

/-- `A007070(n+1)-3*A006012(n)` -/
def P5679387650242319849.Spec : Prop :=
  ∀ n, P5679387650242319849.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5679387650242319849.correct : P5679387650242319849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P5679387650242319849.a, A163613.P3604274273288887266.a] [A006012, A006012.P2662888881248971976.a, A007070, A007070.P13442380677436507997.a]

end A163613

/-! ## A163613.P548376087165558338

`A007070(n)+A111566(n)-A006012(n)`
-/

namespace A163613.P548376087165558338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 n + (A111566 n - A006012 n)

end

end A163613.P548376087165558338

namespace A163613

/-- `A007070(n)+A111566(n)-A006012(n)` -/
def P548376087165558338.Spec : Prop :=
  ∀ n, P548376087165558338.a n = A163613 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P548376087165558338.correct : P548376087165558338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163613] [A163613.P548376087165558338.a, A163613.P3604274273288887266.a] [A006012, A006012.P2662888881248971976.a, A007070, A007070.P13442380677436507997.a, A111566, A111566.P8945683267204842856.a]

end A163613

/-!
# A163614: a(n) = ((1 + 3*sqrt(2))*(3 + sqrt(2))^n + (1 - 3*sqrt(2))*(3 - sqrt(2))^n)/2.

The programs for A163614, the canonical program `A163614.P10482562429390466359` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163614 has offset 0).

The definition of A163614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((1+3*sqrt(2))*(3+sqrt(2))^n+(1-3*sqrt(2))*(3-sqrt(2))^n)/2` (program `A163614.P2783706411724461983`, by `A163614.P2783706411724461983.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163614.P11127530620269851164

`ogf((1+3x)/(1-6x+7x^2))`
-/

namespace A163614.P11127530620269851164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -6, 7] n

end

end A163614.P11127530620269851164

namespace A163614

/-- `ogf((1+3x)/(1-6x+7x^2))` -/
def P11127530620269851164.Spec : Prop :=
  ∀ n, P11127530620269851164.a n = A163614 n

/-- Found by the tactic `generating_function`. -/
theorem P11127530620269851164.correct : P11127530620269851164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163614, Nat.add_sub_cancel, A163614.P11127530620269851164.a, A163614.P10482562429390466359.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163614

/-! ## A163614.P10482562429390466359

`6*a(n-1)-7*a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163614

/-- `6*a(n-1)-7*a(n-2)` -/
def P10482562429390466359.Spec : Prop :=
  ∀ n, P10482562429390466359.a n = A163614 n

theorem P10482562429390466359.correct : P10482562429390466359.Spec := by
  intro n
  simp only [A163614]

end A163614

/-! ## A163614.P2783706411724461983

`((1+3*sqrt(2))*(3+sqrt(2))^n+(1-3*sqrt(2))*(3-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163614.P2783706411724461983
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + 3 * Real.sqrt (2 : ℝ)) * (3 + Real.sqrt (2 : ℝ)) ^ n + (1 - 3 * Real.sqrt (2 : ℝ)) * (3 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163614.P2783706411724461983

namespace A163614

/-- `((1+3*sqrt(2))*(3+sqrt(2))^n+(1-3*sqrt(2))*(3-sqrt(2))^n)/2` -/
def P2783706411724461983.Spec : Prop :=
  ∀ n, P2783706411724461983.a n = (A163614 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2783706411724461983.correct : P2783706411724461983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163614, Nat.add_sub_cancel, A163614.P2783706411724461983.a, A163614.P10482562429390466359.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163614, Nat.add_sub_cancel, A163614.P2783706411724461983.a, A163614.P10482562429390466359.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163614

/-! ## A163614.P5299922563861120844

`∑{#}[n, C(n, #)*A163613(#)]`
-/

namespace A163614.P5299922563861120844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163613 k

end

end A163614.P5299922563861120844

namespace A163614

/-- `∑{#}[n, C(n, #)*A163613(#)]` -/
def P5299922563861120844.Spec : Prop :=
  ∀ n, P5299922563861120844.a n = A163614 n

end A163614

/-! ## A163614.P8134983331040636251

`A163348(n)+2*A081179(n)`
-/

namespace A163614.P8134983331040636251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163348 n + 2 * A081179 n

end

end A163614.P8134983331040636251

namespace A163614

/-- `A163348(n)+2*A081179(n)` -/
def P8134983331040636251.Spec : Prop :=
  ∀ n, P8134983331040636251.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8134983331040636251.correct : P8134983331040636251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P8134983331040636251.a, A163614.P10482562429390466359.a] [A081179, A081179.P11786165712224295539.a, A163348, A163348.P6387643395593519922.a]

end A163614

/-! ## A163614.P6371714884643414798

`A164299(n)-2*A081179(n)`
-/

namespace A163614.P6371714884643414798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164299 n - 2 * A081179 n

end

end A163614.P6371714884643414798

namespace A163614

/-- `A164299(n)-2*A081179(n)` -/
def P6371714884643414798.Spec : Prop :=
  ∀ n, P6371714884643414798.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6371714884643414798.correct : P6371714884643414798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P6371714884643414798.a, A163614.P10482562429390466359.a] [A081179, A081179.P11786165712224295539.a, A164299, A164299.P11916543774408298108.a]

end A163614

/-! ## A163614.P2107181392235093676

`2*A163348(n)-A102285(n)`
-/

namespace A163614.P2107181392235093676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163348 n - A102285 n

end

end A163614.P2107181392235093676

namespace A163614

/-- `2*A163348(n)-A102285(n)` -/
def P2107181392235093676.Spec : Prop :=
  ∀ n, P2107181392235093676.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2107181392235093676.correct : P2107181392235093676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P2107181392235093676.a, A163614.P10482562429390466359.a] [A102285, A102285.P2644579289363652315.a, A163348, A163348.P6387643395593519922.a]

end A163614

/-! ## A163614.P8364509626856522338

`A102285(n)+4*A081179(n)`
-/

namespace A163614.P8364509626856522338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n + 4 * A081179 n

end

end A163614.P8364509626856522338

namespace A163614

/-- `A102285(n)+4*A081179(n)` -/
def P8364509626856522338.Spec : Prop :=
  ∀ n, P8364509626856522338.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8364509626856522338.correct : P8364509626856522338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P8364509626856522338.a, A163614.P10482562429390466359.a] [A081179, A081179.P11786165712224295539.a, A102285, A102285.P2644579289363652315.a]

end A163614

/-! ## A163614.P16955306491854719895

`A081179(n+1)+3*A081179(n)`
-/

namespace A163614.P16955306491854719895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081179 (n + 1) + 3 * A081179 n

end

end A163614.P16955306491854719895

namespace A163614

/-- `A081179(n+1)+3*A081179(n)` -/
def P16955306491854719895.Spec : Prop :=
  ∀ n, P16955306491854719895.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16955306491854719895.correct : P16955306491854719895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P16955306491854719895.a, A163614.P10482562429390466359.a] [A081179, A081179.P11786165712224295539.a]

end A163614

/-! ## A163614.P10801802047070152708

`A081179(n+1)+A081179(n+1)-A083878(n)`
-/

namespace A163614.P10801802047070152708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081179 (n + 1) + (A081179 (n + 1) - A083878 n)

end

end A163614.P10801802047070152708

namespace A163614

/-- `A081179(n+1)+A081179(n+1)-A083878(n)` -/
def P10801802047070152708.Spec : Prop :=
  ∀ n, P10801802047070152708.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10801802047070152708.correct : P10801802047070152708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P10801802047070152708.a, A163614.P10482562429390466359.a] [A081179, A081179.P11786165712224295539.a, A083878, A083878.P9255728644352349424.a]

end A163614

/-! ## A163614.P17550291621087181517

`A102285(n+1)+A102285(n)-A163609(n)`
-/

namespace A163614.P17550291621087181517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 (n + 1) + (A102285 n - A163609 n)

end

end A163614.P17550291621087181517

namespace A163614

/-- `A102285(n+1)+A102285(n)-A163609(n)` -/
def P17550291621087181517.Spec : Prop :=
  ∀ n, P17550291621087181517.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17550291621087181517.correct : P17550291621087181517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P17550291621087181517.a, A163614.P10482562429390466359.a] [A102285, A102285.P2644579289363652315.a, A163609, A163609.P5453406577255148823.a]

end A163614

/-! ## A163614.P7457311556178958176

`A163348(n+1)-(A163609(n)+A163348(n))`
-/

namespace A163614.P7457311556178958176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163348 (n + 1) - (A163609 n + A163348 n)

end

end A163614.P7457311556178958176

namespace A163614

/-- `A163348(n+1)-(A163609(n)+A163348(n))` -/
def P7457311556178958176.Spec : Prop :=
  ∀ n, P7457311556178958176.a n = A163614 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7457311556178958176.correct : P7457311556178958176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163614] [A163614.P7457311556178958176.a, A163614.P10482562429390466359.a] [A163348, A163348.P6387643395593519922.a, A163609, A163609.P5453406577255148823.a]

end A163614

/-! ## A163614.P3367613368410395246

`∑{#}[n, (-1)^(n-#)*C(n, #)*A163615(#)]`
-/

namespace A163614.P3367613368410395246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A163615 k : ℚ)

end

end A163614.P3367613368410395246

namespace A163614

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A163615(#)]` -/
def P3367613368410395246.Spec : Prop :=
  ∀ n, P3367613368410395246.a n = (A163614 n : ℚ)

end A163614

/-!
# A163615: a(n) = ((1 + 3*sqrt(2))*(4 + sqrt(2))^n + (1 - 3*sqrt(2))*(4 - sqrt(2))^n)/2.

The programs for A163615, the canonical program `A163615.P9526934099632185611` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163615 has offset 0).

The definition of A163615 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((1+3*sqrt(2))*(4+sqrt(2))^n+(1-3*sqrt(2))*(4-sqrt(2))^n)/2` (program `A163615.P7355884976030671589`, by `A163615.P7355884976030671589.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163615.P13284130020317369909

`ogf((1+2x)/(1-8x+14x^2))`
-/

namespace A163615.P13284130020317369909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -8, 14] n

end

end A163615.P13284130020317369909

namespace A163615

/-- `ogf((1+2x)/(1-8x+14x^2))` -/
def P13284130020317369909.Spec : Prop :=
  ∀ n, P13284130020317369909.a n = A163615 n

/-- Found by the tactic `generating_function`. -/
theorem P13284130020317369909.correct : P13284130020317369909.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163615, Nat.add_sub_cancel, A163615.P13284130020317369909.a, A163615.P9526934099632185611.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163615

/-! ## A163615.P9526934099632185611

`8*a(n-1)-14*a(n-2)` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163615

/-- `8*a(n-1)-14*a(n-2)` -/
def P9526934099632185611.Spec : Prop :=
  ∀ n, P9526934099632185611.a n = A163615 n

theorem P9526934099632185611.correct : P9526934099632185611.Spec := by
  intro n
  simp only [A163615]

end A163615

/-! ## A163615.P7355884976030671589

`((1+3*sqrt(2))*(4+sqrt(2))^n+(1-3*sqrt(2))*(4-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163615.P7355884976030671589
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + 3 * Real.sqrt (2 : ℝ)) * (4 + Real.sqrt (2 : ℝ)) ^ n + (1 - 3 * Real.sqrt (2 : ℝ)) * (4 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163615.P7355884976030671589

namespace A163615

/-- `((1+3*sqrt(2))*(4+sqrt(2))^n+(1-3*sqrt(2))*(4-sqrt(2))^n)/2` -/
def P7355884976030671589.Spec : Prop :=
  ∀ n, P7355884976030671589.a n = (A163615 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7355884976030671589.correct : P7355884976030671589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163615, Nat.add_sub_cancel, A163615.P7355884976030671589.a, A163615.P9526934099632185611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163615, Nat.add_sub_cancel, A163615.P7355884976030671589.a, A163615.P9526934099632185611.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163615

/-! ## A163615.P17381259824846914285

`∑{#}[n, C(n, #)*A163614(#)]`
-/

namespace A163615.P17381259824846914285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163614 k

end

end A163615.P17381259824846914285

namespace A163615

/-- `∑{#}[n, C(n, #)*A163614(#)]` -/
def P17381259824846914285.Spec : Prop :=
  ∀ n, P17381259824846914285.a n = A163615 n

end A163615

/-! ## A163615.P875022619890436053

`A164072(n)+3*A081180(n)`
-/

namespace A163615.P875022619890436053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164072 n + 3 * A081180 n

end

end A163615.P875022619890436053

namespace A163615

/-- `A164072(n)+3*A081180(n)` -/
def P875022619890436053.Spec : Prop :=
  ∀ n, P875022619890436053.a n = A163615 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P875022619890436053.correct : P875022619890436053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163615] [A163615.P875022619890436053.a, A163615.P9526934099632185611.a] [A081180, A081180.P2827415332566419833.a, A164072, A164072.P16721455752048996142.a]

end A163615

/-! ## A163615.P5182291994924512153

`A164300(n)-2*A081180(n)`
-/

namespace A163615.P5182291994924512153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164300 n - 2 * A081180 n

end

end A163615.P5182291994924512153

namespace A163615

/-- `A164300(n)-2*A081180(n)` -/
def P5182291994924512153.Spec : Prop :=
  ∀ n, P5182291994924512153.a n = A163615 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5182291994924512153.correct : P5182291994924512153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163615] [A163615.P5182291994924512153.a, A163615.P9526934099632185611.a] [A081180, A081180.P2827415332566419833.a, A164300, A164300.P7751636204174072935.a]

end A163615

/-! ## A163615.P4452572689502336250

`A163350(n)+4*A081180(n)`
-/

namespace A163615.P4452572689502336250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163350 n + 4 * A081180 n

end

end A163615.P4452572689502336250

namespace A163615

/-- `A163350(n)+4*A081180(n)` -/
def P4452572689502336250.Spec : Prop :=
  ∀ n, P4452572689502336250.a n = A163615 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4452572689502336250.correct : P4452572689502336250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163615] [A163615.P4452572689502336250.a, A163615.P9526934099632185611.a] [A081180, A081180.P2827415332566419833.a, A163350, A163350.P994586948647026021.a]

end A163615

/-! ## A163615.P11407565257702136879

`A161731(n)+5*A081180(n)`
-/

namespace A163615.P11407565257702136879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 n + 5 * A081180 n

end

end A163615.P11407565257702136879

namespace A163615

/-- `A161731(n)+5*A081180(n)` -/
def P11407565257702136879.Spec : Prop :=
  ∀ n, P11407565257702136879.a n = A163615 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11407565257702136879.correct : P11407565257702136879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163615] [A163615.P11407565257702136879.a, A163615.P9526934099632185611.a] [A081180, A081180.P2827415332566419833.a, A161731, A161731.P8224761327095385122.a]

end A163615

/-! ## A163615.P9065207368193941843

`A081180(n+1)+2*A081180(n)`
-/

namespace A163615.P9065207368193941843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081180 (n + 1) + 2 * A081180 n

end

end A163615.P9065207368193941843

namespace A163615

/-- `A081180(n+1)+2*A081180(n)` -/
def P9065207368193941843.Spec : Prop :=
  ∀ n, P9065207368193941843.a n = A163615 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9065207368193941843.correct : P9065207368193941843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163615] [A163615.P9065207368193941843.a, A163615.P9526934099632185611.a] [A081180, A081180.P2827415332566419833.a]

end A163615

/-! ## A163615.P11466632055452453700

`∑{#}[n, (-1)^(n-#)*C(n, #)*A163616(#)]`
-/

namespace A163615.P11466632055452453700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A163616 k : ℚ)

end

end A163615.P11466632055452453700

namespace A163615

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A163616(#)]` -/
def P11466632055452453700.Spec : Prop :=
  ∀ n, P11466632055452453700.a n = (A163615 n : ℚ)

end A163615

/-!
# A163616: a(n) = ((1 + 3*sqrt(2))*(5 + sqrt(2))^n + (1 - 3*sqrt(2))*(5 - sqrt(2))^n)/2.

The programs for A163616, the canonical program `A163616.P11647714253586319673` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163616 has offset 0).

The definition of A163616 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((1+3*sqrt(2))*(5+sqrt(2))^n+(1-3*sqrt(2))*(5-sqrt(2))^n)/2` (program `A163616.P18288982715218835565`, by `A163616.P18288982715218835565.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163616.P3831563200089454069

`ogf((1+x)/(1-10x+23x^2))`
-/

namespace A163616.P3831563200089454069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -10, 23] n

end

end A163616.P3831563200089454069

namespace A163616

/-- `ogf((1+x)/(1-10x+23x^2))` -/
def P3831563200089454069.Spec : Prop :=
  ∀ n, P3831563200089454069.a n = A163616 n

/-- Found by the tactic `generating_function`. -/
theorem P3831563200089454069.correct : P3831563200089454069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163616, Nat.add_sub_cancel, A163616.P3831563200089454069.a, A163616.P11647714253586319673.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163616

/-! ## A163616.P11647714253586319673

`10*a(n-1)-23*a(n-2)` with `a(0)=1, a(1)=11`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163616

/-- `10*a(n-1)-23*a(n-2)` -/
def P11647714253586319673.Spec : Prop :=
  ∀ n, P11647714253586319673.a n = A163616 n

theorem P11647714253586319673.correct : P11647714253586319673.Spec := by
  intro n
  simp only [A163616]

end A163616

/-! ## A163616.P18288982715218835565

`((1+3*sqrt(2))*(5+sqrt(2))^n+(1-3*sqrt(2))*(5-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163616.P18288982715218835565
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + 3 * Real.sqrt (2 : ℝ)) * (5 + Real.sqrt (2 : ℝ)) ^ n + (1 - 3 * Real.sqrt (2 : ℝ)) * (5 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A163616.P18288982715218835565

namespace A163616

/-- `((1+3*sqrt(2))*(5+sqrt(2))^n+(1-3*sqrt(2))*(5-sqrt(2))^n)/2` -/
def P18288982715218835565.Spec : Prop :=
  ∀ n, P18288982715218835565.a n = (A163616 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P18288982715218835565.correct : P18288982715218835565.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163616, Nat.add_sub_cancel, A163616.P18288982715218835565.a, A163616.P11647714253586319673.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163616, Nat.add_sub_cancel, A163616.P18288982715218835565.a, A163616.P11647714253586319673.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163616

/-! ## A163616.P4847606996563354187

`A081182(n)+A081182(n+1)`
-/

namespace A163616.P4847606996563354187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081182 n + A081182 (n + 1)

end

end A163616.P4847606996563354187

namespace A163616

/-- `A081182(n)+A081182(n+1)` -/
def P4847606996563354187.Spec : Prop :=
  ∀ n, P4847606996563354187.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4847606996563354187.correct : P4847606996563354187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P4847606996563354187.a, A163616.P11647714253586319673.a] [A081182, A081182.P1222866382750923493.a]

end A163616

/-! ## A163616.P3768220215626813369

`∑{#}[n, C(n, #)*A163615(#)]`
-/

namespace A163616.P3768220215626813369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163615 k

end

end A163616.P3768220215626813369

namespace A163616

/-- `∑{#}[n, C(n, #)*A163615(#)]` -/
def P3768220215626813369.Spec : Prop :=
  ∀ n, P3768220215626813369.a n = A163616 n

end A163616

/-! ## A163616.P15566763313901605743

`A081182(n)+∑[A163349(n)]`
-/

namespace A163616.P15566763313901605743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163349 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081182 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163616.P15566763313901605743

namespace A163616

/-- `A081182(n)+∑[A163349(n)]` -/
def P15566763313901605743.Spec : Prop :=
  ∀ n, P15566763313901605743.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15566763313901605743.correct : P15566763313901605743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P15566763313901605743.f1, A163616.P15566763313901605743.a, A163616.P11647714253586319673.a] [A081182, A081182.P1222866382750923493.a, A163349, A163349.P16910989090411848669.a]

end A163616

/-! ## A163616.P13557178385699689153

`A164301(n)-2*A081182(n)`
-/

namespace A163616.P13557178385699689153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164301 n - 2 * A081182 n

end

end A163616.P13557178385699689153

namespace A163616

/-- `A164301(n)-2*A081182(n)` -/
def P13557178385699689153.Spec : Prop :=
  ∀ n, P13557178385699689153.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13557178385699689153.correct : P13557178385699689153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P13557178385699689153.a, A163616.P11647714253586319673.a] [A081182, A081182.P1222866382750923493.a, A164301, A164301.P14528475033559917562.a]

end A163616

/-! ## A163616.P4917362726979060436

`2*A163349(n)-A163346(n)`
-/

namespace A163616.P4917362726979060436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163349 n - A163346 n

end

end A163616.P4917362726979060436

namespace A163616

/-- `2*A163349(n)-A163346(n)` -/
def P4917362726979060436.Spec : Prop :=
  ∀ n, P4917362726979060436.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4917362726979060436.correct : P4917362726979060436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P4917362726979060436.a, A163616.P11647714253586319673.a] [A163346, A163346.P6694761611504199943.a, A163349, A163349.P16910989090411848669.a]

end A163616

/-! ## A163616.P13162430025941966945

`Δ[2*A081182(n)]-A163346(n)`
-/

namespace A163616.P13162430025941966945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081182 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A163346 n

end

end A163616.P13162430025941966945

namespace A163616

/-- `Δ[2*A081182(n)]-A163346(n)` -/
def P13162430025941966945.Spec : Prop :=
  ∀ n, P13162430025941966945.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13162430025941966945.correct : P13162430025941966945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P13162430025941966945.f1, A163616.P13162430025941966945.a, A163616.P11647714253586319673.a] [A081182, A081182.P1222866382750923493.a, A163346, A163346.P6694761611504199943.a]

end A163616

/-! ## A163616.P1428803788869032817

`Δ[A164031(n)]%A163605(n)`
-/

namespace A163616.P1428803788869032817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164031 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A163605 n)

end

end A163616.P1428803788869032817

namespace A163616

/-- `Δ[A164031(n)]%A163605(n)` -/
def P1428803788869032817.Spec : Prop :=
  ∀ n, P1428803788869032817.a n = A163616 n

end A163616

/-! ## A163616.P7248159409227195162

`Δ[A163349(n)]-A163346(n+1)`
-/

namespace A163616.P7248159409227195162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163349 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A163346 (n + 1)

end

end A163616.P7248159409227195162

namespace A163616

/-- `Δ[A163349(n)]-A163346(n+1)` -/
def P7248159409227195162.Spec : Prop :=
  ∀ n, P7248159409227195162.a n = A163616 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7248159409227195162.correct : P7248159409227195162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163616] [A163616.P7248159409227195162.f1, A163616.P7248159409227195162.a, A163616.P11647714253586319673.a] [A163346, A163346.P6694761611504199943.a, A163349, A163349.P16910989090411848669.a]

end A163616

/-!
# A163617: a(2*n) = 2*a(n), a(2*n + 1) = 2*a(n) + 2 + (-1)^n, for all n in Z.

The programs for A163617, the canonical program `A163617.P8671397257308361300` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163617 has offset 0).

The definition of A163617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163617.P8671397257308361300

`or(2*n, n)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163617

/-- `or(2*n, n)` -/
def P8671397257308361300.Spec : Prop :=
  ∀ n, (P8671397257308361300.a n : ℤ) = A163617 n

theorem P8671397257308361300.correct : P8671397257308361300.Spec := by
  intro n
  simp only [A163617]

end A163617

/-! ## A163617.P17677404556924387490

`A003188(n)+(6*n+1-(-1)^n)/4`
-/

namespace A163617.P17677404556924387490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003188 n : ℚ) + ((6 * n + 1 : ℤ) - (-1) ^ n : ℚ) / 4

end

end A163617.P17677404556924387490

namespace A163617

/-- `A003188(n)+(6*n+1-(-1)^n)/4` -/
def P17677404556924387490.Spec : Prop :=
  ∀ n, P17677404556924387490.a n = (A163617 n : ℚ)

end A163617

/-! ## A163617.P8285718805470500772

`and(or(n, n+n), -1)`
-/

namespace A163617.P8285718805470500772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Nat.lor n (n + n) : ℤ) (-1)

end

end A163617.P8285718805470500772

namespace A163617

/-- `and(or(n, n+n), -1)` -/
def P8285718805470500772.Spec : Prop :=
  ∀ n, P8285718805470500772.a n = A163617 n

end A163617

/-! ## A163617.P6581460035785237426

`and(2*n, -n)+n`
-/

namespace A163617.P6581460035785237426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) (-(n : ℤ)) + (n : ℤ)

end

end A163617.P6581460035785237426

namespace A163617

/-- `and(2*n, -n)+n` -/
def P6581460035785237426.Spec : Prop :=
  ∀ n, P6581460035785237426.a n = A163617 n

end A163617

/-! ## A163617.P4492129316341418714

`xor(n, and(2*n, -n))`
-/

namespace A163617.P4492129316341418714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (Int.land (2 * n : ℤ) (-(n : ℤ)))

end

end A163617.P4492129316341418714

namespace A163617

/-- `xor(n, and(2*n, -n))` -/
def P4492129316341418714.Spec : Prop :=
  ∀ n, P4492129316341418714.a n = A163617 n

end A163617

/-! ## A163617.P10873079579871924516

`abs(or(Δ[n²]-1, n))`
-/

namespace A163617.P10873079579871924516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1) (n : ℤ)|

end

end A163617.P10873079579871924516

namespace A163617

/-- `abs(or(Δ[n²]-1, n))` -/
def P10873079579871924516.Spec : Prop :=
  ∀ n, P10873079579871924516.a n = A163617 n

end A163617

/-! ## A163617.P6647504685265146153

`-and(-n, Δ[-n²])`
-/

namespace A163617.P6647504685265146153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.land (-(n : ℤ)) (f1 (n + 1) - f1 n)

end

end A163617.P6647504685265146153

namespace A163617

/-- `-and(-n, Δ[-n²])` -/
def P6647504685265146153.Spec : Prop :=
  ∀ n, P6647504685265146153.a n = A163617 n

end A163617

/-! ## A163617.P5911062313130906353

`or(n-1, n+n)+1`
-/

namespace A163617.P5911062313130906353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - 1) (n + n : ℤ) + 1

end

end A163617.P5911062313130906353

namespace A163617

/-- `or(n-1, n+n)+1` -/
def P5911062313130906353.Spec : Prop :=
  ∀ n, P5911062313130906353.a n = A163617 n

end A163617

/-! ## A163617.P16237394060240848986

`3*n-and(n, 2*n)`
-/

namespace A163617.P16237394060240848986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - (Nat.land n (2 * n) : ℤ)

end

end A163617.P16237394060240848986

namespace A163617

/-- `3*n-and(n, 2*n)` -/
def P16237394060240848986.Spec : Prop :=
  ∀ n, P16237394060240848986.a n = A163617 n

end A163617

/-! ## A163617.P428482988139955651

`n-1-or(n, Δ[-n²])`
-/

namespace A163617.P428482988139955651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - Int.lor (n : ℤ) (f1 (n + 1) - f1 n)

end

end A163617.P428482988139955651

namespace A163617

/-- `n-1-or(n, Δ[-n²])` -/
def P428482988139955651.Spec : Prop :=
  ∀ n, P428482988139955651.a n = A163617 n

end A163617

/-! ## A163617.P7756262397840359114

`xor(2*n, and(n, 2*n))+n`
-/

namespace A163617.P7756262397840359114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (Nat.land n (2 * n)) + n

end

end A163617.P7756262397840359114

namespace A163617

/-- `xor(2*n, and(n, 2*n))+n` -/
def P7756262397840359114.Spec : Prop :=
  ∀ n, (P7756262397840359114.a n : ℤ) = A163617 n

end A163617

/-! ## A163617.P12269474726398250292

`A213064(n)+n`
-/

namespace A163617.P12269474726398250292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213064 n + (n : ℤ)

end

end A163617.P12269474726398250292

namespace A163617

/-- `A213064(n)+n` -/
def P12269474726398250292.Spec : Prop :=
  ∀ n, P12269474726398250292.a n = A163617 n

end A163617

/-! ## A163617.P2896164651284921340

`A229763(n)+2*n`
-/

namespace A163617.P2896164651284921340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229763 n + (2 * n : ℤ)

end

end A163617.P2896164651284921340

namespace A163617

/-- `A229763(n)+2*n` -/
def P2896164651284921340.Spec : Prop :=
  ∀ n, P2896164651284921340.a n = A163617 n

end A163617

/-! ## A163617.P11963539184352407900

`2*A292272(n)+n`
-/

namespace A163617.P11963539184352407900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A292272 n + (n : ℤ)

end

end A163617.P11963539184352407900

namespace A163617

/-- `2*A292272(n)+n` -/
def P11963539184352407900.Spec : Prop :=
  ∀ n, P11963539184352407900.a n = A163617 n

end A163617

/-! ## A163617.P8751225241723880960

`3*n-A213370(n)`
-/

namespace A163617.P8751225241723880960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - A213370 n

end

end A163617.P8751225241723880960

namespace A163617

/-- `3*n-A213370(n)` -/
def P8751225241723880960.Spec : Prop :=
  ∀ n, P8751225241723880960.a n = A163617 n

end A163617

/-! ## A163617.P11156456600471686804

`xor(n, A269160(n))/2`
-/

namespace A163617.P11156456600471686804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (n : ℤ) (A269160 n) : ℚ) / 2

end

end A163617.P11156456600471686804

namespace A163617

/-- `xor(n, A269160(n))/2` -/
def P11156456600471686804.Spec : Prop :=
  ∀ n, P11156456600471686804.a n = (A163617 n : ℚ)

end A163617

/-! ## A163617.P2630954943428175391

`(3*n+A003188(2*n))/2`
-/

namespace A163617.P2630954943428175391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n : ℤ) + A003188 (2 * n) : ℚ) / 2

end

end A163617.P2630954943428175391

namespace A163617

/-- `(3*n+A003188(2*n))/2` -/
def P2630954943428175391.Spec : Prop :=
  ∀ n, P2630954943428175391.a n = (A163617 n : ℚ)

end A163617

/-! ## A163617.P17500756791394089975

`A007494(n)+A003188(n)`
-/

namespace A163617.P17500756791394089975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n + A003188 n

end

end A163617.P17500756791394089975

namespace A163617

/-- `A007494(n)+A003188(n)` -/
def P17500756791394089975.Spec : Prop :=
  ∀ n, P17500756791394089975.a n = A163617 n

end A163617

/-! ## A163617.P7651444651191620240

`A213370(n)+A048724(n)`
-/

namespace A163617.P7651444651191620240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213370 n + A048724 n

end

end A163617.P7651444651191620240

namespace A163617

/-- `A213370(n)+A048724(n)` -/
def P7651444651191620240.Spec : Prop :=
  ∀ n, P7651444651191620240.a n = A163617 n

end A163617

/-! ## A163617.P5852303237607268000

`xor(A005843(n), A229763(n))`
-/

namespace A163617.P5852303237607268000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005843 n) (A229763 n)

end

end A163617.P5852303237607268000

namespace A163617

/-- `xor(A005843(n), A229763(n))` -/
def P5852303237607268000.Spec : Prop :=
  ∀ n, P5852303237607268000.a n = A163617 n

end A163617

/-!
# A163618: a(2*n) = 2 * a(n). a(2*n - 1) = 2 * a(n) - 2 - (-1)^n, for all n in Z.

The programs for A163618, the canonical program `A163618.P11430297045745956195` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163618 has offset 0).

The definition of A163618 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163618.P11430297045745956195

`and(2*n-1, n)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163618

/-- `and(2*n-1, n)` -/
def P11430297045745956195.Spec : Prop :=
  ∀ n, P11430297045745956195.a n = A163618 n

theorem P11430297045745956195.correct : P11430297045745956195.Spec := by
  intro n
  simp only [A163618]

end A163618

/-! ## A163618.P6988841280832205987

`xor(n, and(n, -(2*n)))`
-/

namespace A163618.P6988841280832205987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (Int.land (n : ℤ) (-(2 * n : ℤ)))

end

end A163618.P6988841280832205987

namespace A163618

/-- `xor(n, and(n, -(2*n)))` -/
def P6988841280832205987.Spec : Prop :=
  ∀ n, P6988841280832205987.a n = A163618 n

end A163618

/-! ## A163618.P12466880618179259309

`n-and(n, 1-Δ[n²])`
-/

namespace A163618.P12466880618179259309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.land (n : ℤ) (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A163618.P12466880618179259309

namespace A163618

/-- `n-and(n, 1-Δ[n²])` -/
def P12466880618179259309.Spec : Prop :=
  ∀ n, P12466880618179259309.a n = A163618 n

end A163618

/-! ## A163618.P7109930051538864937

`or(-(2*n), n)+2*n`
-/

namespace A163618.P7109930051538864937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-(2 * n : ℤ)) (n : ℤ) + (2 * n : ℤ)

end

end A163618.P7109930051538864937

namespace A163618

/-- `or(-(2*n), n)+2*n` -/
def P7109930051538864937.Spec : Prop :=
  ∀ n, P7109930051538864937.a n = A163618 n

end A163618

/-! ## A163618.P9311909459948078921

`-or(-n, and(n, -(2*n)))`
-/

namespace A163618.P9311909459948078921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-(n : ℤ)) (Int.land (n : ℤ) (-(2 * n : ℤ)))

end

end A163618.P9311909459948078921

namespace A163618

/-- `-or(-n, and(n, -(2*n)))` -/
def P9311909459948078921.Spec : Prop :=
  ∀ n, P9311909459948078921.a n = A163618 n

end A163618

/-! ## A163618.P13547833432657734760

`and(n-1+n, n-1)+1`
-/

namespace A163618.P13547833432657734760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1 + (n : ℤ)) ((n : ℤ) - 1) + 1

end

end A163618.P13547833432657734760

namespace A163618

/-- `and(n-1+n, n-1)+1` -/
def P13547833432657734760.Spec : Prop :=
  ∀ n, P13547833432657734760.a n = A163618 n

end A163618

/-! ## A163618.P107771026353003124

`2*n-abs(or(n, -(2*n)))`
-/

namespace A163618.P107771026353003124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - |Int.lor (n : ℤ) (-(2 * n : ℤ))|

end

end A163618.P107771026353003124

namespace A163618

/-- `2*n-abs(or(n, -(2*n)))` -/
def P107771026353003124.Spec : Prop :=
  ∀ n, P107771026353003124.a n = A163618 n

end A163618

/-! ## A163618.P14281391930848967018

`-or(n-2*n, -(2*n))`
-/

namespace A163618.P14281391930848967018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor ((n : ℤ) - (2 * n : ℤ)) (-(2 * n : ℤ))

end

end A163618.P14281391930848967018

namespace A163618

/-- `-or(n-2*n, -(2*n))` -/
def P14281391930848967018.Spec : Prop :=
  ∀ n, P14281391930848967018.a n = A163618 n

end A163618

/-! ## A163618.P8160751639574439519

`xor(-(2*n), or(n, -(2*n)))`
-/

namespace A163618.P8160751639574439519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 * n : ℤ)) (Int.lor (n : ℤ) (-(2 * n : ℤ)))

end

end A163618.P8160751639574439519

namespace A163618

/-- `xor(-(2*n), or(n, -(2*n)))` -/
def P8160751639574439519.Spec : Prop :=
  ∀ n, P8160751639574439519.a n = A163618 n

end A163618

/-! ## A163618.P12362721198916735716

`and(n, comp[2*(n+1)])*A057427(n)`
-/

namespace A163618.P12362721198916735716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℤ) * A057427 n

end

end A163618.P12362721198916735716

namespace A163618

/-- `and(n, comp[2*(n+1)])*A057427(n)` -/
def P12362721198916735716.Spec : Prop :=
  ∀ n, P12362721198916735716.a n = A163618 n

end A163618

/-! ## A163618.P10609380397751869967

`and(n, runs[ceil(sqrt(n))])`
-/

namespace A163618.P10609380397751869967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (n : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A163618.P10609380397751869967

namespace A163618

/-- `and(n, runs[ceil(sqrt(n))])` -/
def P10609380397751869967.Spec : Prop :=
  ∀ n, (P10609380397751869967.a n : ℤ) = A163618 n

end A163618

/-! ## A163618.P15144547033132139

`A080099(2*n²)`
-/

namespace A163618.P15144547033132139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080099 (2 * n ^ 2)

end

end A163618.P15144547033132139

namespace A163618

/-- `A080099(2*n²)` -/
def P15144547033132139.Spec : Prop :=
  ∀ n, P15144547033132139.a n = A163618 n

end A163618

/-!
# A163619: Let q(p) be the smallest prime greater than the prime p. A positive integer n is included in this sequence if n+1 is divisible by q(p) for each prime p dividing n.

The programs for A163619, there is no canonical definition to state claims against.
-/

/-! ## A163619.P13747476596954663989

`eq[n+1, A163620(A233583(n+1))]`
-/

namespace A163619.P13747476596954663989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163620 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163619.P13747476596954663989

/-! ## A163619.P16974766989584776616

`record[A250120(n)+A036867(A352844(n+3)+1)]`
-/

namespace A163619.P16974766989584776616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 n + A036867 (A352844 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163619.P16974766989584776616

/-!
# A163621: Square array read by antidiagonals: Write n and m in binary with n on the left. Concatenate. a(n,m) is the decimal equivalent of the result.

The programs for A163621, there is no canonical definition to state claims against.
-/

/-! ## A163621.P17991834262852261213

`A085207(lt[1, T(n-1,k)+T(n-1,k-1)])` with `a(0)=1`
-/

namespace A163621.P17991834262852261213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085207 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A163621.P17991834262852261213

/-! ## A163621.P14381798785141933821

`A175930(A204985(n+1))`
-/

namespace A163621.P14381798785141933821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175930 (A204985 (n + 1)).toNat

end

end A163621.P14381798785141933821

/-! ## A163621.P15346980227207451077

`A357134(A018900(n+1))`
-/

namespace A163621.P15346980227207451077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357134 (A018900 (n + 1)).toNat

end

end A163621.P15346980227207451077

/-!
# A163622: Composite numbers such that the sum of its smallest digit and the largest digit is a prime.

The programs for A163622, there is no canonical definition to state claims against.
-/

/-! ## A163622.P959149503605340338

`A141642(n+1)+A121373(A016838(n))`
-/

namespace A163622.P959149503605340338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141642 (n + 1) + A121373 (A016838 n).toNat

end

end A163622.P959149503605340338

/-!
# A163623: Primes of the form 120*k + 1.

The programs for A163623, the canonical program `A163623.P14271077986675833918` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163623 has offset 1).

The definition of A163623 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4986 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163623.P8108241866948825662

`∩[A030430(n+1), A139502(n+1)]`
-/

namespace A163623.P8108241866948825662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139502 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P8108241866948825662

namespace A163623

/-- `∩[A030430(n+1), A139502(n+1)]` -/
def P8108241866948825662.Spec : Prop :=
  ∀ n, (P8108241866948825662.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P5055039960404636177

`∩[A088955(n+1), A139502(n+1)]`
-/

namespace A163623.P5055039960404636177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139502 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P5055039960404636177

namespace A163623

/-- `∩[A088955(n+1), A139502(n+1)]` -/
def P5055039960404636177.Spec : Prop :=
  ∀ n, (P5055039960404636177.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P7185757950016539226

`∩[A088955(n+1), A142183(n+1)]`
-/

namespace A163623.P7185757950016539226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P7185757950016539226

namespace A163623

/-- `∩[A088955(n+1), A142183(n+1)]` -/
def P7185757950016539226.Spec : Prop :=
  ∀ n, (P7185757950016539226.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P14271077986675833918

`∩[A139502(n+1), A142183(n+1)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163623

/-- `∩[A139502(n+1), A142183(n+1)]` -/
def P14271077986675833918.Spec : Prop :=
  ∀ n, (P14271077986675833918.a n : ℤ) = A163623 (n + 1)

theorem P14271077986675833918.correct : P14271077986675833918.Spec := by
  intro n
  simp only [A163623, Nat.add_sub_cancel]

end A163623

/-! ## A163623.P5152825690129265871

`∩[A088955(n+1), A107145(n+1)]`
-/

namespace A163623.P5152825690129265871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P5152825690129265871

namespace A163623

/-- `∩[A088955(n+1), A107145(n+1)]` -/
def P5152825690129265871.Spec : Prop :=
  ∀ n, (P5152825690129265871.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P16467895998231254284

`∩[A033220(n+1), A088955(n+1)]`
-/

namespace A163623.P16467895998231254284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P16467895998231254284

namespace A163623

/-- `∩[A033220(n+1), A088955(n+1)]` -/
def P16467895998231254284.Spec : Prop :=
  ∀ n, (P16467895998231254284.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P10740363093844915376

`∩[A030430(n+1), A107008(n+1)]`
-/

namespace A163623.P10740363093844915376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P10740363093844915376

namespace A163623

/-- `∩[A030430(n+1), A107008(n+1)]` -/
def P10740363093844915376.Spec : Prop :=
  ∀ n, (P10740363093844915376.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P7334931689370723193

`∩[A033220(n+1), A142183(n+1)]`
-/

namespace A163623.P7334931689370723193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P7334931689370723193

namespace A163623

/-- `∩[A033220(n+1), A142183(n+1)]` -/
def P7334931689370723193.Spec : Prop :=
  ∀ n, (P7334931689370723193.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P12250838165993310131

`∩[A088955(n+1), A107008(n+1)]`
-/

namespace A163623.P12250838165993310131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P12250838165993310131

namespace A163623

/-- `∩[A088955(n+1), A107008(n+1)]` -/
def P12250838165993310131.Spec : Prop :=
  ∀ n, (P12250838165993310131.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P11096692714234926723

`∩[A107008(n+1), A142183(n+1)]`
-/

namespace A163623.P11096692714234926723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P11096692714234926723

namespace A163623

/-- `∩[A107008(n+1), A142183(n+1)]` -/
def P11096692714234926723.Spec : Prop :=
  ∀ n, (P11096692714234926723.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P6381333386833311806

`∩[A107152(n+1), A142183(n+1)]`
-/

namespace A163623.P6381333386833311806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P6381333386833311806

namespace A163623

/-- `∩[A107152(n+1), A142183(n+1)]` -/
def P6381333386833311806.Spec : Prop :=
  ∀ n, (P6381333386833311806.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P5208278849632898107

`∩[A033220(n+1), A141881(n+1)]`
-/

namespace A163623.P5208278849632898107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P5208278849632898107

namespace A163623

/-- `∩[A033220(n+1), A141881(n+1)]` -/
def P5208278849632898107.Spec : Prop :=
  ∀ n, (P5208278849632898107.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P1653642440679915432

`∩[A107008(n+1), A141881(n+1)]`
-/

namespace A163623.P1653642440679915432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P1653642440679915432

namespace A163623

/-- `∩[A107008(n+1), A141881(n+1)]` -/
def P1653642440679915432.Spec : Prop :=
  ∀ n, (P1653642440679915432.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P7939832744674316112

`∩[A139502(n+1), A141881(n+1)]`
-/

namespace A163623.P7939832744674316112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139502 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141881 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P7939832744674316112

namespace A163623

/-- `∩[A139502(n+1), A141881(n+1)]` -/
def P7939832744674316112.Spec : Prop :=
  ∀ n, (P7939832744674316112.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P7418711344500762639

`∩[A107008(n+1), A132230(n+1)]`
-/

namespace A163623.P7418711344500762639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P7418711344500762639

namespace A163623

/-- `∩[A107008(n+1), A132230(n+1)]` -/
def P7418711344500762639.Spec : Prop :=
  ∀ n, (P7418711344500762639.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P6312283758649629915

`∩[A107145(n+1), A132230(n+1)]`
-/

namespace A163623.P6312283758649629915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P6312283758649629915

namespace A163623

/-- `∩[A107145(n+1), A132230(n+1)]` -/
def P6312283758649629915.Spec : Prop :=
  ∀ n, (P6312283758649629915.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P3244976770832573914

`∩[A132230(n+1), A139502(n+1)]`
-/

namespace A163623.P3244976770832573914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139502 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P3244976770832573914

namespace A163623

/-- `∩[A132230(n+1), A139502(n+1)]` -/
def P3244976770832573914.Spec : Prop :=
  ∀ n, (P3244976770832573914.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P11973963501380775932

`∩[A132230(n+1), A142183(n+1)]`
-/

namespace A163623.P11973963501380775932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142183 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P11973963501380775932

namespace A163623

/-- `∩[A132230(n+1), A142183(n+1)]` -/
def P11973963501380775932.Spec : Prop :=
  ∀ n, (P11973963501380775932.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P12102665613437548383

`p?[10*12*n+1]`
-/

namespace A163623.P12102665613437548383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (12 * n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A163623.P12102665613437548383

namespace A163623

/-- `p?[10*12*n+1]` -/
def P12102665613437548383.Spec : Prop :=
  ∀ n, (P12102665613437548383.a n : ℤ) = A163623 (n + 1)

end A163623

/-! ## A163623.P5442270739266173336

`∩[A088955(n+1), A332227(n+1)]`
-/

namespace A163623.P5442270739266173336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163623.P5442270739266173336

namespace A163623

/-- `∩[A088955(n+1), A332227(n+1)]` -/
def P5442270739266173336.Spec : Prop :=
  ∀ n, (P5442270739266173336.a n : ℤ) = A163623 (n + 1)

end A163623

/-!
# A163624: Numbers k such that 120*k+1 is prime.

The programs for A163624, the canonical program `A163624.P2636095778930404415` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163624 has offset 1).

The definition of A163624 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163623, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163624.P2636095778930404415

`(A163623(n+1)-1)/120`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A163624

/-- `(A163623(n+1)-1)/120` -/
def P2636095778930404415.Spec : Prop :=
  ∀ n, P2636095778930404415.a n = (A163624 (n + 1) : ℚ)

end A163624

/-! ## A163624.P13976439161774107437

`eq[1, A237053(6*10*n)]`
-/

namespace A163624.P13976439161774107437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 (6 * (10 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P13976439161774107437

namespace A163624

/-- `eq[1, A237053(6*10*n)]` -/
def P13976439161774107437.Spec : Prop :=
  ∀ n, (P13976439161774107437.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P13311902201330853758

`eq[1, A091088(12*n)]`
-/

namespace A163624.P13311902201330853758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 (12 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P13311902201330853758

namespace A163624

/-- `eq[1, A091088(12*n)]` -/
def P13311902201330853758.Spec : Prop :=
  ∀ n, (P13311902201330853758.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P14077284811980335360

`eq[1, A101264(6*10*n)]`
-/

namespace A163624.P14077284811980335360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (6 * (10 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P14077284811980335360

namespace A163624

/-- `eq[1, A101264(6*10*n)]` -/
def P14077284811980335360.Spec : Prop :=
  ∀ n, (P14077284811980335360.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P18444697027083579964

`eq[1, A001222(10*12*n+1)]`
-/

namespace A163624.P18444697027083579964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 * (12 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P18444697027083579964

namespace A163624

/-- `eq[1, A001222(10*12*n+1)]` -/
def P18444697027083579964.Spec : Prop :=
  ∀ n, (P18444697027083579964.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P16539279777122762249

`eq[1, A010051(10*12*n+1)]`
-/

namespace A163624.P16539279777122762249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (10 * (12 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P16539279777122762249

namespace A163624

/-- `eq[1, A010051(10*12*n+1)]` -/
def P16539279777122762249.Spec : Prop :=
  ∀ n, (P16539279777122762249.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P11865279132671145692

`eq[2, A000005(10*12*n+1)]`
-/

namespace A163624.P11865279132671145692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * (12 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P11865279132671145692

namespace A163624

/-- `eq[2, A000005(10*12*n+1)]` -/
def P11865279132671145692.Spec : Prop :=
  ∀ n, (P11865279132671145692.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P16597094614991407034

`eq[2, A071364(10*12*n+1)]`
-/

namespace A163624.P16597094614991407034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (10 * (12 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P16597094614991407034

namespace A163624

/-- `eq[2, A071364(10*12*n+1)]` -/
def P16597094614991407034.Spec : Prop :=
  ∀ n, (P16597094614991407034.a n : ℤ) = A163624 (n + 1)

end A163624

/-! ## A163624.P1185640765375040742

`eq[1, A068695(2*A008458(n))]`
-/

namespace A163624.P1185640765375040742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (2 * A008458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163624.P1185640765375040742

namespace A163624

/-- `eq[1, A068695(2*A008458(n))]` -/
def P1185640765375040742.Spec : Prop :=
  ∀ n, (P1185640765375040742.a n : ℤ) = A163624 (n + 1)

end A163624

/-!
# A163625: Numbers k such that 120*k + 1 is a term in A163573.

The programs for A163625, there is no canonical definition to state claims against.
-/

/-! ## A163625.P5334756273998349238

`(A163573(n+1)-1)/120`
-/

namespace A163625.P5334756273998349238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163573 (n + 1) - 1 : ℚ) / 120

end

end A163625.P5334756273998349238

/-! ## A163625.P1503126256444156259

`floor(A278585(n+1)/60)/2`
-/

namespace A163625.P1503126256444156259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A278585 (n + 1) : ℚ) / 60⌋ : ℚ) / 2

end

end A163625.P1503126256444156259

/-! ## A163625.P8976507034855664368

`round(A278585(1+n)/60)/2`
-/

namespace A163625.P8976507034855664368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((A278585 (1 + n) : ℚ) / 60) : ℚ) / 2

end

end A163625.P8976507034855664368

/-! ## A163625.P1178173397472496172

`A000027(A278585(n+1)/60)/2`
-/

namespace A163625.P1178173397472496172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (SequenceMachineLib.roundAway ((A278585 (n + 1) : ℚ) / 60)).toNat : ℚ) / 2

end

end A163625.P1178173397472496172

/-! ## A163625.P14805398255806710570

`A273943(A278585(n+1)/60)`
-/

namespace A163625.P14805398255806710570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (SequenceMachineLib.roundAway ((A278585 (n + 1) : ℚ) / 60)).toNat

end

end A163625.P14805398255806710570

/-! ## A163625.P2188121804019106978

`A014682(A278585(n+1)/60)`
-/

namespace A163625.P2188121804019106978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (SequenceMachineLib.roundAway ((A278585 (n + 1) : ℚ) / 60)).toNat

end

end A163625.P2188121804019106978

/-! ## A163625.P6677084778792313713

`A319702(A278585(n+1)/60-3)`
-/

namespace A163625.P6677084778792313713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (SequenceMachineLib.roundAway ((A278585 (n + 1) : ℚ) / 60 - 3)).toNat

end

end A163625.P6677084778792313713

/-! ## A163625.P2571435547330335135

`A328399(A278585(n+1)/60)-1`
-/

namespace A163625.P2571435547330335135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (SequenceMachineLib.roundAway ((A278585 (n + 1) : ℚ) / 60)).toNat - 1

end

end A163625.P2571435547330335135

/-!
# A163626: Triangle read by rows: The n-th derivative of the logistic function written in terms of y, where y = 1/(1 + exp(-x)).

The programs for A163626, the canonical program `A163626.P16610906381081669887` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163626 has offset 0).

The definition of A163626 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163626.P16610906381081669887

`(col(n)+1)*T(n-1,k)-col(n)*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163626

/-- `(col(n)+1)*T(n-1,k)-col(n)*T(n-1,k-1)` -/
def P16610906381081669887.Spec : Prop :=
  ∀ n, P16610906381081669887.a n = A163626 n

theorem P16610906381081669887.correct : P16610906381081669887.Spec := by
  intro n
  simp only [A163626]

end A163626

/-! ## A163626.P4192007010104577410

`-Δ[(T(n-1,k)-T(n-1,k-1))*col(n)]` with `a(0)=1`
-/

namespace A163626.P4192007010104577410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n) * (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A163626.P4192007010104577410

namespace A163626

/-- `-Δ[(T(n-1,k)-T(n-1,k-1))*col(n)]` -/
def P4192007010104577410.Spec : Prop :=
  ∀ n, P4192007010104577410.a n = A163626 n

end A163626

/-! ## A163626.P8274243374714627082

`T(n-1,k)+(T(n-1,k)-T(n-1,k-1))*col(n)` with `a(0)=1`
-/

namespace A163626.P8274243374714627082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A163626.P8274243374714627082

namespace A163626

/-- `T(n-1,k)+(T(n-1,k)-T(n-1,k-1))*col(n)` -/
def P8274243374714627082.Spec : Prop :=
  ∀ n, P8274243374714627082.a n = A163626 n

end A163626

/-! ## A163626.P17384051642543511946

`T(n-1,k)-col(n)*(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A163626.P17384051642543511946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (SequenceMachineLib.triCol n : ℤ) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A163626.P17384051642543511946

namespace A163626

/-- `T(n-1,k)-col(n)*(T(n-1,k-1)-T(n-1,k))` -/
def P17384051642543511946.Spec : Prop :=
  ∀ n, P17384051642543511946.a n = A163626 n

end A163626

/-! ## A163626.P9689941947018323380

`A080417(n+1)*A233543(n)`
-/

namespace A163626.P9689941947018323380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080417 (n + 1) * A233543 n

end

end A163626.P9689941947018323380

namespace A163626

/-- `A080417(n+1)*A233543(n)` -/
def P9689941947018323380.Spec : Prop :=
  ∀ n, P9689941947018323380.a n = A163626 n

end A163626

/-! ## A163626.P5281926584800536309

`A002262(n)!*A080417(n+1)`
-/

namespace A163626.P5281926584800536309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002262 n).toNat : ℤ) * A080417 (n + 1)

end

end A163626.P5281926584800536309

namespace A163626

/-- `A002262(n)!*A080417(n+1)` -/
def P5281926584800536309.Spec : Prop :=
  ∀ n, P5281926584800536309.a n = A163626 n

end A163626

/-! ## A163626.P2556703590853406432

`A028246(n+1)*A057077(∪[2*n, n²])`
-/

namespace A163626.P2556703590853406432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) * A057077 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n)

end

end A163626.P2556703590853406432

namespace A163626

/-- `A028246(n+1)*A057077(∪[2*n, n²])` -/
def P2556703590853406432.Spec : Prop :=
  ∀ n, P2556703590853406432.a n = A163626 n

end A163626

/-! ## A163626.P5323779739654281310

`A008683(4-3*(-1)^col(n))*A028246(n+1)`
-/

namespace A163626.P5323779739654281310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (4 - 3 * (-1) ^ SequenceMachineLib.triCol n).toNat * A028246 (n + 1)

end

end A163626.P5323779739654281310

namespace A163626

/-- `A008683(4-3*(-1)^col(n))*A028246(n+1)` -/
def P5323779739654281310.Spec : Prop :=
  ∀ n, P5323779739654281310.a n = A163626 n

end A163626

/-! ## A163626.P12795279301935285809

`A028246(n+1)*A033999(A002262(n))`
-/

namespace A163626.P12795279301935285809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) * A033999 (A002262 n).toNat

end

end A163626.P12795279301935285809

namespace A163626

/-- `A028246(n+1)*A033999(A002262(n))` -/
def P12795279301935285809.Spec : Prop :=
  ∀ n, P12795279301935285809.a n = A163626 n

end A163626

/-! ## A163626.P7096035610129980877

`A008277(n+1)*A133942(A002262(n))`
-/

namespace A163626.P7096035610129980877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A133942 (A002262 n).toNat

end

end A163626.P7096035610129980877

namespace A163626

/-- `A008277(n+1)*A133942(A002262(n))` -/
def P7096035610129980877.Spec : Prop :=
  ∀ n, P7096035610129980877.a n = A163626 n

end A163626

/-! ## A163626.P15545844455976689695

`A028246(n+1)*A033999(A294317(n))`
-/

namespace A163626.P15545844455976689695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) * A033999 (A294317 n).toNat

end

end A163626.P15545844455976689695

namespace A163626

/-- `A028246(n+1)*A033999(A294317(n))` -/
def P15545844455976689695.Spec : Prop :=
  ∀ n, P15545844455976689695.a n = A163626 n

end A163626

/-! ## A163626.P1952840287175594981

`A028246(n+1)*A062157(A002260(n+1))`
-/

namespace A163626.P1952840287175594981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) * A062157 (A002260 (n + 1)).toNat

end

end A163626.P1952840287175594981

namespace A163626

/-- `A028246(n+1)*A062157(A002260(n+1))` -/
def P1952840287175594981.Spec : Prop :=
  ∀ n, P1952840287175594981.a n = A163626 n

end A163626

/-! ## A163626.P16858709890629985095

`A008276(n+1)/A094638(n+1)*A028246(n+1)`
-/

namespace A163626.P16858709890629985095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008276 (n + 1) : ℚ) / (A094638 (n + 1) : ℚ) * (A028246 (n + 1) : ℚ)

end

end A163626.P16858709890629985095

namespace A163626

/-- `A008276(n+1)/A094638(n+1)*A028246(n+1)` -/
def P16858709890629985095.Spec : Prop :=
  ∀ n, P16858709890629985095.a n = (A163626 n : ℚ)

end A163626

/-! ## A163626.P14198003836024863671

`A033999(A002262(n))*A142071(A014132(n+1))`
-/

namespace A163626.P14198003836024863671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A142071 (A014132 (n + 1)).toNat

end

end A163626.P14198003836024863671

namespace A163626

/-- `A033999(A002262(n))*A142071(A014132(n+1))` -/
def P14198003836024863671.Spec : Prop :=
  ∀ n, P14198003836024863671.a n = A163626 n

end A163626

/-! ## A163626.P6841156546234569111

`A028246(n+1)/A075263(n)*A130850(n)`
-/

namespace A163626.P6841156546234569111
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028246 (n + 1) : ℚ) / (A075263 n : ℚ) * (A130850 n : ℚ)

end

end A163626.P6841156546234569111

namespace A163626

/-- `A028246(n+1)/A075263(n)*A130850(n)` -/
def P6841156546234569111.Spec : Prop :=
  ∀ n, P6841156546234569111.a n = (A163626 n : ℚ)

end A163626

/-! ## A163626.P17677800113795140436

`A097807(A061579(n))*A130850(A061579(n))`
-/

namespace A163626.P17677800113795140436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 (A061579 n).toNat * A130850 (A061579 n).toNat

end

end A163626.P17677800113795140436

namespace A163626

/-- `A097807(A061579(n))*A130850(A061579(n))` -/
def P17677800113795140436.Spec : Prop :=
  ∀ n, P17677800113795140436.a n = A163626 n

end A163626

/-! ## A163626.P2654095304305709356

`A028246(n+1)*A075263(n)/A130850(n)`
-/

namespace A163626.P2654095304305709356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028246 (n + 1) * A075263 n : ℚ) / (A130850 n : ℚ)

end

end A163626.P2654095304305709356

namespace A163626

/-- `A028246(n+1)*A075263(n)/A130850(n)` -/
def P2654095304305709356.Spec : Prop :=
  ∀ n, P2654095304305709356.a n = (A163626 n : ℚ)

end A163626

/-! ## A163626.P3849335483475246631

`A028246(n+1)*A165591(A059268(n))`
-/

namespace A163626.P3849335483475246631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028246 (n + 1) * A165591 (A059268 n).toNat

end

end A163626.P3849335483475246631

namespace A163626

/-- `A028246(n+1)*A165591(A059268(n))` -/
def P3849335483475246631.Spec : Prop :=
  ∀ n, P3849335483475246631.a n = A163626 n

end A163626

/-!
# A163627: Numbers k such that 42k + 5 is prime.

The programs for A163627, the canonical program `A163627.P7916223262864117195` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163627 has offset 1).

The definition of A163627 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6558 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163627.P7916223262864117195

`floor(p?[a(n-1)+42]/42)` with `a(0)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163627

/-- `floor(p?[a(n-1)+42]/42)` -/
def P7916223262864117195.Spec : Prop :=
  ∀ n, P7916223262864117195.a n = A163627 (n + 1)

theorem P7916223262864117195.correct : P7916223262864117195.Spec := by
  intro n
  simp only [A163627, Nat.add_sub_cancel]

end A163627

/-! ## A163627.P6190149012751917966

`lt[∏{e}[42*n+5, #+1]+1, 4]`
-/

namespace A163627.P6190149012751917966
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  42 * n + 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A163627.P6190149012751917966

namespace A163627

/-- `lt[∏{e}[42*n+5, #+1]+1, 4]` -/
def P6190149012751917966.Spec : Prop :=
  ∀ n, (P6190149012751917966.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P4000890574859951525

`eq[1, A161996(1+7*n)]`
-/

namespace A163627.P4000890574859951525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161996 (1 + 7 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163627.P4000890574859951525

namespace A163627

/-- `eq[1, A161996(1+7*n)]` -/
def P4000890574859951525.Spec : Prop :=
  ∀ n, (P4000890574859951525.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P18357763137421468603

`eq[1, A010051(42*n+5)]`
-/

namespace A163627.P18357763137421468603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (42 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163627.P18357763137421468603

namespace A163627

/-- `eq[1, A010051(42*n+5)]` -/
def P18357763137421468603.Spec : Prop :=
  ∀ n, (P18357763137421468603.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P17760668742771606282

`eq[2, A000005(42*n+5)]`
-/

namespace A163627.P17760668742771606282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (42 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163627.P17760668742771606282

namespace A163627

/-- `eq[2, A000005(42*n+5)]` -/
def P17760668742771606282.Spec : Prop :=
  ∀ n, (P17760668742771606282.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P16154698001455728139

`lt[A001222(42*n+5), 2]`
-/

namespace A163627.P16154698001455728139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (42 * n + 5)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163627.P16154698001455728139

namespace A163627

/-- `lt[A001222(42*n+5), 2]` -/
def P16154698001455728139.Spec : Prop :=
  ∀ n, (P16154698001455728139.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P11400741779034156071

`eq[1, A075743(2*7*n+1)]`
-/

namespace A163627.P11400741779034156071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 (2 * (7 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163627.P11400741779034156071

namespace A163627

/-- `eq[1, A075743(2*7*n+1)]` -/
def P11400741779034156071.Spec : Prop :=
  ∀ n, (P11400741779034156071.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P2693917806459887695

`lt[(42*n+5)/A020639(42*n+5), 4]`
-/

namespace A163627.P2693917806459887695
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (42 * n + 5 : ℚ) / (A020639 (42 * n + 5) : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A163627.P2693917806459887695

namespace A163627

/-- `lt[(42*n+5)/A020639(42*n+5), 4]` -/
def P2693917806459887695.Spec : Prop :=
  ∀ n, (P2693917806459887695.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P13196034115468569065

`eq[1, A078770(3*7*n+2)]`
-/

namespace A163627.P13196034115468569065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078770 (3 * (7 * n) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163627.P13196034115468569065

namespace A163627

/-- `eq[1, A078770(3*7*n+2)]` -/
def P13196034115468569065.Spec : Prop :=
  ∀ n, (P13196034115468569065.a n : ℤ) = A163627 (n + 1)

end A163627

/-! ## A163627.P17191382640102664795

`lt[A076290(42*n+5), 7]`
-/

namespace A163627.P17191382640102664795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076290 (42 * n + 5)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163627.P17191382640102664795

namespace A163627

/-- `lt[A076290(42*n+5), 7]` -/
def P17191382640102664795.Spec : Prop :=
  ∀ n, (P17191382640102664795.a n : ℤ) = A163627 (n + 1)

end A163627

/-!
# A163628: Integers such that the two adjacent integers are a prime and three times a prime.

The programs for A163628, there is no canonical definition to state claims against.
-/

/-! ## A163628.P11531473701119225015

`eq[4, A077462(A000212(n))]`
-/

namespace A163628.P11531473701119225015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A000212 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163628.P11531473701119225015

/-! ## A163628.P7568132115704767183

`eq[4, A077462(A069905(2*n))]`
-/

namespace A163628.P7568132115704767183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 (A069905 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163628.P7568132115704767183

/-! ## A163628.P11487952461614871410

`eq[2, A001222(A001399(2*n+1))]+2`
-/

namespace A163628.P11487952461614871410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001399 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A163628.P11487952461614871410

/-! ## A163628.P14078887731233374312

`eq[2, A001222(A000212(A233583(n+1)))]`
-/

namespace A163628.P14078887731233374312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000212 (A233583 (n + 1)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163628.P14078887731233374312

/-! ## A163628.P4122395146971377446

`eq[C(3, n%3), A001222(A082562(n))]`
-/

namespace A163628.P4122395146971377446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (n % 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A082562 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163628.P4122395146971377446

/-!
# A163629: Numbers such that the two adjacent integers are a prime and 5 times a prime.

The programs for A163629, there is no canonical definition to state claims against.
-/

/-! ## A163629.P964684451813835072

`eq[A174857(n+2), A284289(A118015(n))]`
-/

namespace A163629.P964684451813835072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174857 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284289 (A118015 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A163629.P964684451813835072

/-!
# A163631: Partial sums of the odd nonprimes, A014076.

The programs for A163631, the canonical program `A163631.P9019184019049540235` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163631 has offset 1).

The definition of A163631 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163631.P5496793352547086386

`∑[comp[∪[2*n, p?[2*n+1]]]]`
-/

namespace A163631.P5496793352547086386
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f5 (SequenceMachineLib.nth (fun j => (f5 j).Prime) n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P5496793352547086386

namespace A163631

/-- `∑[comp[∪[2*n, p?[2*n+1]]]]` -/
def P5496793352547086386.Spec : Prop :=
  ∀ n, (P5496793352547086386.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P878689124795834370

`∑[A014076(1+n)]`
-/

namespace A163631.P878689124795834370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P878689124795834370

namespace A163631

/-- `∑[A014076(1+n)]` -/
def P878689124795834370.Spec : Prop :=
  ∀ n, P878689124795834370.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P118357356724171419

`∑[eq[0, A370482(n)]]`
-/

namespace A163631.P118357356724171419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370482 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P118357356724171419

namespace A163631

/-- `∑[eq[0, A370482(n)]]` -/
def P118357356724171419.Spec : Prop :=
  ∀ n, (P118357356724171419.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P1979868338778569429

`∑[sqrt(A062532(1+n))]`
-/

namespace A163631.P1979868338778569429
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062532 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P1979868338778569429

namespace A163631

/-- `∑[sqrt(A062532(1+n))]` -/
def P1979868338778569429.Spec : Prop :=
  ∀ n, P1979868338778569429.a n = (A163631 (n + 1) : ℝ)

end A163631

/-! ## A163631.P1045019903944529072

`∑[record[A171435(7+n)]]`
-/

namespace A163631.P1045019903944529072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (7 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P1045019903944529072

namespace A163631

/-- `∑[record[A171435(7+n)]]` -/
def P1045019903944529072.Spec : Prop :=
  ∀ n, P1045019903944529072.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P3182891676144647699

`∑[eq[gcd(2, n), A292438(n)]]`
-/

namespace A163631.P3182891676144647699
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P3182891676144647699

namespace A163631

/-- `∑[eq[gcd(2, n), A292438(n)]]` -/
def P3182891676144647699.Spec : Prop :=
  ∀ n, (P3182891676144647699.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P5749295153376820186

`A071904(n)+a(n-1)` with `a(0)=1`
-/

namespace A163631.P5749295153376820186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A071904 n + a (n - 1)

end

end A163631.P5749295153376820186

namespace A163631

/-- `A071904(n)+a(n-1)` -/
def P5749295153376820186.Spec : Prop :=
  ∀ n, P5749295153376820186.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P9019184019049540235

`∑[2*A047845(n+1)+1]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A163631

/-- `∑[2*A047845(n+1)+1]` -/
def P9019184019049540235.Spec : Prop :=
  ∀ n, P9019184019049540235.a n = A163631 (n + 1)

theorem P9019184019049540235.correct : P9019184019049540235.Spec := by
  intro n
  simp only [A163631, Nat.add_sub_cancel]

end A163631

/-! ## A163631.P17486574317835382116

`∑[2*A104275(n+1)-1]`
-/

namespace A163631.P17486574317835382116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104275 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P17486574317835382116

namespace A163631

/-- `∑[2*A104275(n+1)-1]` -/
def P17486574317835382116.Spec : Prop :=
  ∀ n, P17486574317835382116.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P576123462151083952

`∑[2*comp[A005097(n+1)]+1]`
-/

namespace A163631.P576123462151083952
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P576123462151083952

namespace A163631

/-- `∑[2*comp[A005097(n+1)]+1]` -/
def P576123462151083952.Spec : Prop :=
  ∀ n, (P576123462151083952.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P6377857971597941435

`∑[A163506(n+1)/(2*n+1)]`
-/

namespace A163631.P6377857971597941435
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163506 (n + 1) : ℚ) / (2 * n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P6377857971597941435

namespace A163631

/-- `∑[A163506(n+1)/(2*n+1)]` -/
def P6377857971597941435.Spec : Prop :=
  ∀ n, P6377857971597941435.a n = (A163631 (n + 1) : ℚ)

end A163631

/-! ## A163631.P13860840302149287510

`∑[or(1, 2*lt[A010051(2*n+1), 1]+1)]`
-/

namespace A163631.P13860840302149287510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P13860840302149287510

namespace A163631

/-- `∑[or(1, 2*lt[A010051(2*n+1), 1]+1)]` -/
def P13860840302149287510.Spec : Prop :=
  ∀ n, (P13860840302149287510.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P9155480884755211269

`∑[sqrt(record[(2*n+1)^(2%A000005(2*n+1))])]`
-/

namespace A163631.P9155480884755211269
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) ^ (Int.tmod 2 (A000005 (2 * n + 1)) : ℤ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P9155480884755211269

namespace A163631

/-- `∑[sqrt(record[(2*n+1)^(2%A000005(2*n+1))])]` -/
def P9155480884755211269.Spec : Prop :=
  ∀ n, P9155480884755211269.a n = (A163631 (n + 1) : ℝ)

end A163631

/-! ## A163631.P5384502477700435711

`A262044(n+1)-A309355(n+1)`
-/

namespace A163631.P5384502477700435711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262044 (n + 1) - A309355 (n + 1)

end

end A163631.P5384502477700435711

namespace A163631

/-- `A262044(n+1)-A309355(n+1)` -/
def P5384502477700435711.Spec : Prop :=
  ∀ n, P5384502477700435711.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P12024158973135184125

`∑[A071904(n+1)]+1-A071904(n+1)`
-/

namespace A163631.P12024158973135184125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A071904 (n + 1))

end

end A163631.P12024158973135184125

namespace A163631

/-- `∑[A071904(n+1)]+1-A071904(n+1)` -/
def P12024158973135184125.Spec : Prop :=
  ∀ n, P12024158973135184125.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P10135472085233638458

`∑[A014092(n+3)-2]`
-/

namespace A163631.P10135472085233638458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014092 (n + 3) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P10135472085233638458

namespace A163631

/-- `∑[A014092(n+3)-2]` -/
def P10135472085233638458.Spec : Prop :=
  ∀ n, P10135472085233638458.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P7338405175076810576

`∑[A005408(comp[A005097(n+1)])]`
-/

namespace A163631.P7338405175076810576
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P7338405175076810576

namespace A163631

/-- `∑[A005408(comp[A005097(n+1)])]` -/
def P7338405175076810576.Spec : Prop :=
  ∀ n, P7338405175076810576.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P14446025521190341405

`∑[∩[2*n+1, A018252(n+1)]]`
-/

namespace A163631.P14446025521190341405
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P14446025521190341405

namespace A163631

/-- `∑[∩[2*n+1, A018252(n+1)]]` -/
def P14446025521190341405.Spec : Prop :=
  ∀ n, (P14446025521190341405.a n : ℤ) = A163631 (n + 1)

end A163631

/-! ## A163631.P1760302274457009928

`∑[A075065(2*n+1)]`
-/

namespace A163631.P1760302274457009928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075065 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163631.P1760302274457009928

namespace A163631

/-- `∑[A075065(2*n+1)]` -/
def P1760302274457009928.Spec : Prop :=
  ∀ n, P1760302274457009928.a n = A163631 (n + 1)

end A163631

/-! ## A163631.P2937403508430383367

`∑[A308833(2*n+1)]+n`
-/

namespace A163631.P2937403508430383367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308833 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A163631.P2937403508430383367

namespace A163631

/-- `∑[A308833(2*n+1)]+n` -/
def P2937403508430383367.Spec : Prop :=
  ∀ n, P2937403508430383367.a n = A163631 (n + 1)

end A163631

/-!
# A163632: Triple and reverse digits.

The programs for A163632, there is no canonical definition to state claims against.
-/

/-! ## A163632.P13877329259957229061

`A004086(3*a(n-1))` with `a(0)=1`
-/

namespace A163632.P13877329259957229061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (3 * a (n - 1)).toNat

end

end A163632.P13877329259957229061

/-! ## A163632.P2690735313975517295

`3*A083822(a(n-1))` with `a(0)=1`
-/

namespace A163632.P2690735313975517295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * A083822 (a (n - 1)).toNat

end

end A163632.P2690735313975517295

/-!
# A163633: 4n^2-2n+p: p=5,n=0,1,2 connects to next p=17,n=0,1,2 connects to next p=29,n=0,1,2 connects to next 4n^2-2n+41 where n=0,1,-1,2,-2,3,-3,... This is part of Prime Helix and for 41 an extension of Euler's x^2-x+41 but this sequence has 46 primes. The first are twin primes with 12 separation.

The programs for A163633, there is no canonical definition to state claims against.
-/

/-! ## A163633.P18063578684016687165

`A300271(A329979(n+1))`
-/

namespace A163633.P18063578684016687165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300271 (A329979 (n + 1)).toNat

end

end A163633.P18063578684016687165

/-! ## A163633.P3113446162108522047

`p?[∑[A040711(A123231(n+1))]]`
-/

namespace A163633.P3113446162108522047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040711 (A123231 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163633.P3113446162108522047

/-! ## A163633.P11790796386481525943

`A000040(lt[A250120(2*(n+1)), A194271(3*n)])`
-/

namespace A163633.P11790796386481525943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194271 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A163633.P11790796386481525943

/-! ## A163633.P4557801642907264692

`p?[A094802(A313950(n))]`
-/

namespace A163633.P4557801642907264692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A313950 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163633.P4557801642907264692

/-! ## A163633.P3249644434055811510

`A094802(A098022(n+1))`
-/

namespace A163633.P3249644434055811510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A098022 (n + 1)).toNat

end

end A163633.P3249644434055811510

/-!
# A163634: a(n) = (p*(p+4)+1)/2 where (p,p+4) are the n-th cousin prime pair.

The programs for A163634, there is no canonical definition to state claims against.
-/

/-! ## A163634.P185164104892171277

`(A143206(n+1)+1)/2`
-/

namespace A163634.P185164104892171277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143206 (n + 1) + 1 : ℚ) / 2

end

end A163634.P185164104892171277

/-! ## A163634.P7837653984198846901

`ceil(A143206(1+n)/2)`
-/

namespace A163634.P7837653984198846901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A143206 (1 + n) : ℚ) / 2⌉

end

end A163634.P7837653984198846901

/-! ## A163634.P5355398514130471473

`(A087679(1+n)²-3)/2`
-/

namespace A163634.P5355398514130471473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087679 (1 + n) ^ 2 - 3 : ℚ) / 2

end

end A163634.P5355398514130471473

/-! ## A163634.P14793345359704890226

`floor((2+A015913(n+1))²/2)-1`
-/

namespace A163634.P14793345359704890226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 + A015913 (n + 1)) ^ 2 : ℚ) / 2⌋ - 1

end

end A163634.P14793345359704890226

/-! ## A163634.P11109171830251036925

`A015913(n+1)+2*A088762(n+1)²`
-/

namespace A163634.P11109171830251036925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (n + 1) + 2 * A088762 (n + 1) ^ 2

end

end A163634.P11109171830251036925

/-! ## A163634.P9101482096842639564

`A047847(n+1)+A087679(n+1)*A088762(n+1)`
-/

namespace A163634.P9101482096842639564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047847 (n + 1) + A087679 (n + 1) * A088762 (n + 1)

end

end A163634.P9101482096842639564

/-! ## A163634.P6103050381392797109

`A132209(A088762(n+1))`
-/

namespace A163634.P6103050381392797109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132209 (A088762 (n + 1)).toNat

end

end A163634.P6103050381392797109

/-! ## A163634.P16519265771233653326

`A116940(A015913(n+1))`
-/

namespace A163634.P16519265771233653326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116940 (A015913 (n + 1)).toNat

end

end A163634.P16519265771233653326

/-! ## A163634.P6311315287228910445

`A047838(A087679(n+1))`
-/

namespace A163634.P6311315287228910445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047838 (A087679 (n + 1)).toNat

end

end A163634.P6311315287228910445

/-! ## A163634.P4385328276198678689

`A000982(A015913(n+1)+2)-2`
-/

namespace A163634.P4385328276198678689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (A015913 (n + 1) + 2).toNat - 2

end

end A163634.P4385328276198678689

/-! ## A163634.P8488290086141545040

`A015913(n+1)+A000982(A015913(n+1)+1)`
-/

namespace A163634.P8488290086141545040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (n + 1) + A000982 (A015913 (n + 1) + 1).toNat

end

end A163634.P8488290086141545040

/-! ## A163634.P11222334851318904410

`(A061041(A167607(n+1))+1)/2`
-/

namespace A163634.P11222334851318904410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061041 (A167607 (n + 1)).toNat + 1 : ℚ) / 2

end

end A163634.P11222334851318904410

/-! ## A163634.P8192979445921694309

`A004116(A167607(n+1)-3)/2`
-/

namespace A163634.P8192979445921694309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004116 (A167607 (n + 1) - 3).toNat : ℚ) / 2

end

end A163634.P8192979445921694309

/-!
# A163635: a(n) = 3*A022004(n) + 8.

The programs for A163635, the canonical program `A163635.P5648259623361093325` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163635 has offset 1).

The definition of A163635 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022004, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163635.P5648259623361093325

`3*A022004(n+1)+8`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A163635

/-- `3*A022004(n+1)+8` -/
def P5648259623361093325.Spec : Prop :=
  ∀ n, P5648259623361093325.a n = A163635 (n + 1)

theorem P5648259623361093325.correct : P5648259623361093325.Spec := by
  intro n
  simp only [A163635, Nat.add_sub_cancel]

end A163635

/-! ## A163635.P7536414528613153708

`A022004(n+1)+A073648(n+1)+A098412(n+1)`
-/

namespace A163635.P7536414528613153708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1) + A073648 (n + 1) + A098412 (n + 1)

end

end A163635.P7536414528613153708

namespace A163635

/-- `A022004(n+1)+A073648(n+1)+A098412(n+1)` -/
def P7536414528613153708.Spec : Prop :=
  ∀ n, P7536414528613153708.a n = A163635 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7536414528613153708.correct : P7536414528613153708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163635] [A163635.P7536414528613153708.a, A163635.P5648259623361093325.a] [A022004, A022004.P15960404509347598822.f1, A022004.P15960404509347598822.f2, A022004.P15960404509347598822.a, A073648, A073648.P13149246164954547153.a, A098412, A098412.P14918289777965750219.a, A001359, A001359.P8865495035699438537.a, A341357, A341357.P1519009481148112330.f1, A341357.P1519009481148112330.a, A006094, A006094.P10257567645245129766.a, A077800, A077800.P16009445446139691322.a, A212769, A212769.P7578630407448011221.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A096281, A096281.P9870488552655544131.a]

end A163635

/-! ## A163635.P15885444392418696255

`2+3*A073648(n+1)`
-/

namespace A163635.P15885444392418696255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + 3 * A073648 (n + 1)

end

end A163635.P15885444392418696255

namespace A163635

/-- `2+3*A073648(n+1)` -/
def P15885444392418696255.Spec : Prop :=
  ∀ n, P15885444392418696255.a n = A163635 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15885444392418696255.correct : P15885444392418696255.Spec := by
  intro n
  simp only [A163635, Nat.add_sub_cancel, A163635.P15885444392418696255.a, A163635.P5648259623361093325.a, A022004, A022004.P15960404509347598822.f1, A022004.P15960404509347598822.f2, A022004.P15960404509347598822.a, A073648, A073648.P13149246164954547153.a, A001359, A001359.P8865495035699438537.a, A341357, A341357.P1519009481148112330.f1, A341357.P1519009481148112330.a, A006094, A006094.P10257567645245129766.a, A077800, A077800.P16009445446139691322.a, A212769, A212769.P7578630407448011221.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A096281, A096281.P9870488552655544131.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163635

/-! ## A163635.P1869713819939266537

`3*(A098412(n+1)-4)+2`
-/

namespace A163635.P1869713819939266537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A098412 (n + 1) - 4) + 2

end

end A163635.P1869713819939266537

namespace A163635

/-- `3*(A098412(n+1)-4)+2` -/
def P1869713819939266537.Spec : Prop :=
  ∀ n, P1869713819939266537.a n = A163635 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1869713819939266537.correct : P1869713819939266537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163635] [A163635.P1869713819939266537.a, A163635.P5648259623361093325.a] [A022004, A022004.P15960404509347598822.f1, A022004.P15960404509347598822.f2, A022004.P15960404509347598822.a, A098412, A098412.P14918289777965750219.a, A001359, A001359.P8865495035699438537.a, A073648, A073648.P13149246164954547153.a, A341357, A341357.P1519009481148112330.f1, A341357.P1519009481148112330.a, A006094, A006094.P10257567645245129766.a, A077800, A077800.P16009445446139691322.a, A212769, A212769.P7578630407448011221.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A096281, A096281.P9870488552655544131.a]

end A163635

/-! ## A163635.P9486911037125015858

`lcm(4, A073648(n+1))-A022004(n+1)`
-/

namespace A163635.P9486911037125015858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 4 (A073648 (n + 1)) : ℤ) - A022004 (n + 1)

end

end A163635.P9486911037125015858

namespace A163635

/-- `lcm(4, A073648(n+1))-A022004(n+1)` -/
def P9486911037125015858.Spec : Prop :=
  ∀ n, P9486911037125015858.a n = A163635 (n + 1)

end A163635

/-! ## A163635.P9416721137534380058

`∩[A390613(n+1), A050200(n)]`
-/

namespace A163635.P9416721137534380058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050200 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163635.P9416721137534380058

namespace A163635

/-- `∩[A390613(n+1), A050200(n)]` -/
def P9416721137534380058.Spec : Prop :=
  ∀ n, (P9416721137534380058.a n : ℤ) = A163635 (n + 1)

end A163635

/-! ## A163635.P10313501599842383005

`A242215(A174359(n+1))`
-/

namespace A163635.P10313501599842383005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242215 (A174359 (n + 1)).toNat

end

end A163635.P10313501599842383005

namespace A163635

/-- `A242215(A174359(n+1))` -/
def P10313501599842383005.Spec : Prop :=
  ∀ n, P10313501599842383005.a n = A163635 (n + 1)

end A163635

/-! ## A163635.P5152882393965669475

`A016969(A174359(n+1)+2*A174359(n+1))`
-/

namespace A163635.P5152882393965669475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 (A174359 (n + 1) + 2 * A174359 (n + 1)).toNat

end

end A163635.P5152882393965669475

namespace A163635

/-- `A016969(A174359(n+1)+2*A174359(n+1))` -/
def P5152882393965669475.Spec : Prop :=
  ∀ n, P5152882393965669475.a n = A163635 (n + 1)

end A163635

/-! ## A163635.P4882839504949449677

`A016789(A073648(n+1))`
-/

namespace A163635.P4882839504949449677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A073648 (n + 1)).toNat

end

end A163635.P4882839504949449677

namespace A163635

/-- `A016789(A073648(n+1))` -/
def P4882839504949449677.Spec : Prop :=
  ∀ n, P4882839504949449677.a n = A163635 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4882839504949449677.correct : P4882839504949449677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163635] [A163635.P4882839504949449677.a, A163635.P5648259623361093325.a] [A016789, A016789.P8277564872725303677.a, A022004, A022004.P15960404509347598822.f1, A022004.P15960404509347598822.f2, A022004.P15960404509347598822.a, A073648, A073648.P13149246164954547153.a, A001359, A001359.P8865495035699438537.a, A341357, A341357.P1519009481148112330.f1, A341357.P1519009481148112330.a, A006094, A006094.P10257567645245129766.a, A077800, A077800.P16009445446139691322.a, A212769, A212769.P7578630407448011221.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A096281, A096281.P9870488552655544131.a]

end A163635

/-!
# A163636: The sum of all odd numbers from 2n-1 up to the n-th odd nonprime.

The programs for A163636, the canonical program `A163636.P17482581980774521076` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163636 has offset 1).

The definition of A163636 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014076, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163636.P17482581980774521076

`(A014076(n+1)+2*(n+1)-1)*(A014076(n+1)-2*(n+1)+3)/4`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163636

/-- `(A014076(n+1)+2*(n+1)-1)*(A014076(n+1)-2*(n+1)+3)/4` -/
def P17482581980774521076.Spec : Prop :=
  ∀ n, P17482581980774521076.a n = (A163636 (n + 1) : ℚ)

end A163636

/-! ## A163636.P12091119879519470209

`A104275(1+n)²-n²`
-/

namespace A163636.P12091119879519470209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (1 + n) ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P12091119879519470209

namespace A163636

/-- `A104275(1+n)²-n²` -/
def P12091119879519470209.Spec : Prop :=
  ∀ n, P12091119879519470209.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P16277580528789778617

`(A047845(n+1)+1)²-n²`
-/

namespace A163636.P16277580528789778617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047845 (n + 1) + 1) ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P16277580528789778617

namespace A163636

/-- `(A047845(n+1)+1)²-n²` -/
def P16277580528789778617.Spec : Prop :=
  ∀ n, P16277580528789778617.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P4823460307082995320

`(1-A153043(n+1))²-n²`
-/

namespace A163636.P4823460307082995320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A153043 (n + 1)) ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P4823460307082995320

namespace A163636

/-- `(1-A153043(n+1))²-n²` -/
def P4823460307082995320.Spec : Prop :=
  ∀ n, P4823460307082995320.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P8591241145720371922

`(6-A153049(n+1))²-n²`
-/

namespace A163636.P8591241145720371922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 - A153049 (n + 1)) ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P8591241145720371922

namespace A163636

/-- `(6-A153049(n+1))²-n²` -/
def P8591241145720371922.Spec : Prop :=
  ∀ n, P8591241145720371922.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P8036380683769691744

`A000290(A104275(n+1))-A000290(n)`
-/

namespace A163636.P8036380683769691744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A104275 (n + 1)).toNat - A000290 n

end

end A163636.P8036380683769691744

namespace A163636

/-- `A000290(A104275(n+1))-A000290(n)` -/
def P8036380683769691744.Spec : Prop :=
  ∀ n, P8036380683769691744.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P10603318640627140448

`A000290(A153043(n+1)-1)-A000290(n)`
-/

namespace A163636.P10603318640627140448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A153043 (n + 1) - 1).toNat - A000290 n

end

end A163636.P10603318640627140448

namespace A163636

/-- `A000290(A153043(n+1)-1)-A000290(n)` -/
def P10603318640627140448.Spec : Prop :=
  ∀ n, P10603318640627140448.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P4439055972319674719

`A023443(A153043(n+1))²-n²`
-/

namespace A163636.P4439055972319674719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A153043 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P4439055972319674719

namespace A163636

/-- `A023443(A153043(n+1))²-n²` -/
def P4439055972319674719.Spec : Prop :=
  ∀ n, P4439055972319674719.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P2866077637058013767

`eq[A000007(n), A283361(n)]²-n²`
-/

namespace A163636.P2866077637058013767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2 : ℤ) - (n ^ 2 : ℤ)

end

end A163636.P2866077637058013767

namespace A163636

/-- `eq[A000007(n), A283361(n)]²-n²` -/
def P2866077637058013767.Spec : Prop :=
  ∀ n, P2866077637058013767.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P12531032423413783394

`A023446(A153044(n+1))²-n²`
-/

namespace A163636.P12531032423413783394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A153044 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P12531032423413783394

namespace A163636

/-- `A023446(A153044(n+1))²-n²` -/
def P12531032423413783394.Spec : Prop :=
  ∀ n, P12531032423413783394.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P1049990563393569781

`A023448(A153049(n+1))²-n²`
-/

namespace A163636.P1049990563393569781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A153049 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P1049990563393569781

namespace A163636

/-- `A023448(A153049(n+1))²-n²` -/
def P1049990563393569781.Spec : Prop :=
  ∀ n, P1049990563393569781.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P7920823864423187680

`A023451(A153041(n+1))²-n²`
-/

namespace A163636.P7920823864423187680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023451 (A153041 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P7920823864423187680

namespace A163636

/-- `A023451(A153041(n+1))²-n²` -/
def P7920823864423187680.Spec : Prop :=
  ∀ n, P7920823864423187680.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P769666632704683161

`A000463(A014076(n+1))²-n²`
-/

namespace A163636.P769666632704683161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A014076 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P769666632704683161

namespace A163636

/-- `A000463(A014076(n+1))²-n²` -/
def P769666632704683161.Spec : Prop :=
  ∀ n, P769666632704683161.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P16394771837060873568

`A008611(A179899(n+1))²-n²`
-/

namespace A163636.P16394771837060873568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A179899 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P16394771837060873568

namespace A163636

/-- `A008611(A179899(n+1))²-n²` -/
def P16394771837060873568.Spec : Prop :=
  ∀ n, P16394771837060873568.a n = A163636 (n + 1)

end A163636

/-! ## A163636.P8813389686435743764

`A008611(A172048(n+1))²-n²`
-/

namespace A163636.P8813389686435743764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A172048 (n + 1)).toNat ^ 2 - (n ^ 2 : ℤ)

end

end A163636.P8813389686435743764

namespace A163636

/-- `A008611(A172048(n+1))²-n²` -/
def P8813389686435743764.Spec : Prop :=
  ∀ n, P8813389686435743764.a n = A163636 (n + 1)

end A163636

/-!
# A163637: The sum of all odd numbers from 2*n-1 to prime(n).

The programs for A163637, there is no canonical definition to state claims against.
-/

/-! ## A163637.P8673403934069590386

`floor((p?[xor(1, n)+1]+1)/2)²-n²`
-/

namespace A163637.P8673403934069590386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1 : ℚ) / 2⌋ ^ 2 - (n ^ 2 : ℤ)

end

end A163637.P8673403934069590386

/-! ## A163637.P3817056811163046956

`A111333(n+1)²-n²`
-/

namespace A163637.P3817056811163046956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 1) ^ 2 - (n ^ 2 : ℤ)

end

end A163637.P3817056811163046956

/-! ## A163637.P9791297433027156577

`(A102781(n+1)+1)²-n²`
-/

namespace A163637.P9791297433027156577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A102781 (n + 1) + 1) ^ 2 - (n ^ 2 : ℤ)

end

end A163637.P9791297433027156577

/-! ## A163637.P17513249653808233121

`ceil(Δ[A007504(n)]/2)²-n²`
-/

namespace A163637.P17513249653808233121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) - f1 n : ℚ) / 2⌉ ^ 2 - (n ^ 2 : ℤ)

end

end A163637.P17513249653808233121

/-! ## A163637.P17838533277098091657

`ceil(A000040(n+1)/2)²-n²`
-/

namespace A163637.P17838533277098091657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000040 (n + 1) : ℚ) / 2⌉ ^ 2 - (n ^ 2 : ℤ)

end

end A163637.P17838533277098091657

/-!
# A163638: Two copies of the sequence A141468, one at prime the other at nonprime indices.

The programs for A163638, there is no canonical definition to state claims against.
-/

/-! ## A163638.P13852138112271301281

`A141468(A102885(n))`
-/

namespace A163638.P13852138112271301281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A102885 n).toNat

end

end A163638.P13852138112271301281

/-! ## A163638.P17796001439658233362

`min(n, A163465(n))`
-/

namespace A163638.P17796001439658233362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (n : ℤ) (A163465 n)

end

end A163638.P17796001439658233362

/-! ## A163638.P14628125618284070861

`A309892(n*A163465(n))`
-/

namespace A163638.P14628125618284070861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309892 ((n : ℤ) * A163465 n).toNat

end

end A163638.P14628125618284070861

/-! ## A163638.P7181103033006385331

`A163465(n)+n-A163466(n)`
-/

namespace A163638.P7181103033006385331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163465 n + ((n : ℤ) - A163466 n)

end

end A163638.P7181103033006385331

/-! ## A163638.P10645067485710379530

`A163465(A163466(n))`
-/

namespace A163638.P10645067485710379530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163465 (A163466 n).toNat

end

end A163638.P10645067485710379530

/-!
# A163639: The count of odd numbers from prime(n) up to the n-th odd nonprime, A014076(n).

The programs for A163639, there is no canonical definition to state claims against.
-/

/-! ## A163639.P12538847720745679157

`ceil(cosh(log(A163504(n+1))))`
-/

namespace A163639.P12538847720745679157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A163504 (n + 1) : ℝ))⌉

end

end A163639.P12538847720745679157

/-! ## A163639.P15182926927711418946

`A008619(A163504(n+1))`
-/

namespace A163639.P15182926927711418946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A163504 (n + 1)).toNat

end

end A163639.P15182926927711418946

/-! ## A163639.P7386318647587434489

`A000463(A163504(n+1)+1)`
-/

namespace A163639.P7386318647587434489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A163504 (n + 1) + 1).toNat

end

end A163639.P7386318647587434489

/-! ## A163639.P16278857667618331181

`A003602(A163504(n+1)+1)`
-/

namespace A163639.P16278857667618331181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A163504 (n + 1) + 1).toNat

end

end A163639.P16278857667618331181

/-! ## A163639.P68848514317092290

`A065033(A163504(n+1)+1)`
-/

namespace A163639.P68848514317092290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A163504 (n + 1) + 1).toNat

end

end A163639.P68848514317092290

/-! ## A163639.P11482764416655568935

`A110654(A163504(n+1)+1)`
-/

namespace A163639.P11482764416655568935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A163504 (n + 1) + 1).toNat

end

end A163639.P11482764416655568935

/-! ## A163639.P7032380037049919667

`A004525(A163504(n+1)+2)`
-/

namespace A163639.P7032380037049919667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A163504 (n + 1) + 2).toNat

end

end A163639.P7032380037049919667

/-! ## A163639.P3579178020940436581

`A004526(A163504(n+1)+2)`
-/

namespace A163639.P3579178020940436581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A163504 (n + 1) + 2).toNat

end

end A163639.P3579178020940436581

/-! ## A163639.P4572955793187866958

`A032742(A163504(n+1)+2)`
-/

namespace A163639.P4572955793187866958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A163504 (n + 1) + 2).toNat

end

end A163639.P4572955793187866958

/-! ## A163639.P269611070766808207

`A057979(A163504(n+1)+3)`
-/

namespace A163639.P269611070766808207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A163504 (n + 1) + 3).toNat

end

end A163639.P269611070766808207

/-!
# A163640: The radical of the swinging factorial A056040 for odd indices.

The programs for A163640, the canonical program `A163640.P1112088024654319400` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163640 has offset 0).

The definition of A163640 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163640.P1112088024654319400

`A163641(Δ[n²])`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163640

/-- `A163641(Δ[n²])` -/
def P1112088024654319400.Spec : Prop :=
  ∀ n, P1112088024654319400.a n = A163640 n

theorem P1112088024654319400.correct : P1112088024654319400.Spec := by
  intro n
  simp only [A163640]

end A163640

/-! ## A163640.P2447590636697889191

`lcm(A080397(n), A099984(n+1))`
-/

namespace A163640.P2447590636697889191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A080397 n) (A099984 (n + 1))

end

end A163640.P2447590636697889191

namespace A163640

/-- `lcm(A080397(n), A099984(n+1))` -/
def P2447590636697889191.Spec : Prop :=
  ∀ n, (P2447590636697889191.a n : ℤ) = A163640 n

end A163640

/-! ## A163640.P6841249824413751368

`A034386(2*n+1)/A163644(2*n+1)`
-/

namespace A163640.P6841249824413751368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034386 (2 * n + 1) : ℚ) / (A163644 (2 * n + 1) : ℚ)

end

end A163640.P6841249824413751368

namespace A163640

/-- `A034386(2*n+1)/A163644(2*n+1)` -/
def P6841249824413751368.Spec : Prop :=
  ∀ n, P6841249824413751368.a n = (A163640 n : ℚ)

end A163640

/-! ## A163640.P8237554581190555203

`gcd(A034386(2*n+1), A056040(2*n+1))`
-/

namespace A163640.P8237554581190555203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034386 (2 * n + 1)) (A056040 (2 * n + 1))

end

end A163640.P8237554581190555203

namespace A163640

/-- `gcd(A034386(2*n+1), A056040(2*n+1))` -/
def P8237554581190555203.Spec : Prop :=
  ∀ n, (P8237554581190555203.a n : ℤ) = A163640 n

end A163640

/-! ## A163640.P10017230087710976495

`A066838(A151800(2*n+1))/A163644(2*n+1)`
-/

namespace A163640.P10017230087710976495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066838 (A151800 (2 * n + 1)).toNat : ℚ) / (A163644 (2 * n + 1) : ℚ)

end

end A163640.P10017230087710976495

namespace A163640

/-- `A066838(A151800(2*n+1))/A163644(2*n+1)` -/
def P10017230087710976495.Spec : Prop :=
  ∀ n, P10017230087710976495.a n = (A163640 n : ℚ)

end A163640

/-! ## A163640.P14443745459414354871

`A066838(A159477(2*(n+1)))/A163644(2*n+1)`
-/

namespace A163640.P14443745459414354871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066838 (A159477 (2 * (n + 1))).toNat : ℚ) / (A163644 (2 * n + 1) : ℚ)

end

end A163640.P14443745459414354871

namespace A163640

/-- `A066838(A159477(2*(n+1)))/A163644(2*n+1)` -/
def P14443745459414354871.Spec : Prop :=
  ∀ n, P14443745459414354871.a n = (A163640 n : ℚ)

end A163640

/-! ## A163640.P15980087407284199033

`A002110(A230980(2*n+1))/A163644(2*n+1)`
-/

namespace A163640.P15980087407284199033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A230980 (2 * n + 1)).toNat : ℚ) / (A163644 (2 * n + 1) : ℚ)

end

end A163640.P15980087407284199033

namespace A163640

/-- `A002110(A230980(2*n+1))/A163644(2*n+1)` -/
def P15980087407284199033.Spec : Prop :=
  ∀ n, P15980087407284199033.a n = (A163640 n : ℚ)

end A163640

/-!
# A163641: The radical of the swinging factorial A056040.

The programs for A163641, the canonical program `A163641.P921846724175378980` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163641 has offset 0).

The definition of A163641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163641.P357086344168095810

`A034386(n)/A163644(n)`
-/

namespace A163641.P357086344168095810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034386 n : ℚ) / (A163644 n : ℚ)

end

end A163641.P357086344168095810

namespace A163641

/-- `A034386(n)/A163644(n)` -/
def P357086344168095810.Spec : Prop :=
  ∀ n, P357086344168095810.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P15753108316434589253

`gcd(A034386(n), A056040(n))`
-/

namespace A163641.P15753108316434589253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034386 n) (A056040 n)

end

end A163641.P15753108316434589253

namespace A163641

/-- `gcd(A034386(n), A056040(n))` -/
def P15753108316434589253.Spec : Prop :=
  ∀ n, (P15753108316434589253.a n : ℤ) = A163641 n

end A163641

/-! ## A163641.P10293699940065698725

`A300951(2*n)/A163644(n)`
-/

namespace A163641.P10293699940065698725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300951 (2 * n) : ℚ) / (A163644 n : ℚ)

end

end A163641.P10293699940065698725

namespace A163641

/-- `A300951(2*n)/A163644(n)` -/
def P10293699940065698725.Spec : Prop :=
  ∀ n, P10293699940065698725.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P3135693639341118611

`(2^n-A319880(n))/A163644(n)`
-/

namespace A163641.P3135693639341118611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - A319880 n : ℚ) / (A163644 n : ℚ)

end

end A163641.P3135693639341118611

namespace A163641

/-- `(2^n-A319880(n))/A163644(n)` -/
def P3135693639341118611.Spec : Prop :=
  ∀ n, P3135693639341118611.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P9735120510061201408

`A066838(A151800(n))/A163644(n)`
-/

namespace A163641.P9735120510061201408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066838 (A151800 n).toNat : ℚ) / (A163644 n : ℚ)

end

end A163641.P9735120510061201408

namespace A163641

/-- `A066838(A151800(n))/A163644(n)` -/
def P9735120510061201408.Spec : Prop :=
  ∀ n, P9735120510061201408.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P7070999657870199955

`A002110(A230980(n))/A163644(n)`
-/

namespace A163641.P7070999657870199955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A230980 n).toNat : ℚ) / (A163644 n : ℚ)

end

end A163641.P7070999657870199955

namespace A163641

/-- `A002110(A230980(n))/A163644(n)` -/
def P7070999657870199955.Spec : Prop :=
  ∀ n, P7070999657870199955.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P108037234407540010

`A066838(A159477(n+1))/A163644(n)`
-/

namespace A163641.P108037234407540010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066838 (A159477 (n + 1)).toNat : ℚ) / (A163644 n : ℚ)

end

end A163641.P108037234407540010

namespace A163641

/-- `A066838(A159477(n+1))/A163644(n)` -/
def P108037234407540010.Spec : Prop :=
  ∀ n, P108037234407540010.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P4267423514309786849

`A002110(A095117(n)-n)/A163644(n)`
-/

namespace A163641.P4267423514309786849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A095117 n - (n : ℤ)).toNat : ℚ) / (A163644 n : ℚ)

end

end A163641.P4267423514309786849

namespace A163641

/-- `A002110(A095117(n)-n)/A163644(n)` -/
def P4267423514309786849.Spec : Prop :=
  ∀ n, P4267423514309786849.a n = (A163641 n : ℚ)

end A163641

/-! ## A163641.P16666242331840874259

`gcd(A275329(n)-A057977(n), A034386(n+1))`
-/

namespace A163641.P16666242331840874259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A275329 n - A057977 n) (A034386 (n + 1))

end

end A163641.P16666242331840874259

namespace A163641

/-- `gcd(A275329(n)-A057977(n), A034386(n+1))` -/
def P16666242331840874259.Spec : Prop :=
  ∀ n, (P16666242331840874259.a n : ℤ) = A163641 n

end A163641

/-! ## A163641.P921846724175378980

`gcd(A186944(n+1), A327998(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163641

/-- `gcd(A186944(n+1), A327998(n))` -/
def P921846724175378980.Spec : Prop :=
  ∀ n, (P921846724175378980.a n : ℤ) = A163641 n

theorem P921846724175378980.correct : P921846724175378980.Spec := by
  intro n
  simp only [A163641]

end A163641

/-!
# A163643: a(0)=1. For n >= 1, a(n) is the smallest composite integer that is > a(n-1) and that is coprime to n.

The programs for A163643, there is no canonical definition to state claims against.
-/

/-! ## A163643.P9604066747405196257

`eq[char[A080220(n+1)], A151622(n)]`
-/

namespace A163643.P9604066747405196257
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080220 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151622 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A163643.P9604066747405196257

/-! ## A163643.P4055386642217925857

`∑[gcd(A204086(3*n+2), A204088(3*n+1))]`
-/

namespace A163643.P4055386642217925857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A204086 (3 * n + 2)) (A204088 (3 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163643.P4055386642217925857

/-! ## A163643.P6322614117253230655

`∑[A005811(A049084(n+1)*A107462(n+1))+1]`
-/

namespace A163643.P6322614117253230655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A049084 (n + 1) * A107462 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163643.P6322614117253230655

/-!
# A163644: Product of primes which do not exceed n and do not divide the swinging factorial n$ (A056040).

The programs for A163644, the canonical program `A163644.P53681428900422597` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163644 has offset 0).

The definition of A163644 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163641, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163644.P53681428900422597

`A034386(n)/A163641(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163644

/-- `A034386(n)/A163641(n)` -/
def P53681428900422597.Spec : Prop :=
  ∀ n, P53681428900422597.a n = (A163644 n : ℚ)

end A163644

/-! ## A163644.P2851350159856082810

`A300951(2*n)/A163641(n)`
-/

namespace A163644.P2851350159856082810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A300951 (2 * n) : ℚ) / (A163641 n : ℚ)

end

end A163644.P2851350159856082810

namespace A163644

/-- `A300951(2*n)/A163641(n)` -/
def P2851350159856082810.Spec : Prop :=
  ∀ n, P2851350159856082810.a n = (A163644 n : ℚ)

end A163644

/-! ## A163644.P4103277158396340596

`A066838(A151800(n))/A163641(n)`
-/

namespace A163644.P4103277158396340596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066838 (A151800 n).toNat : ℚ) / (A163641 n : ℚ)

end

end A163644.P4103277158396340596

namespace A163644

/-- `A066838(A151800(n))/A163641(n)` -/
def P4103277158396340596.Spec : Prop :=
  ∀ n, P4103277158396340596.a n = (A163644 n : ℚ)

end A163644

/-! ## A163644.P15728375488361293810

`A002110(A230980(n))/A163641(n)`
-/

namespace A163644.P15728375488361293810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A230980 n).toNat : ℚ) / (A163641 n : ℚ)

end

end A163644.P15728375488361293810

namespace A163644

/-- `A002110(A230980(n))/A163641(n)` -/
def P15728375488361293810.Spec : Prop :=
  ∀ n, P15728375488361293810.a n = (A163644 n : ℚ)

end A163644

/-! ## A163644.P7599383600109870496

`A034386(n)/gcd(A034386(n), A056040(n))`
-/

namespace A163644.P7599383600109870496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034386 n : ℚ) / (Int.gcd (A034386 n) (A056040 n) : ℚ)

end

end A163644.P7599383600109870496

namespace A163644

/-- `A034386(n)/gcd(A034386(n), A056040(n))` -/
def P7599383600109870496.Spec : Prop :=
  ∀ n, P7599383600109870496.a n = (A163644 n : ℚ)

end A163644

/-!
# A163646: Two copies of the twin primes inserted at positions depending on prime(n) being isolated or not.

The programs for A163646, there is no canonical definition to state claims against.
-/

/-! ## A163646.P15376594049547315441

`A001097(A167514(n+1))`
-/

namespace A163646.P15376594049547315441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (A167514 (n + 1)).toNat

end

end A163646.P15376594049547315441

/-! ## A163646.P18018302427415472731

`A171821(A167514(1+n)+1)`
-/

namespace A163646.P18018302427415472731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171821 (A167514 (1 + n) + 1).toNat

end

end A163646.P18018302427415472731

/-! ## A163646.P14469533415949421966

`A117243(A167514(n+1)%A273497(n+1))`
-/

namespace A163646.P14469533415949421966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117243 (Int.tmod (A167514 (n + 1)) (A273497 (n + 1))).toNat

end

end A163646.P14469533415949421966

/-! ## A163646.P13404975335250875714

`A006530(record[lcm(6, A085516(n+1))])`
-/

namespace A163646.P13404975335250875714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 6 (A085516 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A163646.P13404975335250875714

/-! ## A163646.P12660320748841870454

`A008864(n+1)-A051953(A089472(n))`
-/

namespace A163646.P12660320748841870454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - A051953 (A089472 n).toNat

end

end A163646.P12660320748841870454

/-!
# A163649: Triangle interpolating between (-1)^n (A033999) and A056040(n), read by rows.

The programs for A163649, the canonical program `A163649.P4895655449815203227` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163649 has offset 0).

The definition of A163649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163649.P4895655449815203227

`(-1)^(row(n)-col(n))*floor(col(n)/2)!^-2*row(n)!/(row(n)-col(n))!`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163649

/-- `(-1)^(row(n)-col(n))*floor(col(n)/2)!^-2*row(n)!/(row(n)-col(n))!` -/
def P4895655449815203227.Spec : Prop :=
  ∀ n, P4895655449815203227.a n = (A163649 n : ℚ)

end A163649

/-! ## A163649.P1821411859767844894

`A056040(col(n))*A130595(n)`
-/

namespace A163649.P1821411859767844894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (SequenceMachineLib.triCol n) * A130595 n

end

end A163649.P1821411859767844894

namespace A163649

/-- `A056040(col(n))*A130595(n)` -/
def P1821411859767844894.Spec : Prop :=
  ∀ n, P1821411859767844894.a n = A163649 n

end A163649

/-! ## A163649.P13387088983405012079

`A056040(A002262(n))*A130595(n)`
-/

namespace A163649.P13387088983405012079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A002262 n).toNat * A130595 n

end

end A163649.P13387088983405012079

namespace A163649

/-- `A056040(A002262(n))*A130595(n)` -/
def P13387088983405012079.Spec : Prop :=
  ∀ n, P13387088983405012079.a n = A163649 n

end A163649

/-! ## A163649.P12809295644443605126

`A056040(A144328(1+n))*A130595(n)`
-/

namespace A163649.P12809295644443605126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A144328 (1 + n)).toNat * A130595 n

end

end A163649.P12809295644443605126

namespace A163649

/-- `A056040(A144328(1+n))*A130595(n)` -/
def P12809295644443605126.Spec : Prop :=
  ∀ n, P12809295644443605126.a n = A163649 n

end A163649

/-! ## A163649.P8925984114737178369

`A056040(A002260(n+1)-1)*A130595(n)`
-/

namespace A163649.P8925984114737178369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A002260 (n + 1) - 1).toNat * A130595 n

end

end A163649.P8925984114737178369

namespace A163649

/-- `A056040(A002260(n+1)-1)*A130595(n)` -/
def P8925984114737178369.Spec : Prop :=
  ∀ n, P8925984114737178369.a n = A163649 n

end A163649

/-! ## A163649.P16016688052581890754

`A130595(n)*A182073(A112367(n))`
-/

namespace A163649.P16016688052581890754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n * A182073 (A112367 n).toNat

end

end A163649.P16016688052581890754

namespace A163649

/-- `A130595(n)*A182073(A112367(n))` -/
def P16016688052581890754.Spec : Prop :=
  ∀ n, P16016688052581890754.a n = A163649 n

end A163649

/-!
# A163650: Subswing - the inverse binomial transform of the swinging factorial (A056040).

The programs for A163650, the canonical program `A163650.P7678192582314999696` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163650 has offset 0).

The definition of A163650 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163650.P7678192582314999696

`∑{#}[n, (-1)^(n-#)*C(n, #)*#!/floor(#/2)!²]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163650

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*#!/floor(#/2)!²]` -/
def P7678192582314999696.Spec : Prop :=
  ∀ n, P7678192582314999696.a n = (A163650 n : ℚ)

end A163650

/-! ## A163650.P7002115592005465646

`∑{#}[n, (-1)^(n-#)*C(n, #)*A056040(#)]`
-/

namespace A163650.P7002115592005465646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A056040 k : ℚ)

end

end A163650.P7002115592005465646

namespace A163650

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A056040(#)]` -/
def P7002115592005465646.Spec : Prop :=
  ∀ n, P7002115592005465646.a n = (A163650 n : ℚ)

end A163650

/-! ## A163650.P6321654252493780911

`A163770(∑[n])`
-/

namespace A163650.P6321654252493780911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163770 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163650.P6321654252493780911

namespace A163650

/-- `A163770(∑[n])` -/
def P6321654252493780911.Spec : Prop :=
  ∀ n, P6321654252493780911.a n = A163650 n

end A163650

/-! ## A163650.P7492681601845217711

`A399335(∑[n]+n)`
-/

namespace A163650.P7492681601845217711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399335 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A163650.P7492681601845217711

namespace A163650

/-- `A399335(∑[n]+n)` -/
def P7492681601845217711.Spec : Prop :=
  ∀ n, P7492681601845217711.a n = A163650 n

end A163650

/-!
# A163651: Zero-less composite numbers such that exactly eight distinct anagrams are primes.

The programs for A163651, there is no canonical definition to state claims against.
-/

/-! ## A163651.P8223942506775072734

`filter[A163560(n+1), A168046(#)]`
-/

namespace A163651.P8223942506775072734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163560 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A163651.P8223942506775072734

/-!
# A163652: Triangle read by rows where T(n,m)=2*m*n + m + n + 6.

The programs for A163652, the canonical program `A163652.P14560044892926155095` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163652 has offset 1).

The definition of A163652 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+6` (program `A163652.P14560044892926155095`, by `A163652.P14560044892926155095.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163652.P14560044892926155095

`2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+6`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163652

/-- `2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+6` -/
def P14560044892926155095.Spec : Prop :=
  ∀ n, (P14560044892926155095.a n : ℤ) = A163652 (n + 1)

theorem P14560044892926155095.correct : P14560044892926155095.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel]

end A163652

/-! ## A163652.P9312348030476377555

`A154685(C(row(n)+1, 2)+col(n)+1)+2`
-/

namespace A163652.P9312348030476377555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) + 2

end

end A163652.P9312348030476377555

namespace A163652

/-- `A154685(C(row(n)+1, 2)+col(n)+1)+2` -/
def P9312348030476377555.Spec : Prop :=
  ∀ n, P9312348030476377555.a n = A163652 (n + 1)

end A163652

/-! ## A163652.P3951392948359072430

`A163657(C(row(n)+1, 2)+col(n)+1)-2`
-/

namespace A163652.P3951392948359072430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) - 2

end

end A163652.P3951392948359072430

namespace A163652

/-- `A163657(C(row(n)+1, 2)+col(n)+1)-2` -/
def P3951392948359072430.Spec : Prop :=
  ∀ n, P3951392948359072430.a n = A163652 (n + 1)

end A163652

/-! ## A163652.P12972374462695065546

`floor((2*(row(n)+1)+1)*(2*(col(n)+1)+1)/2)+6`
-/

namespace A163652.P12972374462695065546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * (SequenceMachineLib.triRow n + 1) + 1) * (2 * (SequenceMachineLib.triCol n + 1) + 1) : ℚ) / 2⌋ + 6

end

end A163652.P12972374462695065546

namespace A163652

/-- `floor((2*(row(n)+1)+1)*(2*(col(n)+1)+1)/2)+6` -/
def P12972374462695065546.Spec : Prop :=
  ∀ n, P12972374462695065546.a n = A163652 (n + 1)

end A163652

/-! ## A163652.P504465896739714635

`A154631(n+1)+1`
-/

namespace A163652.P504465896739714635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154631 (n + 1) + 1

end

end A163652.P504465896739714635

namespace A163652

/-- `A154631(n+1)+1` -/
def P504465896739714635.Spec : Prop :=
  ∀ n, P504465896739714635.a n = A163652 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P504465896739714635.correct : P504465896739714635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163652] [A163652.P504465896739714635.a, A163652.P14560044892926155095.a] [A154631, A154631.P13348714221072917018.a, A154685, A154685.P15243887039204204434.a]

end A163652

/-! ## A163652.P16440456399062423218

`A154685(n+1)+2`
-/

namespace A163652.P16440456399062423218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) + 2

end

end A163652.P16440456399062423218

namespace A163652

/-- `A154685(n+1)+2` -/
def P16440456399062423218.Spec : Prop :=
  ∀ n, P16440456399062423218.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16440456399062423218.correct : P16440456399062423218.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P16440456399062423218.a, A163652.P14560044892926155095.a, A154685, A154685.P15243887039204204434.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P4386031220798637010

`A163672(n+1)-1`
-/

namespace A163652.P4386031220798637010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163672 (n + 1) - 1

end

end A163652.P4386031220798637010

namespace A163652

/-- `A163672(n+1)-1` -/
def P4386031220798637010.Spec : Prop :=
  ∀ n, P4386031220798637010.a n = A163652 (n + 1)

end A163652

/-! ## A163652.P13568163327975465444

`A154681(n+1)+3`
-/

namespace A163652.P13568163327975465444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) + 3

end

end A163652.P13568163327975465444

namespace A163652

/-- `A154681(n+1)+3` -/
def P13568163327975465444.Spec : Prop :=
  ∀ n, P13568163327975465444.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13568163327975465444.correct : P13568163327975465444.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P13568163327975465444.a, A163652.P14560044892926155095.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P16603447250536207588

`A163657(n+1)-2`
-/

namespace A163652.P16603447250536207588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (n + 1) - 2

end

end A163652.P16603447250536207588

namespace A163652

/-- `A163657(n+1)-2` -/
def P16603447250536207588.Spec : Prop :=
  ∀ n, P16603447250536207588.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16603447250536207588.correct : P16603447250536207588.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P16603447250536207588.a, A163652.P14560044892926155095.a, A163657, A163657.P12720512025270475605.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P10018204650421112025

`A155705(n+1)+4`
-/

namespace A163652.P10018204650421112025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + 4

end

end A163652.P10018204650421112025

namespace A163652

/-- `A155705(n+1)+4` -/
def P10018204650421112025.Spec : Prop :=
  ∀ n, P10018204650421112025.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10018204650421112025.correct : P10018204650421112025.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P10018204650421112025.a, A163652.P14560044892926155095.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P3506346918370201587

`A163674(n+1)-3`
-/

namespace A163652.P3506346918370201587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163674 (n + 1) - 3

end

end A163652.P3506346918370201587

namespace A163652

/-- `A163674(n+1)-3` -/
def P3506346918370201587.Spec : Prop :=
  ∀ n, P3506346918370201587.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3506346918370201587.correct : P3506346918370201587.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P3506346918370201587.a, A163652.P14560044892926155095.a, A163674, A163674.P13425160265099091409.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P2493697298265237617

`A144650(n+1)+5`
-/

namespace A163652.P2493697298265237617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) + 5

end

end A163652.P2493697298265237617

namespace A163652

/-- `A144650(n+1)+5` -/
def P2493697298265237617.Spec : Prop :=
  ∀ n, P2493697298265237617.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2493697298265237617.correct : P2493697298265237617.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P2493697298265237617.a, A163652.P14560044892926155095.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P15974843726207855657

`A155704(n+1)-4`
-/

namespace A163652.P15974843726207855657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155704 (n + 1) - 4

end

end A163652.P15974843726207855657

namespace A163652

/-- `A155704(n+1)-4` -/
def P15974843726207855657.Spec : Prop :=
  ∀ n, P15974843726207855657.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15974843726207855657.correct : P15974843726207855657.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P15974843726207855657.a, A163652.P14560044892926155095.a, A155704, A155704.P8650019513373998533.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P16448675284047581

`A083487(n+1)+6`
-/

namespace A163652.P16448675284047581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) + 6

end

end A163652.P16448675284047581

namespace A163652

/-- `A083487(n+1)+6` -/
def P16448675284047581.Spec : Prop :=
  ∀ n, P16448675284047581.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16448675284047581.correct : P16448675284047581.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P16448675284047581.a, A163652.P14560044892926155095.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P11141828514760252939

`A144562(n+1)+7`
-/

namespace A163652.P11141828514760252939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + 7

end

end A163652.P11141828514760252939

namespace A163652

/-- `A144562(n+1)+7` -/
def P11141828514760252939.Spec : Prop :=
  ∀ n, P11141828514760252939.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11141828514760252939.correct : P11141828514760252939.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P11141828514760252939.a, A163652.P14560044892926155095.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P12003133417643924948

`A154680(n+1)+8`
-/

namespace A163652.P12003133417643924948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) + 8

end

end A163652.P12003133417643924948

namespace A163652

/-- `A154680(n+1)+8` -/
def P12003133417643924948.Spec : Prop :=
  ∀ n, P12003133417643924948.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12003133417643924948.correct : P12003133417643924948.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P12003133417643924948.a, A163652.P14560044892926155095.a, A154680, A154680.P11179278242672813373.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P6699179109098754548

`A154684(n+1)+9`
-/

namespace A163652.P6699179109098754548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154684 (n + 1) + 9

end

end A163652.P6699179109098754548

namespace A163652

/-- `A154684(n+1)+9` -/
def P6699179109098754548.Spec : Prop :=
  ∀ n, P6699179109098754548.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6699179109098754548.correct : P6699179109098754548.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P6699179109098754548.a, A163652.P14560044892926155095.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P7770388763484500110

`A155546(n+1)+11`
-/

namespace A163652.P7770388763484500110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (n + 1) + 11

end

end A163652.P7770388763484500110

namespace A163652

/-- `A155546(n+1)+11` -/
def P7770388763484500110.Spec : Prop :=
  ∀ n, P7770388763484500110.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7770388763484500110.correct : P7770388763484500110.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P7770388763484500110.a, A163652.P14560044892926155095.a, A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P18042803257923445926

`A155550(n+1)+12`
-/

namespace A163652.P18042803257923445926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155550 (n + 1) + 12

end

end A163652.P18042803257923445926

namespace A163652

/-- `A155550(n+1)+12` -/
def P18042803257923445926.Spec : Prop :=
  ∀ n, P18042803257923445926.a n = A163652 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18042803257923445926.correct : P18042803257923445926.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P18042803257923445926.a, A163652.P14560044892926155095.a, A155550, A155550.P8821418468961937899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-! ## A163652.P10067334312573419175

`A155151(n+1)/2+5`
-/

namespace A163652.P10067334312573419175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155151 (n + 1) : ℚ) / 2 + 5

end

end A163652.P10067334312573419175

namespace A163652

/-- `A155151(n+1)/2+5` -/
def P10067334312573419175.Spec : Prop :=
  ∀ n, P10067334312573419175.a n = (A163652 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10067334312573419175.correct : P10067334312573419175.Spec := by
  intro n
  simp only [A163652, Nat.add_sub_cancel, A163652.P10067334312573419175.a, A163652.P14560044892926155095.a, A155151, A155151.P14048722157311829906.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163652

/-!
# A163653: Irregular table which contains the primes between the (2n-1)st and (2n)th amicable number in row n.

The programs for A163653, there is no canonical definition to state claims against.
-/

/-! ## A163653.P4395714525834211308

`p?[A086557(n+8)]`
-/

namespace A163653.P4395714525834211308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086557 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163653.P4395714525834211308

/-! ## A163653.P6441914659328964570

`p?[Δ[A114134(n+5)²]]`
-/

namespace A163653.P6441914659328964570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114134 (n + 5) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163653.P6441914659328964570

/-! ## A163653.P9420306366794904773

`A045708(A077168(n)+4)`
-/

namespace A163653.P9420306366794904773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045708 (A077168 n + 4).toNat

end

end A163653.P9420306366794904773

/-! ## A163653.P16347697816194891528

`A000040(A190482(n+37))`
-/

namespace A163653.P16347697816194891528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A190482 (n + 37)).toNat

end

end A163653.P16347697816194891528

/-! ## A163653.P16280975477900471319

`∩[A034843(n+1), A122550(n+1)]`
-/

namespace A163653.P16280975477900471319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163653.P16280975477900471319

/-!
# A163654: The sum of the n-th and (n+1)st isolated prime.

The programs for A163654, the canonical program `A163654.P17404434252909917711` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163654 has offset 1).

The definition of A163654 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007510, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163654.P17404434252909917711

`A007510(n+1)+A007510(n+2)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A163654

/-- `A007510(n+1)+A007510(n+2)` -/
def P17404434252909917711.Spec : Prop :=
  ∀ n, P17404434252909917711.a n = A163654 (n + 1)

theorem P17404434252909917711.correct : P17404434252909917711.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel]

end A163654

/-! ## A163654.P1100822669998718683

`A134797(n+1)+A007510(n+1)`
-/

namespace A163654.P1100822669998718683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + A007510 (n + 1)

end

end A163654.P1100822669998718683

namespace A163654

/-- `A134797(n+1)+A007510(n+1)` -/
def P1100822669998718683.Spec : Prop :=
  ∀ n, P1100822669998718683.a n = A163654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1100822669998718683.correct : P1100822669998718683.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel, A163654.P1100822669998718683.a, A163654.P17404434252909917711.a, A007510, A007510.P12699692636498883418.a, A134797, A134797.P10926386183801791278.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163654

/-! ## A163654.P15137665884870999258

`A085434(n+1)-A068015(n+1)`
-/

namespace A163654.P15137665884870999258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085434 (n + 1) - A068015 (n + 1)

end

end A163654.P15137665884870999258

namespace A163654

/-- `A085434(n+1)-A068015(n+1)` -/
def P15137665884870999258.Spec : Prop :=
  ∀ n, P15137665884870999258.a n = A163654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15137665884870999258.correct : P15137665884870999258.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel, A163654.P15137665884870999258.a, A163654.P17404434252909917711.a, A007510, A007510.P12699692636498883418.a, A068015, A068015.P16167893793263978770.a, A085434, A085434.P6643677055624857651.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A134797, A134797.P10926386183801791278.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163654

/-! ## A163654.P11216892456282440232

`A134797(n+1)+A167277(n+1)+1`
-/

namespace A163654.P11216892456282440232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + (A167277 (n + 1) + 1)

end

end A163654.P11216892456282440232

namespace A163654

/-- `A134797(n+1)+A167277(n+1)+1` -/
def P11216892456282440232.Spec : Prop :=
  ∀ n, P11216892456282440232.a n = A163654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11216892456282440232.correct : P11216892456282440232.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel, A163654.P11216892456282440232.a, A163654.P17404434252909917711.a, A007510, A007510.P12699692636498883418.a, A134797, A134797.P10926386183801791278.a, A167277, A167277.P12308341413257393222.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163654

/-! ## A163654.P6272292296658738820

`2*A134797(n+1)-A068015(n+1)`
-/

namespace A163654.P6272292296658738820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A134797 (n + 1) - A068015 (n + 1)

end

end A163654.P6272292296658738820

namespace A163654

/-- `2*A134797(n+1)-A068015(n+1)` -/
def P6272292296658738820.Spec : Prop :=
  ∀ n, P6272292296658738820.a n = A163654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6272292296658738820.correct : P6272292296658738820.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel, A163654.P6272292296658738820.a, A163654.P17404434252909917711.a, A007510, A007510.P12699692636498883418.a, A068015, A068015.P16167893793263978770.a, A134797, A134797.P10926386183801791278.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163654

/-! ## A163654.P10274743171535234711

`Δ[2*A153478(n+1)]-A068015(n+1)`
-/

namespace A163654.P10274743171535234711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A068015 (n + 1)

end

end A163654.P10274743171535234711

namespace A163654

/-- `Δ[2*A153478(n+1)]-A068015(n+1)` -/
def P10274743171535234711.Spec : Prop :=
  ∀ n, P10274743171535234711.a n = A163654 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10274743171535234711.correct : P10274743171535234711.Spec := by
  sequence_tactic Tactics.window7_closers_references [A163654] [A163654.P10274743171535234711.f1, A163654.P10274743171535234711.a, A163654.P17404434252909917711.a] [A007510, A007510.P12699692636498883418.a, A068015, A068015.P16167893793263978770.a, A153478, A153478.P5844221331024671707.f1, A153478.P5844221331024671707.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a]

end A163654

/-! ## A163654.P13434046413252713543

`p?[A167706(n+2)]+p?[A167706(n+1)]`
-/

namespace A163654.P13434046413252713543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A163654.P13434046413252713543

namespace A163654

/-- `p?[A167706(n+2)]+p?[A167706(n+1)]` -/
def P13434046413252713543.Spec : Prop :=
  ∀ n, P13434046413252713543.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P1166194552933442670

`A134797(n+1)+A000040(A176656(n+1))`
-/

namespace A163654.P1166194552933442670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + A000040 (A176656 (n + 1)).toNat

end

end A163654.P1166194552933442670

namespace A163654

/-- `A134797(n+1)+A000040(A176656(n+1))` -/
def P1166194552933442670.Spec : Prop :=
  ∀ n, P1166194552933442670.a n = A163654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1166194552933442670.correct : P1166194552933442670.Spec := by
  intro n
  simp only [A163654, Nat.add_sub_cancel, A163654.P1166194552933442670.a, A163654.P17404434252909917711.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007510, A007510.P12699692636498883418.a, A134797, A134797.P10926386183801791278.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163654

/-! ## A163654.P4991600454589341711

`A151800(A167277(n+2))+A161165(n+1)-A001097(n+1)`
-/

namespace A163654.P4991600454589341711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A167277 (n + 2)).toNat + (A161165 (n + 1) - A001097 (n + 1))

end

end A163654.P4991600454589341711

namespace A163654

/-- `A151800(A167277(n+2))+A161165(n+1)-A001097(n+1)` -/
def P4991600454589341711.Spec : Prop :=
  ∀ n, P4991600454589341711.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P9800644286638709302

`A134797(n+1)+p?[A062729(n+1)]`
-/

namespace A163654.P9800644286638709302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163654.P9800644286638709302

namespace A163654

/-- `A134797(n+1)+p?[A062729(n+1)]` -/
def P9800644286638709302.Spec : Prop :=
  ∀ n, P9800644286638709302.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P12543818532003585665

`p?[A062729(n+1)]+p?[A062729(n+3)]`
-/

namespace A163654.P12543818532003585665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A163654.P12543818532003585665

namespace A163654

/-- `p?[A062729(n+1)]+p?[A062729(n+3)]` -/
def P12543818532003585665.Spec : Prop :=
  ∀ n, P12543818532003585665.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P9407420081981017922

`A134797(n+1)+record[A006530(A176312(n+1))]`
-/

namespace A163654.P9407420081981017922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A176312 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163654.P9407420081981017922

namespace A163654

/-- `A134797(n+1)+record[A006530(A176312(n+1))]` -/
def P9407420081981017922.Spec : Prop :=
  ∀ n, P9407420081981017922.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P15699267195470103595

`A134797(n+1)+record[A014963(A062729(n+2))]`
-/

namespace A163654.P15699267195470103595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A062729 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163654.P15699267195470103595

namespace A163654

/-- `A134797(n+1)+record[A014963(A062729(n+2))]` -/
def P15699267195470103595.Spec : Prop :=
  ∀ n, P15699267195470103595.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P6343419486659688928

`A167277(n+1)+A097362(A167277(n+2))`
-/

namespace A163654.P6343419486659688928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167277 (n + 1) + A097362 (A167277 (n + 2)).toNat

end

end A163654.P6343419486659688928

namespace A163654

/-- `A167277(n+1)+A097362(A167277(n+2))` -/
def P6343419486659688928.Spec : Prop :=
  ∀ n, P6343419486659688928.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P5804139864732490572

`A073830(∑[A068015(n+1)])-A068015(n+1)`
-/

namespace A163654.P5804139864732490572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073830 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A068015 (n + 1)

end

end A163654.P5804139864732490572

namespace A163654

/-- `A073830(∑[A068015(n+1)])-A068015(n+1)` -/
def P5804139864732490572.Spec : Prop :=
  ∀ n, P5804139864732490572.a n = A163654 (n + 1)

end A163654

/-! ## A163654.P5277362528189010661

`A005843(Δ[A153478(n+1)])-A068015(n+1)`
-/

namespace A163654.P5277362528189010661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (f1 (n + 1) - f1 n).toNat - A068015 (n + 1)

end

end A163654.P5277362528189010661

namespace A163654

/-- `A005843(Δ[A153478(n+1)])-A068015(n+1)` -/
def P5277362528189010661.Spec : Prop :=
  ∀ n, P5277362528189010661.a n = A163654 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5277362528189010661.correct : P5277362528189010661.Spec := by
  sequence_tactic Tactics.window7_closers_references [A163654] [A163654.P5277362528189010661.f1, A163654.P5277362528189010661.a, A163654.P17404434252909917711.a] [A005843, A005843.P3167286115683555970.a, A007510, A007510.P12699692636498883418.a, A068015, A068015.P16167893793263978770.a, A153478, A153478.P5844221331024671707.f1, A153478.P5844221331024671707.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a]

end A163654

/-!
# A163655: a(n) = n*(2*n^2 + 5*n + 13)/2.

The programs for A163655, the canonical program `A163655.P3896228820145787364` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163655 has offset 0).

The definition of A163655 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²+5*n+13)/2` (program `A163655.P12867711307973099707`, by `A163655.P12867711307973099707.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163655.P6186659976319253992

`ogf((10x-9x^2+5x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A163655.P6186659976319253992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -9, 5] [1, -4, 6, -4, 1] n

end

end A163655.P6186659976319253992

namespace A163655

/-- `ogf((10x-9x^2+5x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P6186659976319253992.Spec : Prop :=
  ∀ n, P6186659976319253992.a n = A163655 n

/-- Found by the tactic `generating_function`. -/
theorem P6186659976319253992.correct : P6186659976319253992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163655, Nat.add_sub_cancel, A163655.P6186659976319253992.a, A163655.P3896228820145787364.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163655

/-! ## A163655.P12867711307973099707

`n*(2*n²+5*n+13)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163655.P12867711307973099707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (2 * n ^ 2 + 5 * n + 13) : ℚ) / 2

end

end A163655.P12867711307973099707

namespace A163655

/-- `n*(2*n²+5*n+13)/2` -/
def P12867711307973099707.Spec : Prop :=
  ∀ n, P12867711307973099707.a n = (A163655 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12867711307973099707.correct : P12867711307973099707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A163655, Nat.add_sub_cancel, A163655.P12867711307973099707.a, A163655.P3896228820145787364.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A163655, Nat.add_sub_cancel, A163655.P12867711307973099707.a, A163655.P3896228820145787364.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163655

/-! ## A163655.P3896228820145787364

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=10, a(2)=31, a(3)=69`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163655

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P3896228820145787364.Spec : Prop :=
  ∀ n, P3896228820145787364.a n = A163655 n

theorem P3896228820145787364.correct : P3896228820145787364.Spec := by
  intro n
  simp only [A163655]

end A163655

/-! ## A163655.P17717502678222289804

`∑[∑[ogf((10x-9x^2+5x^3)/(1-2x+x^2))]]`
-/

namespace A163655.P17717502678222289804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -9, 5] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163655.P17717502678222289804

namespace A163655

/-- `∑[∑[ogf((10x-9x^2+5x^3)/(1-2x+x^2))]]` -/
def P17717502678222289804.Spec : Prop :=
  ∀ n, P17717502678222289804.a n = A163655 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17717502678222289804.correct : P17717502678222289804.Spec := by
  sequence_tactic Tactics.keepers_merged [A163655] [A163655.P17717502678222289804.f2, A163655.P17717502678222289804.f1, A163655.P17717502678222289804.a, A163655.P3896228820145787364.a] []

end A163655

/-! ## A163655.P4310898590981396531

`∑[∑[a(n-1)+6]]-5` with `a(0)=5, a(1)=5`
-/

namespace A163655.P4310898590981396531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 5] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 5

end

end A163655.P4310898590981396531

namespace A163655

/-- `∑[∑[a(n-1)+6]]-5` -/
def P4310898590981396531.Spec : Prop :=
  ∀ n, P4310898590981396531.a n = A163655 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4310898590981396531.correct : P4310898590981396531.Spec := by
  sequence_tactic Tactics.keepers_merged [A163655] [A163655.P4310898590981396531.f2, A163655.P4310898590981396531.f1, A163655.P4310898590981396531.a, A163655.P3896228820145787364.a] []

end A163655

/-! ## A163655.P17886405690191965095

`A163673(n)-n`
-/

namespace A163655.P17886405690191965095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163673 n - (n : ℤ)

end

end A163655.P17886405690191965095

namespace A163655

/-- `A163673(n)-n` -/
def P17886405690191965095.Spec : Prop :=
  ∀ n, P17886405690191965095.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17886405690191965095.correct : P17886405690191965095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P17886405690191965095.a, A163655.P3896228820145787364.a] [A163673, A163673.P16883461114431550399.a]

end A163655

/-! ## A163655.P2519349411659622215

`A163661(n)-2*n`
-/

namespace A163655.P2519349411659622215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163661 n - (2 * n : ℤ)

end

end A163655.P2519349411659622215

namespace A163655

/-- `A163661(n)-2*n` -/
def P2519349411659622215.Spec : Prop :=
  ∀ n, P2519349411659622215.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2519349411659622215.correct : P2519349411659622215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P2519349411659622215.a, A163655.P3896228820145787364.a] [A163661, A163661.P10068493561119576264.a]

end A163655

/-! ## A163655.P17738085584860581667

`A163675(n)-3*n`
-/

namespace A163655.P17738085584860581667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163675 n - (3 * n : ℤ)

end

end A163655.P17738085584860581667

namespace A163655

/-- `A163675(n)-3*n` -/
def P17738085584860581667.Spec : Prop :=
  ∀ n, P17738085584860581667.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17738085584860581667.correct : P17738085584860581667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P17738085584860581667.a, A163655.P3896228820145787364.a] [A163675, A163675.P11454917303674658960.a]

end A163655

/-! ## A163655.P12552099967859430869

`A302906(n)+n^3`
-/

namespace A163655.P12552099967859430869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302906 n + (n ^ 3 : ℤ)

end

end A163655.P12552099967859430869

namespace A163655

/-- `A302906(n)+n^3` -/
def P12552099967859430869.Spec : Prop :=
  ∀ n, P12552099967859430869.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12552099967859430869.correct : P12552099967859430869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P12552099967859430869.a, A163655.P3896228820145787364.a] [A302906, A302906.P8000708644831065369.a]

end A163655

/-! ## A163655.P4169786692023732932

`A059845(n)+A027444(n)`
-/

namespace A163655.P4169786692023732932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059845 n + A027444 n

end

end A163655.P4169786692023732932

namespace A163655

/-- `A059845(n)+A027444(n)` -/
def P4169786692023732932.Spec : Prop :=
  ∀ n, P4169786692023732932.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4169786692023732932.correct : P4169786692023732932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P4169786692023732932.a, A163655.P3896228820145787364.a] [A027444, A027444.P13486811862535796769.a, A059845, A059845.P15675369638031481018.a]

end A163655

/-! ## A163655.P12831146458569691396

`A059270(n)+A028560(n)`
-/

namespace A163655.P12831146458569691396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A028560 n

end

end A163655.P12831146458569691396

namespace A163655

/-- `A059270(n)+A028560(n)` -/
def P12831146458569691396.Spec : Prop :=
  ∀ n, P12831146458569691396.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12831146458569691396.correct : P12831146458569691396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P12831146458569691396.a, A163655.P3896228820145787364.a] [A028560, A028560.P2309686278855513759.a, A059270, A059270.P10030755250085824300.a]

end A163655

/-! ## A163655.P5615314478667734647

`A140672(n)+A011379(n)`
-/

namespace A163655.P5615314478667734647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140672 n + A011379 n

end

end A163655.P5615314478667734647

namespace A163655

/-- `A140672(n)+A011379(n)` -/
def P5615314478667734647.Spec : Prop :=
  ∀ n, P5615314478667734647.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5615314478667734647.correct : P5615314478667734647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P5615314478667734647.a, A163655.P3896228820145787364.a] [A011379, A011379.P13170028565952122956.a, A140672, A140672.P2570596255617575964.a]

end A163655

/-! ## A163655.P1278651401722612689

`A147656(n)+A028557(n)`
-/

namespace A163655.P1278651401722612689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147656 n + A028557 n

end

end A163655.P1278651401722612689

namespace A163655

/-- `A147656(n)+A028557(n)` -/
def P1278651401722612689.Spec : Prop :=
  ∀ n, P1278651401722612689.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1278651401722612689.correct : P1278651401722612689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P1278651401722612689.a, A163655.P3896228820145787364.a] [A028557, A028557.P14629390258788046737.a, A147656, A147656.P10187990946585285587.a]

end A163655

/-! ## A163655.P2236135398526658993

`A155965(n)+A028895(n)`
-/

namespace A163655.P2236135398526658993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155965 n + A028895 n

end

end A163655.P2236135398526658993

namespace A163655

/-- `A155965(n)+A028895(n)` -/
def P2236135398526658993.Spec : Prop :=
  ∀ n, P2236135398526658993.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2236135398526658993.correct : P2236135398526658993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P2236135398526658993.a, A163655.P3896228820145787364.a] [A028895, A028895.P13551597639118349483.a, A155965, A155965.P4744673239626898850.a]

end A163655

/-! ## A163655.P15061105121404739105

`A131874(n)+A083074(n)`
-/

namespace A163655.P15061105121404739105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131874 n + A083074 n

end

end A163655.P15061105121404739105

namespace A163655

/-- `A131874(n)+A083074(n)` -/
def P15061105121404739105.Spec : Prop :=
  ∀ n, P15061105121404739105.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15061105121404739105.correct : P15061105121404739105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P15061105121404739105.a, A163655.P3896228820145787364.a] [A083074, A083074.P14700976878568610308.a, A131874, A131874.P4958903479805609144.a]

end A163655

/-! ## A163655.P12403875396431948819

`A211013(n)+A007531(n)`
-/

namespace A163655.P12403875396431948819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211013 n + A007531 n

end

end A163655.P12403875396431948819

namespace A163655

/-- `A211013(n)+A007531(n)` -/
def P12403875396431948819.Spec : Prop :=
  ∀ n, P12403875396431948819.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12403875396431948819.correct : P12403875396431948819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P12403875396431948819.a, A163655.P3896228820145787364.a] [A007531, A007531.P15538264737483534371.a, A211013, A211013.P8757857130538096310.a]

end A163655

/-! ## A163655.P978835810740953756

`A140673(n)+A085490(n)`
-/

namespace A163655.P978835810740953756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140673 n + A085490 n

end

end A163655.P978835810740953756

namespace A163655

/-- `A140673(n)+A085490(n)` -/
def P978835810740953756.Spec : Prop :=
  ∀ n, P978835810740953756.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P978835810740953756.correct : P978835810740953756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P978835810740953756.a, A163655.P3896228820145787364.a] [A085490, A085490.P10919642999791457831.a, A140673, A140673.P2699349939488236431.a]

end A163655

/-! ## A163655.P6548714965549590780

`A198017(n)+A062158(n)`
-/

namespace A163655.P6548714965549590780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198017 n + A062158 n

end

end A163655.P6548714965549590780

namespace A163655

/-- `A198017(n)+A062158(n)` -/
def P6548714965549590780.Spec : Prop :=
  ∀ n, P6548714965549590780.a n = A163655 n

end A163655

/-! ## A163655.P10279714274995011144

`A279895(n)+A034262(n)`
-/

namespace A163655.P10279714274995011144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279895 n + A034262 n

end

end A163655.P10279714274995011144

namespace A163655

/-- `A279895(n)+A034262(n)` -/
def P10279714274995011144.Spec : Prop :=
  ∀ n, P10279714274995011144.a n = A163655 n

end A163655

/-! ## A163655.P16404912820297108407

`A270867(n)+A046691(n)`
-/

namespace A163655.P16404912820297108407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270867 n + A046691 n

end

end A163655.P16404912820297108407

namespace A163655

/-- `A270867(n)+A046691(n)` -/
def P16404912820297108407.Spec : Prop :=
  ∀ n, P16404912820297108407.a n = A163655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16404912820297108407.correct : P16404912820297108407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163655] [A163655.P16404912820297108407.a, A163655.P3896228820145787364.a] [A046691, A046691.P4440521238781218067.a, A270867, A270867.P787811205969112274.a]

end A163655

/-!
# A163656: Arithmetic mean of the n-th and (n+1)st twin prime member A001097.

The programs for A163656, the canonical program `A163656.P4894159743890306166` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163656 has offset 1).

The definition of A163656 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001097, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163656.P4894159743890306166

`(A001097(n+1)+A001097(n+2))/2`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A163656

/-- `(A001097(n+1)+A001097(n+2))/2` -/
def P4894159743890306166.Spec : Prop :=
  ∀ n, P4894159743890306166.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P18095028439547565120

`A280968(n+1)/2`
-/

namespace A163656.P18095028439547565120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280968 (n + 1) : ℚ) / 2

end

end A163656.P18095028439547565120

namespace A163656

/-- `A280968(n+1)/2` -/
def P18095028439547565120.Spec : Prop :=
  ∀ n, P18095028439547565120.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P431693703330923526

`A096281((n+1)%(n+1)²+1)/2`
-/

namespace A163656.P431693703330923526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 ((n + 1) % (n + 1) ^ 2 + 1) : ℚ) / 2

end

end A163656.P431693703330923526

namespace A163656

/-- `A096281((n+1)%(n+1)²+1)/2` -/
def P431693703330923526.Spec : Prop :=
  ∀ n, P431693703330923526.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P16514756748718091474

`ceil((A096281(n+2)+n/(n+1))/2)-1`
-/

namespace A163656.P16514756748718091474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A096281 (n + 2) : ℚ) + (n : ℚ) / (n + 1 : ℚ)) / 2⌉ - 1

end

end A163656.P16514756748718091474

namespace A163656

/-- `ceil((A096281(n+2)+n/(n+1))/2)-1` -/
def P16514756748718091474.Spec : Prop :=
  ∀ n, P16514756748718091474.a n = A163656 (n + 1)

end A163656

/-! ## A163656.P18096242780060364714

`A096281(A065475(n+1))/2`
-/

namespace A163656.P18096242780060364714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A065475 (n + 1)).toNat : ℚ) / 2

end

end A163656.P18096242780060364714

namespace A163656

/-- `A096281(A065475(n+1))/2` -/
def P18096242780060364714.Spec : Prop :=
  ∀ n, P18096242780060364714.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P1138547564861459392

`A096281(A181440(n+2))/2`
-/

namespace A163656.P1138547564861459392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A181440 (n + 2)).toNat : ℚ) / 2

end

end A163656.P1138547564861459392

namespace A163656

/-- `A096281(A181440(n+2))/2` -/
def P1138547564861459392.Spec : Prop :=
  ∀ n, P1138547564861459392.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P7286944970935574641

`A096281(A184985(n+2))/2`
-/

namespace A163656.P7286944970935574641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A184985 (n + 2)).toNat : ℚ) / 2

end

end A163656.P7286944970935574641

namespace A163656

/-- `A096281(A184985(n+2))/2` -/
def P7286944970935574641.Spec : Prop :=
  ∀ n, P7286944970935574641.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P1107542312663109455

`A096281(A040000(n)+n)/2`
-/

namespace A163656.P1107542312663109455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A040000 n + (n : ℤ)).toNat : ℚ) / 2

end

end A163656.P1107542312663109455

namespace A163656

/-- `A096281(A040000(n)+n)/2` -/
def P1107542312663109455.Spec : Prop :=
  ∀ n, P1107542312663109455.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P11855465025237699012

`A096281(A103517(n)-n)/2`
-/

namespace A163656.P11855465025237699012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A103517 n - (n : ℤ)).toNat : ℚ) / 2

end

end A163656.P11855465025237699012

namespace A163656

/-- `A096281(A103517(n)-n)/2` -/
def P11855465025237699012.Spec : Prop :=
  ∀ n, P11855465025237699012.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P2199769080431794755

`A096281(ceil(sqrt(A028387(n))))/2`
-/

namespace A163656.P2199769080431794755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 ⌈Real.sqrt (A028387 n : ℝ)⌉.toNat : ℚ) / 2

end

end A163656.P2199769080431794755

namespace A163656

/-- `A096281(ceil(sqrt(A028387(n))))/2` -/
def P2199769080431794755.Spec : Prop :=
  ∀ n, P2199769080431794755.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P612295795905230767

`(A096281(n+2)-A000038(n))/2`
-/

namespace A163656.P612295795905230767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (n + 2) - A000038 n : ℚ) / 2

end

end A163656.P612295795905230767

namespace A163656

/-- `(A096281(n+2)-A000038(n))/2` -/
def P612295795905230767.Spec : Prop :=
  ∀ n, P612295795905230767.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P15334612632879509327

`(A265760(n+2)+A077800(n+2))/2`
-/

namespace A163656.P15334612632879509327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A265760 (n + 2) + A077800 (n + 2) : ℚ) / 2

end

end A163656.P15334612632879509327

namespace A163656

/-- `(A265760(n+2)+A077800(n+2))/2` -/
def P15334612632879509327.Spec : Prop :=
  ∀ n, P15334612632879509327.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P18332505494533699869

`A171821(n+2)+Δ[A171821(n+2)/2]`
-/

namespace A163656.P18332505494533699869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171821 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171821 (n + 2) : ℚ) + (f1 (n + 1) - f1 n)

end

end A163656.P18332505494533699869

namespace A163656

/-- `A171821(n+2)+Δ[A171821(n+2)/2]` -/
def P18332505494533699869.Spec : Prop :=
  ∀ n, P18332505494533699869.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P17164358520630575345

`record[A096281(A052938(n))/2]`
-/

namespace A163656.P17164358520630575345
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096281 (A052938 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163656.P17164358520630575345

namespace A163656

/-- `record[A096281(A052938(n))/2]` -/
def P17164358520630575345.Spec : Prop :=
  ∀ n, P17164358520630575345.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P5597110006917636474

`∩[A096281(n+1), A103288(n+1)]/2`
-/

namespace A163656.P5597110006917636474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103288 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163656.P5597110006917636474

namespace A163656

/-- `∩[A096281(n+1), A103288(n+1)]/2` -/
def P5597110006917636474.Spec : Prop :=
  ∀ n, P5597110006917636474.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P17156522663717612940

`∩[A096281(n+1), A177085(n+1)]/2`
-/

namespace A163656.P17156522663717612940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177085 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163656.P17156522663717612940

namespace A163656

/-- `∩[A096281(n+1), A177085(n+1)]/2` -/
def P17156522663717612940.Spec : Prop :=
  ∀ n, P17156522663717612940.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P17424376889940458110

`∩[A096281(n+1), A243937(n+1)]/2`
-/

namespace A163656.P17424376889940458110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243937 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163656.P17424376889940458110

namespace A163656

/-- `∩[A096281(n+1), A243937(n+1)]/2` -/
def P17424376889940458110.Spec : Prop :=
  ∀ n, P17424376889940458110.a n = (A163656 (n + 1) : ℚ)

end A163656

/-! ## A163656.P4777644733549690699

`A001281(A280968(n+1))`
-/

namespace A163656.P4777644733549690699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A280968 (n + 1)).toNat

end

end A163656.P4777644733549690699

namespace A163656

/-- `A001281(A280968(n+1))` -/
def P4777644733549690699.Spec : Prop :=
  ∀ n, P4777644733549690699.a n = A163656 (n + 1)

end A163656

/-! ## A163656.P8138006749682590534

`A300293(A096281(n+2))`
-/

namespace A163656.P8138006749682590534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300293 (A096281 (n + 2)).toNat

end

end A163656.P8138006749682590534

namespace A163656

/-- `A300293(A096281(n+2))` -/
def P8138006749682590534.Spec : Prop :=
  ∀ n, P8138006749682590534.a n = A163656 (n + 1)

end A163656

/-! ## A163656.P17932690215864389361

`A029578(A171821(n+2)+A171821(n+3))`
-/

namespace A163656.P17932690215864389361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A171821 (n + 2) + A171821 (n + 3)).toNat

end

end A163656.P17932690215864389361

namespace A163656

/-- `A029578(A171821(n+2)+A171821(n+3))` -/
def P17932690215864389361.Spec : Prop :=
  ∀ n, P17932690215864389361.a n = A163656 (n + 1)

end A163656

/-!
# A163657: Triangle T(m,n) = 2*m*n + m + n + 8 read by rows.

The programs for A163657, the canonical program `A163657.P12720512025270475605` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163657 has offset 1).

The definition of A163657 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1+8` (program `A163657.P12720512025270475605`, by `A163657.P12720512025270475605.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163657.P12720512025270475605

`2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1+8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163657

/-- `2*(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1+8` -/
def P12720512025270475605.Spec : Prop :=
  ∀ n, (P12720512025270475605.a n : ℤ) = A163657 (n + 1)

theorem P12720512025270475605.correct : P12720512025270475605.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel]

end A163657

/-! ## A163657.P10415735480913012152

`A163672(C(row(n)+1, 2)+col(n)+1)+1`
-/

namespace A163657.P10415735480913012152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163672 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) + 1

end

end A163657.P10415735480913012152

namespace A163657

/-- `A163672(C(row(n)+1, 2)+col(n)+1)+1` -/
def P10415735480913012152.Spec : Prop :=
  ∀ n, P10415735480913012152.a n = A163657 (n + 1)

end A163657

/-! ## A163657.P15491667640064972099

`A163672(1+n)+1`
-/

namespace A163657.P15491667640064972099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163672 (1 + n) + 1

end

end A163657.P15491667640064972099

namespace A163657

/-- `A163672(1+n)+1` -/
def P15491667640064972099.Spec : Prop :=
  ∀ n, P15491667640064972099.a n = A163657 (n + 1)

end A163657

/-! ## A163657.P16212527677246698252

`A163652(1+n)+2`
-/

namespace A163657.P16212527677246698252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163652 (1 + n) + 2

end

end A163657.P16212527677246698252

namespace A163657

/-- `A163652(1+n)+2` -/
def P16212527677246698252.Spec : Prop :=
  ∀ n, P16212527677246698252.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16212527677246698252.correct : P16212527677246698252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P16212527677246698252.a, A163657.P12720512025270475605.a] [A163652, A163652.P14560044892926155095.a]

end A163657

/-! ## A163657.P3314903795406110111

`A163674(1+n)-1`
-/

namespace A163657.P3314903795406110111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163674 (1 + n) - 1

end

end A163657.P3314903795406110111

namespace A163657

/-- `A163674(1+n)-1` -/
def P3314903795406110111.Spec : Prop :=
  ∀ n, P3314903795406110111.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3314903795406110111.correct : P3314903795406110111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P3314903795406110111.a, A163657.P12720512025270475605.a] [A163674, A163674.P13425160265099091409.a]

end A163657

/-! ## A163657.P9615402327811935692

`A154631(n+1)+3`
-/

namespace A163657.P9615402327811935692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154631 (n + 1) + 3

end

end A163657.P9615402327811935692

namespace A163657

/-- `A154631(n+1)+3` -/
def P9615402327811935692.Spec : Prop :=
  ∀ n, P9615402327811935692.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9615402327811935692.correct : P9615402327811935692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P9615402327811935692.a, A163657.P12720512025270475605.a] [A154631, A154631.P13348714221072917018.a, A154685, A154685.P15243887039204204434.a]

end A163657

/-! ## A163657.P892021687146209901

`A155704(n+1)-2`
-/

namespace A163657.P892021687146209901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155704 (n + 1) - 2

end

end A163657.P892021687146209901

namespace A163657

/-- `A155704(n+1)-2` -/
def P892021687146209901.Spec : Prop :=
  ∀ n, P892021687146209901.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P892021687146209901.correct : P892021687146209901.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P892021687146209901.a, A163657.P12720512025270475605.a, A155704, A155704.P8650019513373998533.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P15340049719653177311

`A154685(n+1)+4`
-/

namespace A163657.P15340049719653177311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) + 4

end

end A163657.P15340049719653177311

namespace A163657

/-- `A154685(n+1)+4` -/
def P15340049719653177311.Spec : Prop :=
  ∀ n, P15340049719653177311.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15340049719653177311.correct : P15340049719653177311.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P15340049719653177311.a, A163657.P12720512025270475605.a, A154685, A154685.P15243887039204204434.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P3723328739664283463

`A154681(n+1)+5`
-/

namespace A163657.P3723328739664283463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) + 5

end

end A163657.P3723328739664283463

namespace A163657

/-- `A154681(n+1)+5` -/
def P3723328739664283463.Spec : Prop :=
  ∀ n, P3723328739664283463.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3723328739664283463.correct : P3723328739664283463.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P3723328739664283463.a, A163657.P12720512025270475605.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P4503507354453854586

`A155705(n+1)+6`
-/

namespace A163657.P4503507354453854586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + 6

end

end A163657.P4503507354453854586

namespace A163657

/-- `A155705(n+1)+6` -/
def P4503507354453854586.Spec : Prop :=
  ∀ n, P4503507354453854586.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4503507354453854586.correct : P4503507354453854586.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P4503507354453854586.a, A163657.P12720512025270475605.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P16939763483021768892

`A144650(n+1)+7`
-/

namespace A163657.P16939763483021768892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) + 7

end

end A163657.P16939763483021768892

namespace A163657

/-- `A144650(n+1)+7` -/
def P16939763483021768892.Spec : Prop :=
  ∀ n, P16939763483021768892.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16939763483021768892.correct : P16939763483021768892.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P16939763483021768892.a, A163657.P12720512025270475605.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P11312410149125278631

`A083487(n+1)+8`
-/

namespace A163657.P11312410149125278631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) + 8

end

end A163657.P11312410149125278631

namespace A163657

/-- `A083487(n+1)+8` -/
def P11312410149125278631.Spec : Prop :=
  ∀ n, P11312410149125278631.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11312410149125278631.correct : P11312410149125278631.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P11312410149125278631.a, A163657.P12720512025270475605.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P8686472092396493779

`A144562(n+1)+9`
-/

namespace A163657.P8686472092396493779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + 9

end

end A163657.P8686472092396493779

namespace A163657

/-- `A144562(n+1)+9` -/
def P8686472092396493779.Spec : Prop :=
  ∀ n, P8686472092396493779.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8686472092396493779.correct : P8686472092396493779.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P8686472092396493779.a, A163657.P12720512025270475605.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P16579515260204852401

`A155546(n+1)+13`
-/

namespace A163657.P16579515260204852401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (n + 1) + 13

end

end A163657.P16579515260204852401

namespace A163657

/-- `A155546(n+1)+13` -/
def P16579515260204852401.Spec : Prop :=
  ∀ n, P16579515260204852401.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16579515260204852401.correct : P16579515260204852401.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P16579515260204852401.a, A163657.P12720512025270475605.a, A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P7909551035284267264

`A000027(A155550(n+1)+8)+6`
-/

namespace A163657.P7909551035284267264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A155550 (n + 1) + 8).toNat + 6

end

end A163657.P7909551035284267264

namespace A163657

/-- `A000027(A155550(n+1)+8)+6` -/
def P7909551035284267264.Spec : Prop :=
  ∀ n, P7909551035284267264.a n = A163657 (n + 1)

end A163657

/-! ## A163657.P9645698179755401678

`A155151(n+1)-A155550(n+1)`
-/

namespace A163657.P9645698179755401678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - A155550 (n + 1)

end

end A163657.P9645698179755401678

namespace A163657

/-- `A155151(n+1)-A155550(n+1)` -/
def P9645698179755401678.Spec : Prop :=
  ∀ n, P9645698179755401678.a n = A163657 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9645698179755401678.correct : P9645698179755401678.Spec := by
  intro n
  simp only [A163657, Nat.add_sub_cancel, A163657.P9645698179755401678.a, A163657.P12720512025270475605.a, A155151, A155151.P14048722157311829906.a, A155550, A155550.P8821418468961937899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163657

/-! ## A163657.P10334558807527093952

`A172292(n+1)-A144670(n+1)`
-/

namespace A163657.P10334558807527093952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A144670 (n + 1)

end

end A163657.P10334558807527093952

namespace A163657

/-- `A172292(n+1)-A144670(n+1)` -/
def P10334558807527093952.Spec : Prop :=
  ∀ n, P10334558807527093952.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10334558807527093952.correct : P10334558807527093952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P10334558807527093952.a, A163657.P12720512025270475605.a] [A144670, A144670.P15519066857371879371.a, A172292, A172292.P15210621315686720524.a, A324937, A324937.P12117470399023503512.a]

end A163657

/-! ## A163657.P17004156819736190046

`A163676(n+1)-A155551(n+1)`
-/

namespace A163657.P17004156819736190046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) - A155551 (n + 1)

end

end A163657.P17004156819736190046

namespace A163657

/-- `A163676(n+1)-A155551(n+1)` -/
def P17004156819736190046.Spec : Prop :=
  ∀ n, P17004156819736190046.a n = A163657 (n + 1)

end A163657

/-! ## A163657.P991778477879544843

`A155151(n+1)-(A144670(n+1)+1)`
-/

namespace A163657.P991778477879544843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - (A144670 (n + 1) + 1)

end

end A163657.P991778477879544843

namespace A163657

/-- `A155151(n+1)-(A144670(n+1)+1)` -/
def P991778477879544843.Spec : Prop :=
  ∀ n, P991778477879544843.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P991778477879544843.correct : P991778477879544843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P991778477879544843.a, A163657.P12720512025270475605.a] [A144670, A144670.P15519066857371879371.a, A155151, A155151.P14048722157311829906.a, A324937, A324937.P12117470399023503512.a]

end A163657

/-! ## A163657.P14736407292182300757

`A155156(n+1)+1-A144670(n+1)`
-/

namespace A163657.P14736407292182300757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) + (1 - A144670 (n + 1))

end

end A163657.P14736407292182300757

namespace A163657

/-- `A155156(n+1)+1-A144670(n+1)` -/
def P14736407292182300757.Spec : Prop :=
  ∀ n, P14736407292182300757.a n = A163657 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14736407292182300757.correct : P14736407292182300757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163657] [A163657.P14736407292182300757.a, A163657.P12720512025270475605.a] [A144670, A144670.P15519066857371879371.a, A155156, A155156.P11088672852986007837.a, A324937, A324937.P12117470399023503512.a]

end A163657

/-!
# A163659: L.g.f.: Sum_{n>=1} a(n)*x^n/n = log(S(x)/x) where S(x) is the g.f. of Stern's diatomic series (A002487).

The programs for A163659, the canonical program `A163659.P14378206319616432805` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163659 has offset 1).

The definition of A163659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163659.P18293603941685640856

`A061347(n+1)*xor(n, n+1)`
-/

namespace A163659.P18293603941685640856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061347 (n + 1) * (Nat.xor n (n + 1) : ℤ)

end

end A163659.P18293603941685640856

namespace A163659

/-- `A061347(n+1)*xor(n, n+1)` -/
def P18293603941685640856.Spec : Prop :=
  ∀ n, P18293603941685640856.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P14378206319616432805

`A038712(n+1)*A061347(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163659

/-- `A038712(n+1)*A061347(n+1)` -/
def P14378206319616432805.Spec : Prop :=
  ∀ n, P14378206319616432805.a n = A163659 (n + 1)

theorem P14378206319616432805.correct : P14378206319616432805.Spec := by
  intro n
  simp only [A163659, Nat.add_sub_cancel]

end A163659

/-! ## A163659.P3798701463909974745

`(A118830(2*(n+1))-1)*A061347(n+1)`
-/

namespace A163659.P3798701463909974745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A118830 (2 * (n + 1)) - 1) * A061347 (n + 1)

end

end A163659.P3798701463909974745

namespace A163659

/-- `(A118830(2*(n+1))-1)*A061347(n+1)` -/
def P3798701463909974745.Spec : Prop :=
  ∀ n, P3798701463909974745.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P9456593968588442805

`A000203(2^val(n+1, 2))*A061347(n+1)`
-/

namespace A163659.P9456593968588442805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 ^ SequenceMachineLib.valuation (n + 1) 2) * A061347 (n + 1)

end

end A163659.P9456593968588442805

namespace A163659

/-- `A000203(2^val(n+1, 2))*A061347(n+1)` -/
def P9456593968588442805.Spec : Prop :=
  ∀ n, P9456593968588442805.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P6212774196617392178

`∑{d}[n+1, A046913(#)*A349343((n+1)/#)]`
-/

namespace A163659.P6212774196617392178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046913 d * A349343 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A163659.P6212774196617392178

namespace A163659

/-- `∑{d}[n+1, A046913(#)*A349343((n+1)/#)]` -/
def P6212774196617392178.Spec : Prop :=
  ∀ n, P6212774196617392178.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P5002701479233491589

`∑{d}[n+1, A061347(#)*A099894((n+1)/#-1)]`
-/

namespace A163659.P5002701479233491589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A061347 d * A099894 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A163659.P5002701479233491589

namespace A163659

/-- `∑{d}[n+1, A061347(#)*A099894((n+1)/#-1)]` -/
def P5002701479233491589.Spec : Prop :=
  ∀ n, P5002701479233491589.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P10598994594566662582

`A000203(A006519(n+1))*A061347(n+1)`
-/

namespace A163659.P10598994594566662582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A006519 (n + 1)).toNat * A061347 (n + 1)

end

end A163659.P10598994594566662582

namespace A163659

/-- `A000203(A006519(n+1))*A061347(n+1)` -/
def P10598994594566662582.Spec : Prop :=
  ∀ n, P10598994594566662582.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P4964978453387509989

`A038712(n+1)*A237649(A038500(n+1))`
-/

namespace A163659.P4964978453387509989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038712 (n + 1) * A237649 (A038500 (n + 1)).toNat

end

end A163659.P4964978453387509989

namespace A163659

/-- `A038712(n+1)*A237649(A038500(n+1))` -/
def P4964978453387509989.Spec : Prop :=
  ∀ n, P4964978453387509989.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P349707417024452165

`A061347(n+1)/A116607(A000265(n+1))*A116607(n+1)`
-/

namespace A163659.P349707417024452165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061347 (n + 1) : ℚ) / (A116607 (A000265 (n + 1)).toNat : ℚ) * (A116607 (n + 1) : ℚ)

end

end A163659.P349707417024452165

namespace A163659

/-- `A061347(n+1)/A116607(A000265(n+1))*A116607(n+1)` -/
def P349707417024452165.Spec : Prop :=
  ∀ n, P349707417024452165.a n = (A163659 (n + 1) : ℚ)

end A163659

/-! ## A163659.P4504648602612402810

`A057079(2*n)*A135481(2*n+1)`
-/

namespace A163659.P4504648602612402810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (2 * n) * A135481 (2 * n + 1)

end

end A163659.P4504648602612402810

namespace A163659

/-- `A057079(2*n)*A135481(2*n+1)` -/
def P4504648602612402810.Spec : Prop :=
  ∀ n, P4504648602612402810.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P1406716655521695026

`(A006519(2*(n+1))-1)*A061347(n+1)`
-/

namespace A163659.P1406716655521695026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006519 (2 * (n + 1)) - 1) * A061347 (n + 1)

end

end A163659.P1406716655521695026

namespace A163659

/-- `(A006519(2*(n+1))-1)*A061347(n+1)` -/
def P1406716655521695026.Spec : Prop :=
  ∀ n, P1406716655521695026.a n = A163659 (n + 1)

end A163659

/-! ## A163659.P7861378047840289858

`(A079343(2*n+1)-A079343(2*n))*A135481(2*n+1)`
-/

namespace A163659.P7861378047840289858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079343 (2 * n + 1) - A079343 (2 * n)) * A135481 (2 * n + 1)

end

end A163659.P7861378047840289858

namespace A163659

/-- `(A079343(2*n+1)-A079343(2*n))*A135481(2*n+1)` -/
def P7861378047840289858.Spec : Prop :=
  ∀ n, P7861378047840289858.a n = A163659 (n + 1)

end A163659

/-!
# A163661: a(n) = n*(2*n^2 + 5*n + 17)/2.

The programs for A163661, the canonical program `A163661.P10068493561119576264` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163661 has offset 0).

The definition of A163661 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²+5*n+17)/2` (program `A163661.P8246845870686055414`, by `A163661.P8246845870686055414.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163661.P12303292040505392600

`ogf((12x-13x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A163661.P12303292040505392600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, -13, 7] [1, -4, 6, -4, 1] n

end

end A163661.P12303292040505392600

namespace A163661

/-- `ogf((12x-13x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12303292040505392600.Spec : Prop :=
  ∀ n, P12303292040505392600.a n = A163661 n

/-- Found by the tactic `generating_function`. -/
theorem P12303292040505392600.correct : P12303292040505392600.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163661, Nat.add_sub_cancel, A163661.P12303292040505392600.a, A163661.P10068493561119576264.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163661

/-! ## A163661.P8246845870686055414

`n*(2*n²+5*n+17)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163661.P8246845870686055414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (2 * n ^ 2 + 5 * n + 17) : ℚ) / 2

end

end A163661.P8246845870686055414

namespace A163661

/-- `n*(2*n²+5*n+17)/2` -/
def P8246845870686055414.Spec : Prop :=
  ∀ n, P8246845870686055414.a n = (A163661 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8246845870686055414.correct : P8246845870686055414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A163661, Nat.add_sub_cancel, A163661.P8246845870686055414.a, A163661.P10068493561119576264.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A163661, Nat.add_sub_cancel, A163661.P8246845870686055414.a, A163661.P10068493561119576264.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163661

/-! ## A163661.P10068493561119576264

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=12, a(2)=35, a(3)=75`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163661

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P10068493561119576264.Spec : Prop :=
  ∀ n, P10068493561119576264.a n = A163661 n

theorem P10068493561119576264.correct : P10068493561119576264.Spec := by
  intro n
  simp only [A163661]

end A163661

/-! ## A163661.P5487007577709363334

`A163655(n)+2*n`
-/

namespace A163661.P5487007577709363334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163655 n + (2 * n : ℤ)

end

end A163661.P5487007577709363334

namespace A163661

/-- `A163655(n)+2*n` -/
def P5487007577709363334.Spec : Prop :=
  ∀ n, P5487007577709363334.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5487007577709363334.correct : P5487007577709363334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P5487007577709363334.a, A163661.P10068493561119576264.a] [A163655, A163655.P3896228820145787364.a]

end A163661

/-! ## A163661.P7534464665605038525

`∑[∑[a(n-1)+6]]-7` with `a(0)=7, a(1)=5`
-/

namespace A163661.P7534464665605038525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7, 5] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 7

end

end A163661.P7534464665605038525

namespace A163661

/-- `∑[∑[a(n-1)+6]]-7` -/
def P7534464665605038525.Spec : Prop :=
  ∀ n, P7534464665605038525.a n = A163661 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7534464665605038525.correct : P7534464665605038525.Spec := by
  sequence_tactic Tactics.keepers_merged [A163661] [A163661.P7534464665605038525.f2, A163661.P7534464665605038525.f1, A163661.P7534464665605038525.a, A163661.P10068493561119576264.a] []

end A163661

/-! ## A163661.P9896716279157486522

`A163673(n)+n`
-/

namespace A163661.P9896716279157486522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163673 n + (n : ℤ)

end

end A163661.P9896716279157486522

namespace A163661

/-- `A163673(n)+n` -/
def P9896716279157486522.Spec : Prop :=
  ∀ n, P9896716279157486522.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9896716279157486522.correct : P9896716279157486522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P9896716279157486522.a, A163661.P10068493561119576264.a] [A163673, A163673.P16883461114431550399.a]

end A163661

/-! ## A163661.P16094935108083883852

`A163675(n)-n`
-/

namespace A163661.P16094935108083883852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163675 n - (n : ℤ)

end

end A163661.P16094935108083883852

namespace A163661

/-- `A163675(n)-n` -/
def P16094935108083883852.Spec : Prop :=
  ∀ n, P16094935108083883852.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16094935108083883852.correct : P16094935108083883852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P16094935108083883852.a, A163661.P10068493561119576264.a] [A163675, A163675.P11454917303674658960.a]

end A163661

/-! ## A163661.P15783054203585458026

`A059270(n)+A028566(n)`
-/

namespace A163661.P15783054203585458026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A028566 n

end

end A163661.P15783054203585458026

namespace A163661

/-- `A059270(n)+A028566(n)` -/
def P15783054203585458026.Spec : Prop :=
  ∀ n, P15783054203585458026.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15783054203585458026.correct : P15783054203585458026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P15783054203585458026.a, A163661.P10068493561119576264.a] [A028566, A028566.P16217811333001459457.a, A059270, A059270.P10030755250085824300.a]

end A163661

/-! ## A163661.P2095809486319128032

`A140674(n)+A011379(n)`
-/

namespace A163661.P2095809486319128032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140674 n + A011379 n

end

end A163661.P2095809486319128032

namespace A163661

/-- `A140674(n)+A011379(n)` -/
def P2095809486319128032.Spec : Prop :=
  ∀ n, P2095809486319128032.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2095809486319128032.correct : P2095809486319128032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P2095809486319128032.a, A163661.P10068493561119576264.a] [A011379, A011379.P13170028565952122956.a, A140674, A140674.P14003363985059273217.a]

end A163661

/-! ## A163661.P4524336494121435864

`A140673(n)+A027444(n)`
-/

namespace A163661.P4524336494121435864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140673 n + A027444 n

end

end A163661.P4524336494121435864

namespace A163661

/-- `A140673(n)+A027444(n)` -/
def P4524336494121435864.Spec : Prop :=
  ∀ n, P4524336494121435864.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4524336494121435864.correct : P4524336494121435864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P4524336494121435864.a, A163661.P10068493561119576264.a] [A027444, A027444.P13486811862535796769.a, A140673, A140673.P2699349939488236431.a]

end A163661

/-! ## A163661.P9892929964287536221

`A147656(n)+A028563(n)`
-/

namespace A163661.P9892929964287536221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147656 n + A028563 n

end

end A163661.P9892929964287536221

namespace A163661

/-- `A147656(n)+A028563(n)` -/
def P9892929964287536221.Spec : Prop :=
  ∀ n, P9892929964287536221.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9892929964287536221.correct : P9892929964287536221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P9892929964287536221.a, A163661.P10068493561119576264.a] [A028563, A028563.P15186121141906373506.a, A147656, A147656.P10187990946585285587.a]

end A163661

/-! ## A163661.P12867143789064107217

`A131874(n)+A062158(n)`
-/

namespace A163661.P12867143789064107217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131874 n + A062158 n

end

end A163661.P12867143789064107217

namespace A163661

/-- `A131874(n)+A062158(n)` -/
def P12867143789064107217.Spec : Prop :=
  ∀ n, P12867143789064107217.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12867143789064107217.correct : P12867143789064107217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P12867143789064107217.a, A163661.P10068493561119576264.a] [A062158, A062158.P5395940326210202878.a, A131874, A131874.P4958903479805609144.a]

end A163661

/-! ## A163661.P18141369386716341585

`A140675(n)+A085490(n)`
-/

namespace A163661.P18141369386716341585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140675 n + A085490 n

end

end A163661.P18141369386716341585

namespace A163661

/-- `A140675(n)+A085490(n)` -/
def P18141369386716341585.Spec : Prop :=
  ∀ n, P18141369386716341585.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18141369386716341585.correct : P18141369386716341585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P18141369386716341585.a, A163661.P10068493561119576264.a] [A085490, A085490.P10919642999791457831.a, A140675, A140675.P7366285782023610294.a]

end A163661

/-! ## A163661.P16448505047463284304

`A264443(n)+A004068(n)`
-/

namespace A163661.P16448505047463284304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + A004068 n

end

end A163661.P16448505047463284304

namespace A163661

/-- `A264443(n)+A004068(n)` -/
def P16448505047463284304.Spec : Prop :=
  ∀ n, P16448505047463284304.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16448505047463284304.correct : P16448505047463284304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P16448505047463284304.a, A163661.P10068493561119576264.a] [A004068, A004068.P10357954129654491446.a, A264443, A264443.P17305780701701451161.a]

end A163661

/-! ## A163661.P11742210278744803404

`A302906(n)+A054602(n)`
-/

namespace A163661.P11742210278744803404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302906 n + A054602 n

end

end A163661.P11742210278744803404

namespace A163661

/-- `A302906(n)+A054602(n)` -/
def P11742210278744803404.Spec : Prop :=
  ∀ n, P11742210278744803404.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11742210278744803404.correct : P11742210278744803404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P11742210278744803404.a, A163661.P10068493561119576264.a] [A054602, A054602.P284734914928046851.a, A302906, A302906.P8000708644831065369.a]

end A163661

/-! ## A163661.P5820303314272105831

`A277978(n)+A160378(n)`
-/

namespace A163661.P5820303314272105831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277978 n + A160378 n

end

end A163661.P5820303314272105831

namespace A163661

/-- `A277978(n)+A160378(n)` -/
def P5820303314272105831.Spec : Prop :=
  ∀ n, P5820303314272105831.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5820303314272105831.correct : P5820303314272105831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P5820303314272105831.a, A163661.P10068493561119576264.a] [A160378, A160378.P10733098556939573286.a, A277978, A277978.P6474816177575129903.a]

end A163661

/-! ## A163661.P15683557425187533036

`A242659(n)+A211013(n)`
-/

namespace A163661.P15683557425187533036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242659 n + A211013 n

end

end A163661.P15683557425187533036

namespace A163661

/-- `A242659(n)+A211013(n)` -/
def P15683557425187533036.Spec : Prop :=
  ∀ n, P15683557425187533036.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15683557425187533036.correct : P15683557425187533036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P15683557425187533036.a, A163661.P10068493561119576264.a] [A211013, A211013.P8757857130538096310.a, A242659, A242659.P11891183138377020416.a]

end A163661

/-! ## A163661.P9561955093868957034

`A370912(n)-A022264(n)`
-/

namespace A163661.P9561955093868957034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370912 n - A022264 n

end

end A163661.P9561955093868957034

namespace A163661

/-- `A370912(n)-A022264(n)` -/
def P9561955093868957034.Spec : Prop :=
  ∀ n, P9561955093868957034.a n = A163661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9561955093868957034.correct : P9561955093868957034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163661] [A163661.P9561955093868957034.a, A163661.P10068493561119576264.a] [A022264, A022264.P2699644023608496467.a, A370912, A370912.P13249200892205574452.a]

end A163661

/-! ## A163661.P4830052007708896073

`abs(A001489(n)-A163673(n))`
-/

namespace A163661.P4830052007708896073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n - A163673 n|

end

end A163661.P4830052007708896073

namespace A163661

/-- `abs(A001489(n)-A163673(n))` -/
def P4830052007708896073.Spec : Prop :=
  ∀ n, P4830052007708896073.a n = A163661 n

end A163661

/-! ## A163661.P18292975030825753630

`A212331(n)+A059270(n)-A140091(n)`
-/

namespace A163661.P18292975030825753630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212331 n + A059270 n - A140091 n

end

end A163661.P18292975030825753630

namespace A163661

/-- `A212331(n)+A059270(n)-A140091(n)` -/
def P18292975030825753630.Spec : Prop :=
  ∀ n, P18292975030825753630.a n = A163661 n

end A163661

/-!
# A163662: A020988 written in base 2.

The programs for A163662, the canonical program `A163662.P1995742782670570583` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163662 has offset 1).

The definition of A163662 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163662.P1995742782670570583

`ogf(10/(1-101x+100x^2))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163662

/-- `ogf(10/(1-101x+100x^2))` -/
def P1995742782670570583.Spec : Prop :=
  ∀ n, P1995742782670570583.a n = A163662 (n + 1)

theorem P1995742782670570583.correct : P1995742782670570583.Spec := by
  intro n
  simp only [A163662, Nat.add_sub_cancel]

end A163662

/-! ## A163662.P9475214478538822398

`100*a(n-1)+10` with `a(0)=10`
-/

namespace A163662.P9475214478538822398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  100 * a (n - 1) + 10

end

end A163662.P9475214478538822398

namespace A163662

/-- `100*a(n-1)+10` -/
def P9475214478538822398.Spec : Prop :=
  ∀ n, (P9475214478538822398.a n : ℤ) = A163662 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9475214478538822398.correct : P9475214478538822398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163662, Nat.add_sub_cancel, A163662.P9475214478538822398.a, A163662.P1995742782670570583.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A163662

/-! ## A163662.P15022582128547681332

`10/99*(10^(2*(n+1))-1)`
-/

namespace A163662.P15022582128547681332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) / 99 * ((10 ^ (2 * (n + 1)) : ℤ) - 1 : ℚ)

end

end A163662.P15022582128547681332

namespace A163662

/-- `10/99*(10^(2*(n+1))-1)` -/
def P15022582128547681332.Spec : Prop :=
  ∀ n, P15022582128547681332.a n = (A163662 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15022582128547681332.correct : P15022582128547681332.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163662, Nat.add_sub_cancel, A163662.P15022582128547681332.a, A163662.P1995742782670570583.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A163662

/-! ## A163662.P4939351528025862089

`lcm(10, ∑[(10^n)²])`
-/

namespace A163662.P4939351528025862089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (10 ^ n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 10 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163662.P4939351528025862089

namespace A163662

/-- `lcm(10, ∑[(10^n)²])` -/
def P4939351528025862089.Spec : Prop :=
  ∀ n, (P4939351528025862089.a n : ℤ) = A163662 (n + 1)

end A163662

/-! ## A163662.P2754248805312143294

`∑[10^record[xor(1, n)]]`
-/

namespace A163662.P2754248805312143294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163662.P2754248805312143294

namespace A163662

/-- `∑[10^record[xor(1, n)]]` -/
def P2754248805312143294.Spec : Prop :=
  ∀ n, (P2754248805312143294.a n : ℤ) = A163662 (n + 1)

end A163662

/-! ## A163662.P3186041268321762841

`10*∑[record[(-10)^n]]`
-/

namespace A163662.P3186041268321762841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-10) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163662.P3186041268321762841

namespace A163662

/-- `10*∑[record[(-10)^n]]` -/
def P3186041268321762841.Spec : Prop :=
  ∀ n, P3186041268321762841.a n = A163662 (n + 1)

end A163662

/-! ## A163662.P16397828990363819556

`∑[a(n-1)*100]` with `a(0)=10`
-/

namespace A163662.P16397828990363819556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f1 =>
  f1 (n - 1) * 100

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163662.P16397828990363819556

namespace A163662

/-- `∑[a(n-1)*100]` -/
def P16397828990363819556.Spec : Prop :=
  ∀ n, (P16397828990363819556.a n : ℤ) = A163662 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16397828990363819556.correct : P16397828990363819556.Spec := by
  sequence_tactic Tactics.keepers_merged [A163662] [A163662.P16397828990363819556.f1, A163662.P16397828990363819556.a, A163662.P1995742782670570583.a] []

end A163662

/-! ## A163662.P8204751816639306030

`10*or(1, ∑[(10^n)²])`
-/

namespace A163662.P8204751816639306030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (10 ^ n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163662.P8204751816639306030

namespace A163662

/-- `10*or(1, ∑[(10^n)²])` -/
def P8204751816639306030.Spec : Prop :=
  ∀ n, (P8204751816639306030.a n : ℤ) = A163662 (n + 1)

end A163662

/-! ## A163662.P1411424205229279637

`and(∑[10*(10^n)²], -1)`
-/

namespace A163662.P1411424205229279637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (10 ^ n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A163662.P1411424205229279637

namespace A163662

/-- `and(∑[10*(10^n)²], -1)` -/
def P1411424205229279637.Spec : Prop :=
  ∀ n, P1411424205229279637.a n = A163662 (n + 1)

end A163662

/-! ## A163662.P2802348386914722497

`or(2, ∑[10^(2*n+1)])`
-/

namespace A163662.P2802348386914722497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163662.P2802348386914722497

namespace A163662

/-- `or(2, ∑[10^(2*n+1)])` -/
def P2802348386914722497.Spec : Prop :=
  ∀ n, (P2802348386914722497.a n : ℤ) = A163662 (n + 1)

end A163662

/-!
# A163663: a(0) = 0 and A059153(n-1) written in base 2 otherwise.

The programs for A163663, the canonical program `A163663.P832359356691009621` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163663 has offset 0).

The definition of A163663 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163663.P7856150743883764192

`ogf(100x/(1-110x+1000x^2))`
-/

namespace A163663.P7856150743883764192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 100] [1, -110, 1000] n

end

end A163663.P7856150743883764192

namespace A163663

/-- `ogf(100x/(1-110x+1000x^2))` -/
def P7856150743883764192.Spec : Prop :=
  ∀ n, P7856150743883764192.a n = A163663 n

/-- Found by the tactic `generating_function`. -/
theorem P7856150743883764192.correct : P7856150743883764192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163663, Nat.add_sub_cancel, A163663.P7856150743883764192.a, A163663.P832359356691009621.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163663

/-! ## A163663.P15599732028888729144

`10/9*10^n*(10^n-1)`
-/

namespace A163663.P15599732028888729144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) / 9 * (10 ^ n : ℚ) * ((10 ^ n : ℤ) - 1 : ℚ)

end

end A163663.P15599732028888729144

namespace A163663

/-- `10/9*10^n*(10^n-1)` -/
def P15599732028888729144.Spec : Prop :=
  ∀ n, P15599732028888729144.a n = (A163663 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15599732028888729144.correct : P15599732028888729144.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163663, Nat.add_sub_cancel, A163663.P15599732028888729144.a, A163663.P832359356691009621.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163663, Nat.add_sub_cancel, A163663.P15599732028888729144.a, A163663.P832359356691009621.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163663

/-! ## A163663.P832359356691009621

`110*a(n-1)-1000*a(n-2)` with `a(0)=0, a(1)=100`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163663

/-- `110*a(n-1)-1000*a(n-2)` -/
def P832359356691009621.Spec : Prop :=
  ∀ n, P832359356691009621.a n = A163663 n

theorem P832359356691009621.correct : P832359356691009621.Spec := by
  intro n
  simp only [A163663]

end A163663

/-! ## A163663.P3171057867499550158

`10^n*∑[and(10^n, -n)]`
-/

namespace A163663.P3171057867499550158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (10 ^ n : ℤ) (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163663.P3171057867499550158

namespace A163663

/-- `10^n*∑[and(10^n, -n)]` -/
def P3171057867499550158.Spec : Prop :=
  ∀ n, P3171057867499550158.a n = A163663 n

end A163663

/-! ## A163663.P7556534951941996452

`(10^n)²+10*a(n-1)` with `a(0)=0`
-/

namespace A163663.P7556534951941996452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (10 ^ n) ^ 2 + 10 * a (n - 1)

end

end A163663.P7556534951941996452

namespace A163663

/-- `(10^n)²+10*a(n-1)` -/
def P7556534951941996452.Spec : Prop :=
  ∀ n, (P7556534951941996452.a n : ℤ) = A163663 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7556534951941996452.correct : P7556534951941996452.Spec := by
  sequence_tactic Tactics.keepers_merged [A163663] [A163663.P7556534951941996452.a, A163663.P832359356691009621.a] []

end A163663

/-! ## A163663.P2579490817819731476

`lcm(((dr(9^n)+1)^n-1)/9, 10^(n+1))`
-/

namespace A163663.P2579490817819731476
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((((SequenceMachineLib.digitalRoot (9 ^ n : ℤ) + 1) ^ n : ℤ) - 1 : ℚ) / 9)) (10 ^ (n + 1) : ℤ)

end

end A163663.P2579490817819731476

namespace A163663

/-- `lcm(((dr(9^n)+1)^n-1)/9, 10^(n+1))` -/
def P2579490817819731476.Spec : Prop :=
  ∀ n, (P2579490817819731476.a n : ℤ) = A163663 n

end A163663

/-! ## A163663.P5120555309262030857

`record[Δ[-A290233(n)]]`
-/

namespace A163663.P5120555309262030857
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A290233 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163663.P5120555309262030857

namespace A163663

/-- `record[Δ[-A290233(n)]]` -/
def P5120555309262030857.Spec : Prop :=
  ∀ n, P5120555309262030857.a n = A163663 n

end A163663

/-! ## A163663.P1577218876065947319

`or(1, A290412(2*n))-1`
-/

namespace A163663.P1577218876065947319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290412 (2 * n)) - 1

end

end A163663.P1577218876065947319

namespace A163663

/-- `or(1, A290412(2*n))-1` -/
def P1577218876065947319.Spec : Prop :=
  ∀ n, P1577218876065947319.a n = A163663 n

end A163663

/-! ## A163663.P13645488812243193632

`or(1, A290525(2*n))-1`
-/

namespace A163663.P13645488812243193632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A290525 (2 * n)) - 1

end

end A163663.P13645488812243193632

namespace A163663

/-- `or(1, A290525(2*n))-1` -/
def P13645488812243193632.Spec : Prop :=
  ∀ n, P13645488812243193632.a n = A163663 n

end A163663

/-! ## A163663.P17142706311656047478

`lcm(10^(n+1), A002275(n))`
-/

namespace A163663.P17142706311656047478
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (10 ^ (n + 1) : ℤ) (A002275 n)

end

end A163663.P17142706311656047478

namespace A163663

/-- `lcm(10^(n+1), A002275(n))` -/
def P17142706311656047478.Spec : Prop :=
  ∀ n, (P17142706311656047478.a n : ℤ) = A163663 n

end A163663

/-!
# A163664: a(n) = 10^(2*n) + 10^n.

The programs for A163664, the canonical program `A163664.P13528938347737039620` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163664 has offset 1).

The definition of A163664 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^(2*(n+1))+10^(n+1)` (program `A163664.P13528938347737039620`, by `A163664.P13528938347737039620.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163664.P13528938347737039620

`10^(2*(n+1))+10^(n+1)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163664

/-- `10^(2*(n+1))+10^(n+1)` -/
def P13528938347737039620.Spec : Prop :=
  ∀ n, (P13528938347737039620.a n : ℤ) = A163664 (n + 1)

theorem P13528938347737039620.correct : P13528938347737039620.Spec := by
  intro n
  simp only [A163664, Nat.add_sub_cancel]

end A163664

/-! ## A163664.P2823833365314326971

`10*A163449(n+1)`
-/

namespace A163664.P2823833365314326971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A163449 (n + 1)

end

end A163664.P2823833365314326971

namespace A163664

/-- `10*A163449(n+1)` -/
def P2823833365314326971.Spec : Prop :=
  ∀ n, P2823833365314326971.a n = A163664 (n + 1)

end A163664

/-! ## A163664.P2589638421718711394

`2*C(1+10^(n+1), 2)`
-/

namespace A163664.P2589638421718711394
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (1 + 10 ^ (n + 1)) 2

end

end A163664.P2589638421718711394

namespace A163664

/-- `2*C(1+10^(n+1), 2)` -/
def P2589638421718711394.Spec : Prop :=
  ∀ n, (P2589638421718711394.a n : ℤ) = A163664 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2589638421718711394.correct : P2589638421718711394.Spec := by
  intro n
  simp only [A163664, Nat.add_sub_cancel, A163664.P2589638421718711394.a, A163664.P13528938347737039620.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163664

/-! ## A163664.P12298439737208191017

`lcm(10^(n+1)+1, 10^(n+1))`
-/

namespace A163664.P12298439737208191017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (10 ^ (n + 1) + 1) (10 ^ (n + 1))

end

end A163664.P12298439737208191017

namespace A163664

/-- `lcm(10^(n+1)+1, 10^(n+1))` -/
def P12298439737208191017.Spec : Prop :=
  ∀ n, (P12298439737208191017.a n : ℤ) = A163664 (n + 1)

end A163664

/-! ## A163664.P1323429147065139238

`2*A037156(1+n)`
-/

namespace A163664.P1323429147065139238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A037156 (1 + n)

end

end A163664.P1323429147065139238

namespace A163664

/-- `2*A037156(1+n)` -/
def P1323429147065139238.Spec : Prop :=
  ∀ n, P1323429147065139238.a n = A163664 (n + 1)

end A163664

/-!
# A163665: Numbers k such that k=prime(phi(sigma(pi(k)))).

The programs for A163665, there is no canonical definition to state claims against.
-/

/-! ## A163665.P7635626625703404702

`A000040(A001229(1+n))`
-/

namespace A163665.P7635626625703404702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A001229 (1 + n)).toNat

end

end A163665.P7635626625703404702

/-! ## A163665.P1975674289320599200

`A006093(A001229(n+1))+1`
-/

namespace A163665.P1975674289320599200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A001229 (n + 1)).toNat + 1

end

end A163665.P1975674289320599200

/-! ## A163665.P6242297628521919139

`A008578(1+A001229(n+1))`
-/

namespace A163665.P6242297628521919139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A001229 (n + 1)).toNat

end

end A163665.P6242297628521919139

/-! ## A163665.P5731412426741462659

`A182986(A001229(n+1)+1)`
-/

namespace A163665.P5731412426741462659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A001229 (n + 1) + 1).toNat

end

end A163665.P5731412426741462659

/-!
# A163666: Numbers k such that k=prime(sigma(phi(pi(k)))).

The programs for A163666, there is no canonical definition to state claims against.
-/

/-! ## A163666.P8373308511819633614

`A000040(A018784(n+1))`
-/

namespace A163666.P8373308511819633614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A018784 (n + 1)).toNat

end

end A163666.P8373308511819633614

/-! ## A163666.P5337175607150907333

`A067161(A001229(n+1))`
-/

namespace A163666.P5337175607150907333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067161 (A001229 (n + 1)).toNat

end

end A163666.P5337175607150907333

/-! ## A163666.P13874002492080450914

`A008578(A018784(n+1)+1)`
-/

namespace A163666.P13874002492080450914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A018784 (n + 1) + 1).toNat

end

end A163666.P13874002492080450914

/-!
# A163667: Numbers k such that sigma(k) = 9*phi(k).

The programs for A163667, there is no canonical definition to state claims against.
-/

/-! ## A163667.P1860397907870735522

`filter[A293391(n+1), A294937(#)]`
-/

namespace A163667.P1860397907870735522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293391 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A163667.P1860397907870735522

/-! ## A163667.P5509466014754777888

`filter[A293391(n+1), A179527(#)]`
-/

namespace A163667.P5509466014754777888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293391 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179527 (f1 j).toNat = 1) n)

end

end A163667.P5509466014754777888

/-!
# A163668: Number of reduced words of length n in Coxeter group on 39 generators S_i with relations (S_i)^2 = (S_i S_j)^5 = I.

The programs for A163668, there is no canonical definition to state claims against.
-/

/-! ## A163668.P15339543539346700306

`A164681(n)-A184974(record[A007318(n)])`
-/

namespace A163668.P15339543539346700306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164681 n - A184974 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A163668.P15339543539346700306

/-! ## A163668.P13004346990062256758

`A164681(n)-A184974(record[A017827(n)])`
-/

namespace A163668.P13004346990062256758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017827 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164681 n - A184974 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A163668.P13004346990062256758

/-!
# A163671: Expansion of Sum_{k>=1} x^k / (1 - x^(k^2)).

The programs for A163671, there is no canonical definition to state claims against.
-/

/-! ## A163671.P6124199172561388139

`A000005(n+1)-A394830(n+1)`
-/

namespace A163671.P6124199172561388139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A394830 (n + 1)

end

end A163671.P6124199172561388139

/-! ## A163671.P2632142167284883693

`A006530(gcd(A046523(n+1), A345676(n+1)))`
-/

namespace A163671.P2632142167284883693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.gcd (A046523 (n + 1)) (A345676 (n + 1)))

end

end A163671.P2632142167284883693

/-! ## A163671.P6788064408761071626

`A384237(A003961(n+1)^A318434(2*n+1))`
-/

namespace A163671.P6788064408761071626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384237 (SequenceMachineLib.roundAway ((A003961 (n + 1) : ℚ) ^ (A318434 (2 * n + 1) : ℤ))).toNat

end

end A163671.P6788064408761071626

/-! ## A163671.P952629036293892898

`ceil(A007538(A183092(n+1))-acot(n))`
-/

namespace A163671.P952629036293892898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007538 (A183092 (n + 1)).toNat : ℝ) - SequenceMachineLib.acot (n : ℝ)⌉

end

end A163671.P952629036293892898

/-! ## A163671.P3019548350466514211

`A000005(gcd(A019222(n+3), A034444(n+1)))`
-/

namespace A163671.P3019548350466514211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (A019222 (n + 3)) (A034444 (n + 1)))

end

end A163671.P3019548350466514211

/-!
# A163672: Triangle T(n,m) = 2mn + m + n + 7 read by rows.

The programs for A163672, the canonical program `A163672.P9733345876776867442` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163672 has offset 1).

The definition of A163672 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163672.P9733345876776867442

`A163657(C(row(n)+1, 2)+col(n)+1)-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163672

/-- `A163657(C(row(n)+1, 2)+col(n)+1)-1` -/
def P9733345876776867442.Spec : Prop :=
  ∀ n, P9733345876776867442.a n = A163672 (n + 1)

theorem P9733345876776867442.correct : P9733345876776867442.Spec := by
  intro n
  simp only [A163672, Nat.add_sub_cancel]

end A163672

/-! ## A163672.P17097127599131079799

`A163674(C(row(n)+1, 2)+col(n)+1)-2`
-/

namespace A163672.P17097127599131079799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163674 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) - 2

end

end A163672.P17097127599131079799

namespace A163672

/-- `A163674(C(row(n)+1, 2)+col(n)+1)-2` -/
def P17097127599131079799.Spec : Prop :=
  ∀ n, P17097127599131079799.a n = A163672 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17097127599131079799.correct : P17097127599131079799.Spec := by
  intro n
  simp only [A163672, Nat.add_sub_cancel, A163672.P17097127599131079799.a, A163672.P9733345876776867442.a, A163657, A163657.P12720512025270475605.a, A163674, A163674.P13425160265099091409.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163672

/-! ## A163672.P11849334787052629011

`floor((2*(row(n)+1)+1)*(2*(col(n)+1)+1)/2)+7`
-/

namespace A163672.P11849334787052629011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * (SequenceMachineLib.triRow n + 1) + 1) * (2 * (SequenceMachineLib.triCol n + 1) + 1) : ℚ) / 2⌋ + 7

end

end A163672.P11849334787052629011

namespace A163672

/-- `floor((2*(row(n)+1)+1)*(2*(col(n)+1)+1)/2)+7` -/
def P11849334787052629011.Spec : Prop :=
  ∀ n, P11849334787052629011.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P12247095826653243137

`A163652(1+n)+1`
-/

namespace A163672.P12247095826653243137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163652 (1 + n) + 1

end

end A163672.P12247095826653243137

namespace A163672

/-- `A163652(1+n)+1` -/
def P12247095826653243137.Spec : Prop :=
  ∀ n, P12247095826653243137.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P8029072301243352934

`A154631(n+1)+2`
-/

namespace A163672.P8029072301243352934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154631 (n + 1) + 2

end

end A163672.P8029072301243352934

namespace A163672

/-- `A154631(n+1)+2` -/
def P8029072301243352934.Spec : Prop :=
  ∀ n, P8029072301243352934.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P1587620751603680728

`A163657(n+1)-1`
-/

namespace A163672.P1587620751603680728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (n + 1) - 1

end

end A163672.P1587620751603680728

namespace A163672

/-- `A163657(n+1)-1` -/
def P1587620751603680728.Spec : Prop :=
  ∀ n, P1587620751603680728.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P7830098952234869409

`A154685(n+1)+3`
-/

namespace A163672.P7830098952234869409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) + 3

end

end A163672.P7830098952234869409

namespace A163672

/-- `A154685(n+1)+3` -/
def P7830098952234869409.Spec : Prop :=
  ∀ n, P7830098952234869409.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P9724904423832168852

`A163674(n+1)-2`
-/

namespace A163672.P9724904423832168852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163674 (n + 1) - 2

end

end A163672.P9724904423832168852

namespace A163672

/-- `A163674(n+1)-2` -/
def P9724904423832168852.Spec : Prop :=
  ∀ n, P9724904423832168852.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P17585863178708960870

`A154681(n+1)+4`
-/

namespace A163672.P17585863178708960870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) + 4

end

end A163672.P17585863178708960870

namespace A163672

/-- `A154681(n+1)+4` -/
def P17585863178708960870.Spec : Prop :=
  ∀ n, P17585863178708960870.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P10571585810935634585

`A155704(n+1)-3`
-/

namespace A163672.P10571585810935634585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155704 (n + 1) - 3

end

end A163672.P10571585810935634585

namespace A163672

/-- `A155704(n+1)-3` -/
def P10571585810935634585.Spec : Prop :=
  ∀ n, P10571585810935634585.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P4389109774572695303

`A155705(n+1)+5`
-/

namespace A163672.P4389109774572695303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + 5

end

end A163672.P4389109774572695303

namespace A163672

/-- `A155705(n+1)+5` -/
def P4389109774572695303.Spec : Prop :=
  ∀ n, P4389109774572695303.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P6938080751035562030

`A144650(n+1)+6`
-/

namespace A163672.P6938080751035562030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) + 6

end

end A163672.P6938080751035562030

namespace A163672

/-- `A144650(n+1)+6` -/
def P6938080751035562030.Spec : Prop :=
  ∀ n, P6938080751035562030.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P14530664113016371024

`A083487(n+1)+7`
-/

namespace A163672.P14530664113016371024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) + 7

end

end A163672.P14530664113016371024

namespace A163672

/-- `A083487(n+1)+7` -/
def P14530664113016371024.Spec : Prop :=
  ∀ n, P14530664113016371024.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P15719975702234164766

`A144562(n+1)+8`
-/

namespace A163672.P15719975702234164766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + 8

end

end A163672.P15719975702234164766

namespace A163672

/-- `A144562(n+1)+8` -/
def P15719975702234164766.Spec : Prop :=
  ∀ n, P15719975702234164766.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P15472354914409231250

`A154680(n+1)+9`
-/

namespace A163672.P15472354914409231250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) + 9

end

end A163672.P15472354914409231250

namespace A163672

/-- `A154680(n+1)+9` -/
def P15472354914409231250.Spec : Prop :=
  ∀ n, P15472354914409231250.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P16457428561905020416

`A155546(n+1)+12`
-/

namespace A163672.P16457428561905020416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (n + 1) + 12

end

end A163672.P16457428561905020416

namespace A163672

/-- `A155546(n+1)+12` -/
def P16457428561905020416.Spec : Prop :=
  ∀ n, P16457428561905020416.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P11551001452467889629

`A155156(n+1)-A144670(n+1)`
-/

namespace A163672.P11551001452467889629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - A144670 (n + 1)

end

end A163672.P11551001452467889629

namespace A163672

/-- `A155156(n+1)-A144670(n+1)` -/
def P11551001452467889629.Spec : Prop :=
  ∀ n, P11551001452467889629.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P9715434151815575045

`A172292(n+1)-A155550(n+1)`
-/

namespace A163672.P9715434151815575045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A155550 (n + 1)

end

end A163672.P9715434151815575045

namespace A163672

/-- `A172292(n+1)-A155550(n+1)` -/
def P9715434151815575045.Spec : Prop :=
  ∀ n, P9715434151815575045.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P7204284332339876096

`A163676(n+1)+1-A144670(n+1)`
-/

namespace A163672.P7204284332339876096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) + (1 - A144670 (n + 1))

end

end A163672.P7204284332339876096

namespace A163672

/-- `A163676(n+1)+1-A144670(n+1)` -/
def P7204284332339876096.Spec : Prop :=
  ∀ n, P7204284332339876096.a n = A163672 (n + 1)

end A163672

/-! ## A163672.P1159419237753754551

`A155151(n+1)-(A155550(n+1)+1)`
-/

namespace A163672.P1159419237753754551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - (A155550 (n + 1) + 1)

end

end A163672.P1159419237753754551

namespace A163672

/-- `A155151(n+1)-(A155550(n+1)+1)` -/
def P1159419237753754551.Spec : Prop :=
  ∀ n, P1159419237753754551.a n = A163672 (n + 1)

end A163672

/-!
# A163673: a(n) = n*(2*n^2 + 5*n + 15)/2.

The programs for A163673, the canonical program `A163673.P16883461114431550399` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163673 has offset 0).

The definition of A163673 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²+5*n+15)/2` (program `A163673.P12259023885015414528`, by `A163673.P12259023885015414528.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163673.P5719963262445906731

`ogf((11x-11x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A163673.P5719963262445906731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, -11, 6] [1, -4, 6, -4, 1] n

end

end A163673.P5719963262445906731

namespace A163673

/-- `ogf((11x-11x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P5719963262445906731.Spec : Prop :=
  ∀ n, P5719963262445906731.a n = A163673 n

/-- Found by the tactic `generating_function`. -/
theorem P5719963262445906731.correct : P5719963262445906731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163673, Nat.add_sub_cancel, A163673.P5719963262445906731.a, A163673.P16883461114431550399.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163673

/-! ## A163673.P12259023885015414528

`n*(2*n²+5*n+15)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163673.P12259023885015414528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (2 * n ^ 2 + 5 * n + 15) : ℚ) / 2

end

end A163673.P12259023885015414528

namespace A163673

/-- `n*(2*n²+5*n+15)/2` -/
def P12259023885015414528.Spec : Prop :=
  ∀ n, P12259023885015414528.a n = (A163673 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12259023885015414528.correct : P12259023885015414528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A163673, Nat.add_sub_cancel, A163673.P12259023885015414528.a, A163673.P16883461114431550399.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A163673, Nat.add_sub_cancel, A163673.P12259023885015414528.a, A163673.P16883461114431550399.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163673

/-! ## A163673.P16883461114431550399

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=11, a(2)=33, a(3)=72`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163673

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16883461114431550399.Spec : Prop :=
  ∀ n, P16883461114431550399.a n = A163673 n

theorem P16883461114431550399.correct : P16883461114431550399.Spec := by
  intro n
  simp only [A163673]

end A163673

/-! ## A163673.P7908897548028949051

`A163661(n)-n`
-/

namespace A163673.P7908897548028949051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163661 n - (n : ℤ)

end

end A163673.P7908897548028949051

namespace A163673

/-- `A163661(n)-n` -/
def P7908897548028949051.Spec : Prop :=
  ∀ n, P7908897548028949051.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7908897548028949051.correct : P7908897548028949051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P7908897548028949051.a, A163673.P16883461114431550399.a] [A163661, A163661.P10068493561119576264.a]

end A163673

/-! ## A163673.P3209177623170120649

`∑[∑[a(n-1)+6]]` with `a(0)=0, a(1)=11, a(2)=11`
-/

namespace A163673.P3209177623170120649
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 11, 11] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163673.P3209177623170120649

namespace A163673

/-- `∑[∑[a(n-1)+6]]` -/
def P3209177623170120649.Spec : Prop :=
  ∀ n, (P3209177623170120649.a n : ℤ) = A163673 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3209177623170120649.correct : P3209177623170120649.Spec := by
  sequence_tactic Tactics.keepers_merged [A163673] [A163673.P3209177623170120649.f2, A163673.P3209177623170120649.f1, A163673.P3209177623170120649.a, A163673.P16883461114431550399.a] []

end A163673

/-! ## A163673.P16505052932448027271

`A163655(n)+n`
-/

namespace A163673.P16505052932448027271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163655 n + (n : ℤ)

end

end A163673.P16505052932448027271

namespace A163673

/-- `A163655(n)+n` -/
def P16505052932448027271.Spec : Prop :=
  ∀ n, P16505052932448027271.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16505052932448027271.correct : P16505052932448027271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P16505052932448027271.a, A163673.P16883461114431550399.a] [A163655, A163655.P3896228820145787364.a]

end A163673

/-! ## A163673.P2108007082386307450

`A163675(n)-2*n`
-/

namespace A163673.P2108007082386307450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163675 n - (2 * n : ℤ)

end

end A163673.P2108007082386307450

namespace A163673

/-- `A163675(n)-2*n` -/
def P2108007082386307450.Spec : Prop :=
  ∀ n, P2108007082386307450.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2108007082386307450.correct : P2108007082386307450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P2108007082386307450.a, A163673.P16883461114431550399.a] [A163675, A163675.P11454917303674658960.a]

end A163673

/-! ## A163673.P9507151458640730191

`A059270(n)+A028563(n)`
-/

namespace A163673.P9507151458640730191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A028563 n

end

end A163673.P9507151458640730191

namespace A163673

/-- `A059270(n)+A028563(n)` -/
def P9507151458640730191.Spec : Prop :=
  ∀ n, P9507151458640730191.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9507151458640730191.correct : P9507151458640730191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P9507151458640730191.a, A163673.P16883461114431550399.a] [A028563, A028563.P15186121141906373506.a, A059270, A059270.P10030755250085824300.a]

end A163673

/-! ## A163673.P11257192374056875409

`A140673(n)+A011379(n)`
-/

namespace A163673.P11257192374056875409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140673 n + A011379 n

end

end A163673.P11257192374056875409

namespace A163673

/-- `A140673(n)+A011379(n)` -/
def P11257192374056875409.Spec : Prop :=
  ∀ n, P11257192374056875409.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11257192374056875409.correct : P11257192374056875409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P11257192374056875409.a, A163673.P16883461114431550399.a] [A011379, A011379.P13170028565952122956.a, A140673, A140673.P2699349939488236431.a]

end A163673

/-! ## A163673.P16871337765170875087

`A152740(n)+A007531(n)`
-/

namespace A163673.P16871337765170875087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152740 n + A007531 n

end

end A163673.P16871337765170875087

namespace A163673

/-- `A152740(n)+A007531(n)` -/
def P16871337765170875087.Spec : Prop :=
  ∀ n, P16871337765170875087.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16871337765170875087.correct : P16871337765170875087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P16871337765170875087.a, A163673.P16883461114431550399.a] [A007531, A007531.P15538264737483534371.a, A152740, A152740.P17073623935816506137.a]

end A163673

/-! ## A163673.P16608727789640587064

`A140672(n)+A027444(n)`
-/

namespace A163673.P16608727789640587064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140672 n + A027444 n

end

end A163673.P16608727789640587064

namespace A163673

/-- `A140672(n)+A027444(n)` -/
def P16608727789640587064.Spec : Prop :=
  ∀ n, P16608727789640587064.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16608727789640587064.correct : P16608727789640587064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P16608727789640587064.a, A163673.P16883461114431550399.a] [A027444, A027444.P13486811862535796769.a, A140672, A140672.P2570596255617575964.a]

end A163673

/-! ## A163673.P13881601994286767944

`A147656(n)+A028560(n)`
-/

namespace A163673.P13881601994286767944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147656 n + A028560 n

end

end A163673.P13881601994286767944

namespace A163673

/-- `A147656(n)+A028560(n)` -/
def P13881601994286767944.Spec : Prop :=
  ∀ n, P13881601994286767944.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13881601994286767944.correct : P13881601994286767944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P13881601994286767944.a, A163673.P16883461114431550399.a] [A028560, A028560.P2309686278855513759.a, A147656, A147656.P10187990946585285587.a]

end A163673

/-! ## A163673.P5059701390808675471

`A140674(n)+A085490(n)`
-/

namespace A163673.P5059701390808675471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140674 n + A085490 n

end

end A163673.P5059701390808675471

namespace A163673

/-- `A140674(n)+A085490(n)` -/
def P5059701390808675471.Spec : Prop :=
  ∀ n, P5059701390808675471.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5059701390808675471.correct : P5059701390808675471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P5059701390808675471.a, A163673.P16883461114431550399.a] [A085490, A085490.P10919642999791457831.a, A140674, A140674.P14003363985059273217.a]

end A163673

/-! ## A163673.P14234989849573717548

`A160378(n)+A140677(n)`
-/

namespace A163673.P14234989849573717548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160378 n + A140677 n

end

end A163673.P14234989849573717548

namespace A163673

/-- `A160378(n)+A140677(n)` -/
def P14234989849573717548.Spec : Prop :=
  ∀ n, P14234989849573717548.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14234989849573717548.correct : P14234989849573717548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P14234989849573717548.a, A163673.P16883461114431550399.a] [A140677, A140677.P12918494061698475283.a, A160378, A160378.P10733098556939573286.a]

end A163673

/-! ## A163673.P13692672956999847978

`A279895(n)+A054602(n)`
-/

namespace A163673.P13692672956999847978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279895 n + A054602 n

end

end A163673.P13692672956999847978

namespace A163673

/-- `A279895(n)+A054602(n)` -/
def P13692672956999847978.Spec : Prop :=
  ∀ n, P13692672956999847978.a n = A163673 n

end A163673

/-! ## A163673.P3723150397585602414

`A302906(n)+A034262(n)`
-/

namespace A163673.P3723150397585602414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302906 n + A034262 n

end

end A163673.P3723150397585602414

namespace A163673

/-- `A302906(n)+A034262(n)` -/
def P3723150397585602414.Spec : Prop :=
  ∀ n, P3723150397585602414.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3723150397585602414.correct : P3723150397585602414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P3723150397585602414.a, A163673.P16883461114431550399.a] [A034262, A034262.P1986901683698587680.a, A302906, A302906.P8000708644831065369.a]

end A163673

/-! ## A163673.P4531341736159571061

`A370912(n)-A022265(n)`
-/

namespace A163673.P4531341736159571061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370912 n - A022265 n

end

end A163673.P4531341736159571061

namespace A163673

/-- `A370912(n)-A022265(n)` -/
def P4531341736159571061.Spec : Prop :=
  ∀ n, P4531341736159571061.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4531341736159571061.correct : P4531341736159571061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P4531341736159571061.a, A163673.P16883461114431550399.a] [A022265, A022265.P16574911985288338222.a, A370912, A370912.P13249200892205574452.a]

end A163673

/-! ## A163673.P10084783894884963760

`A007531(n)+11*A000217(n)`
-/

namespace A163673.P10084783894884963760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n + 11 * A000217 n

end

end A163673.P10084783894884963760

namespace A163673

/-- `A007531(n)+11*A000217(n)` -/
def P10084783894884963760.Spec : Prop :=
  ∀ n, P10084783894884963760.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10084783894884963760.correct : P10084783894884963760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P10084783894884963760.a, A163673.P16883461114431550399.a] [A000217, A000217.P10269402890581615239.a, A007531, A007531.P15538264737483534371.a]

end A163673

/-! ## A163673.P9265326665116431391

`A124080(n)+A007531(n)+A000217(n)`
-/

namespace A163673.P9265326665116431391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124080 n + A007531 n + A000217 n

end

end A163673.P9265326665116431391

namespace A163673

/-- `A124080(n)+A007531(n)+A000217(n)` -/
def P9265326665116431391.Spec : Prop :=
  ∀ n, P9265326665116431391.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9265326665116431391.correct : P9265326665116431391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P9265326665116431391.a, A163673.P16883461114431550399.a] [A000217, A000217.P10269402890581615239.a, A007531, A007531.P15538264737483534371.a, A124080, A124080.P13908832204994963490.a]

end A163673

/-! ## A163673.P13101569955880267391

`A059270(n)+A055999(n)+A055999(n)`
-/

namespace A163673.P13101569955880267391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A055999 n + A055999 n

end

end A163673.P13101569955880267391

namespace A163673

/-- `A059270(n)+A055999(n)+A055999(n)` -/
def P13101569955880267391.Spec : Prop :=
  ∀ n, P13101569955880267391.a n = A163673 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13101569955880267391.correct : P13101569955880267391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163673] [A163673.P13101569955880267391.a, A163673.P16883461114431550399.a] [A055999, A055999.P16398122736794671467.a, A059270, A059270.P10030755250085824300.a]

end A163673

/-!
# A163674: Triangle T(n,m) = 2*m*n + m + n + 9 read by rows.

The programs for A163674, the canonical program `A163674.P13425160265099091409` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163674 has offset 1).

The definition of A163674 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+9` (program `A163674.P13425160265099091409`, by `A163674.P13425160265099091409.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163674.P13425160265099091409

`2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+9`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163674

/-- `2*(col(n)+1)*(row(n)+1)+col(n)+1+row(n)+1+9` -/
def P13425160265099091409.Spec : Prop :=
  ∀ n, (P13425160265099091409.a n : ℤ) = A163674 (n + 1)

theorem P13425160265099091409.correct : P13425160265099091409.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel]

end A163674

/-! ## A163674.P7677907646524010937

`A163657(C(row(n)+1, 2)+col(n)+1)+1`
-/

namespace A163674.P7677907646524010937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) + 1

end

end A163674.P7677907646524010937

namespace A163674

/-- `A163657(C(row(n)+1, 2)+col(n)+1)+1` -/
def P7677907646524010937.Spec : Prop :=
  ∀ n, P7677907646524010937.a n = A163674 (n + 1)

end A163674

/-! ## A163674.P10426974695850799932

`A163657(1+n)+1`
-/

namespace A163674.P10426974695850799932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163657 (1 + n) + 1

end

end A163674.P10426974695850799932

namespace A163674

/-- `A163657(1+n)+1` -/
def P10426974695850799932.Spec : Prop :=
  ∀ n, P10426974695850799932.a n = A163674 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10426974695850799932.correct : P10426974695850799932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163674] [A163674.P10426974695850799932.a, A163674.P13425160265099091409.a] [A163657, A163657.P12720512025270475605.a]

end A163674

/-! ## A163674.P17973767028435656882

`A155704(1+n)-1`
-/

namespace A163674.P17973767028435656882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155704 (1 + n) - 1

end

end A163674.P17973767028435656882

namespace A163674

/-- `A155704(1+n)-1` -/
def P17973767028435656882.Spec : Prop :=
  ∀ n, P17973767028435656882.a n = A163674 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17973767028435656882.correct : P17973767028435656882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163674] [A163674.P17973767028435656882.a, A163674.P13425160265099091409.a] [A155704, A155704.P8650019513373998533.a]

end A163674

/-! ## A163674.P18151910490424183441

`A163672(n+1)+2`
-/

namespace A163674.P18151910490424183441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163672 (n + 1) + 2

end

end A163674.P18151910490424183441

namespace A163674

/-- `A163672(n+1)+2` -/
def P18151910490424183441.Spec : Prop :=
  ∀ n, P18151910490424183441.a n = A163674 (n + 1)

end A163674

/-! ## A163674.P15373506533713561143

`A163652(n+1)+3`
-/

namespace A163674.P15373506533713561143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163652 (n + 1) + 3

end

end A163674.P15373506533713561143

namespace A163674

/-- `A163652(n+1)+3` -/
def P15373506533713561143.Spec : Prop :=
  ∀ n, P15373506533713561143.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15373506533713561143.correct : P15373506533713561143.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P15373506533713561143.a, A163674.P13425160265099091409.a, A163652, A163652.P14560044892926155095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P17519846080318462671

`A154631(n+1)+4`
-/

namespace A163674.P17519846080318462671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154631 (n + 1) + 4

end

end A163674.P17519846080318462671

namespace A163674

/-- `A154631(n+1)+4` -/
def P17519846080318462671.Spec : Prop :=
  ∀ n, P17519846080318462671.a n = A163674 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17519846080318462671.correct : P17519846080318462671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163674] [A163674.P17519846080318462671.a, A163674.P13425160265099091409.a] [A154631, A154631.P13348714221072917018.a, A154685, A154685.P15243887039204204434.a]

end A163674

/-! ## A163674.P17208214468861158760

`A154685(n+1)+5`
-/

namespace A163674.P17208214468861158760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154685 (n + 1) + 5

end

end A163674.P17208214468861158760

namespace A163674

/-- `A154685(n+1)+5` -/
def P17208214468861158760.Spec : Prop :=
  ∀ n, P17208214468861158760.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17208214468861158760.correct : P17208214468861158760.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P17208214468861158760.a, A163674.P13425160265099091409.a, A154685, A154685.P15243887039204204434.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P15348776383699597945

`A154681(n+1)+6`
-/

namespace A163674.P15348776383699597945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154681 (n + 1) + 6

end

end A163674.P15348776383699597945

namespace A163674

/-- `A154681(n+1)+6` -/
def P15348776383699597945.Spec : Prop :=
  ∀ n, P15348776383699597945.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15348776383699597945.correct : P15348776383699597945.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P15348776383699597945.a, A163674.P13425160265099091409.a, A154681, A154681.P7152750088420565166.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P15802254866503709485

`A155705(n+1)+7`
-/

namespace A163674.P15802254866503709485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + 7

end

end A163674.P15802254866503709485

namespace A163674

/-- `A155705(n+1)+7` -/
def P15802254866503709485.Spec : Prop :=
  ∀ n, P15802254866503709485.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15802254866503709485.correct : P15802254866503709485.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P15802254866503709485.a, A163674.P13425160265099091409.a, A155705, A155705.P4288212106648644331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P15979627790924278523

`A144650(n+1)+8`
-/

namespace A163674.P15979627790924278523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144650 (n + 1) + 8

end

end A163674.P15979627790924278523

namespace A163674

/-- `A144650(n+1)+8` -/
def P15979627790924278523.Spec : Prop :=
  ∀ n, P15979627790924278523.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15979627790924278523.correct : P15979627790924278523.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P15979627790924278523.a, A163674.P13425160265099091409.a, A144650, A144650.P1368958266719371934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P5816650813597944856

`A083487(n+1)+9`
-/

namespace A163674.P5816650813597944856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083487 (n + 1) + 9

end

end A163674.P5816650813597944856

namespace A163674

/-- `A083487(n+1)+9` -/
def P5816650813597944856.Spec : Prop :=
  ∀ n, P5816650813597944856.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5816650813597944856.correct : P5816650813597944856.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P5816650813597944856.a, A163674.P13425160265099091409.a, A083487, A083487.P8449240486603242499.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P3909531657647901536

`A144562(n+1)+10`
-/

namespace A163674.P3909531657647901536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + 10

end

end A163674.P3909531657647901536

namespace A163674

/-- `A144562(n+1)+10` -/
def P3909531657647901536.Spec : Prop :=
  ∀ n, P3909531657647901536.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3909531657647901536.correct : P3909531657647901536.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P3909531657647901536.a, A163674.P13425160265099091409.a, A144562, A144562.P16025350127225318845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P7045044751695332642

`A155546(n+1)+14`
-/

namespace A163674.P7045044751695332642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (n + 1) + 14

end

end A163674.P7045044751695332642

namespace A163674

/-- `A155546(n+1)+14` -/
def P7045044751695332642.Spec : Prop :=
  ∀ n, P7045044751695332642.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7045044751695332642.correct : P7045044751695332642.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P7045044751695332642.a, A163674.P13425160265099091409.a, A155546, A155546.P2386952917106834247.a, A154684, A154684.P4294763165931368592.a, A131421, A131421.P16745487656165401881.a, A151890, A151890.P5860764011676095584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P14441010615243105000

`A155550(n+1)+15`
-/

namespace A163674.P14441010615243105000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155550 (n + 1) + 15

end

end A163674.P14441010615243105000

namespace A163674

/-- `A155550(n+1)+15` -/
def P14441010615243105000.Spec : Prop :=
  ∀ n, P14441010615243105000.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14441010615243105000.correct : P14441010615243105000.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P14441010615243105000.a, A163674.P13425160265099091409.a, A155550, A155550.P8821418468961937899.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P793326700125408862

`A155151(n+1)-A144670(n+1)`
-/

namespace A163674.P793326700125408862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - A144670 (n + 1)

end

end A163674.P793326700125408862

namespace A163674

/-- `A155151(n+1)-A144670(n+1)` -/
def P793326700125408862.Spec : Prop :=
  ∀ n, P793326700125408862.a n = A163674 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P793326700125408862.correct : P793326700125408862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163674] [A163674.P793326700125408862.a, A163674.P13425160265099091409.a] [A144670, A144670.P15519066857371879371.a, A155151, A155151.P14048722157311829906.a, A324937, A324937.P12117470399023503512.a]

end A163674

/-! ## A163674.P18430056530548606078

`A155156(n+1)-A155551(n+1)`
-/

namespace A163674.P18430056530548606078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (n + 1) - A155551 (n + 1)

end

end A163674.P18430056530548606078

namespace A163674

/-- `A155156(n+1)-A155551(n+1)` -/
def P18430056530548606078.Spec : Prop :=
  ∀ n, P18430056530548606078.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18430056530548606078.correct : P18430056530548606078.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P18430056530548606078.a, A163674.P13425160265099091409.a, A155156, A155156.P11088672852986007837.a, A155551, A155551.P15753300162867372955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P10410555089546812659

`A172292(n+1)-A324937(n+1)`
-/

namespace A163674.P10410555089546812659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) - A324937 (n + 1)

end

end A163674.P10410555089546812659

namespace A163674

/-- `A172292(n+1)-A324937(n+1)` -/
def P10410555089546812659.Spec : Prop :=
  ∀ n, P10410555089546812659.a n = A163674 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10410555089546812659.correct : P10410555089546812659.Spec := by
  intro n
  simp only [A163674, Nat.add_sub_cancel, A163674.P10410555089546812659.a, A163674.P13425160265099091409.a, A172292, A172292.P15210621315686720524.a, A324937, A324937.P12117470399023503512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163674

/-! ## A163674.P18163754439563294465

`A172292(n+1)+1-A144670(n+1)`
-/

namespace A163674.P18163754439563294465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (n + 1) + (1 - A144670 (n + 1))

end

end A163674.P18163754439563294465

namespace A163674

/-- `A172292(n+1)+1-A144670(n+1)` -/
def P18163754439563294465.Spec : Prop :=
  ∀ n, P18163754439563294465.a n = A163674 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18163754439563294465.correct : P18163754439563294465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163674] [A163674.P18163754439563294465.a, A163674.P13425160265099091409.a] [A144670, A144670.P15519066857371879371.a, A172292, A172292.P15210621315686720524.a, A324937, A324937.P12117470399023503512.a]

end A163674

/-! ## A163674.P9976421476839581837

`A163676(n+1)+1-A155551(n+1)`
-/

namespace A163674.P9976421476839581837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163676 (n + 1) + (1 - A155551 (n + 1))

end

end A163674.P9976421476839581837

namespace A163674

/-- `A163676(n+1)+1-A155551(n+1)` -/
def P9976421476839581837.Spec : Prop :=
  ∀ n, P9976421476839581837.a n = A163674 (n + 1)

end A163674

/-!
# A163675: a(n) = n*(2*n^2 + 5*n + 19)/2.

The programs for A163675, the canonical program `A163675.P11454917303674658960` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163675 has offset 0).

The definition of A163675 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²+5*n+19)/2` (program `A163675.P5793170579432683385`, by `A163675.P5793170579432683385.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163675.P9235055158011885277

`ogf((13x-15x^2+8x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A163675.P9235055158011885277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 13, -15, 8] [1, -4, 6, -4, 1] n

end

end A163675.P9235055158011885277

namespace A163675

/-- `ogf((13x-15x^2+8x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P9235055158011885277.Spec : Prop :=
  ∀ n, P9235055158011885277.a n = A163675 n

/-- Found by the tactic `generating_function`. -/
theorem P9235055158011885277.correct : P9235055158011885277.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163675, Nat.add_sub_cancel, A163675.P9235055158011885277.a, A163675.P11454917303674658960.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163675

/-! ## A163675.P5793170579432683385

`n*(2*n²+5*n+19)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163675.P5793170579432683385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (2 * n ^ 2 + 5 * n + 19) : ℚ) / 2

end

end A163675.P5793170579432683385

namespace A163675

/-- `n*(2*n²+5*n+19)/2` -/
def P5793170579432683385.Spec : Prop :=
  ∀ n, P5793170579432683385.a n = (A163675 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5793170579432683385.correct : P5793170579432683385.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A163675, Nat.add_sub_cancel, A163675.P5793170579432683385.a, A163675.P11454917303674658960.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A163675, Nat.add_sub_cancel, A163675.P5793170579432683385.a, A163675.P11454917303674658960.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163675

/-! ## A163675.P11454917303674658960

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=13, a(2)=37, a(3)=78`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163675

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P11454917303674658960.Spec : Prop :=
  ∀ n, P11454917303674658960.a n = A163675 n

theorem P11454917303674658960.correct : P11454917303674658960.Spec := by
  intro n
  simp only [A163675]

end A163675

/-! ## A163675.P3826153892010073347

`A163673(n)+2*n`
-/

namespace A163675.P3826153892010073347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163673 n + (2 * n : ℤ)

end

end A163675.P3826153892010073347

namespace A163675

/-- `A163673(n)+2*n` -/
def P3826153892010073347.Spec : Prop :=
  ∀ n, P3826153892010073347.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3826153892010073347.correct : P3826153892010073347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P3826153892010073347.a, A163675.P11454917303674658960.a] [A163673, A163673.P16883461114431550399.a]

end A163675

/-! ## A163675.P11662829787067531835

`∑[∑[a(n-1)+6]]-8` with `a(0)=8, a(1)=5`
-/

namespace A163675.P11662829787067531835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [8, 5] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 8

end

end A163675.P11662829787067531835

namespace A163675

/-- `∑[∑[a(n-1)+6]]-8` -/
def P11662829787067531835.Spec : Prop :=
  ∀ n, P11662829787067531835.a n = A163675 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11662829787067531835.correct : P11662829787067531835.Spec := by
  sequence_tactic Tactics.keepers_merged [A163675] [A163675.P11662829787067531835.f2, A163675.P11662829787067531835.f1, A163675.P11662829787067531835.a, A163675.P11454917303674658960.a] []

end A163675

/-! ## A163675.P15907880135547929042

`n*(n+1)²+9*n+C(n, 2)`
-/

namespace A163675.P15907880135547929042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 1) ^ 2 + 9 * n + Nat.choose n 2

end

end A163675.P15907880135547929042

namespace A163675

/-- `n*(n+1)²+9*n+C(n, 2)` -/
def P15907880135547929042.Spec : Prop :=
  ∀ n, (P15907880135547929042.a n : ℤ) = A163675 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15907880135547929042.correct : P15907880135547929042.Spec := by
  sequence_tactic Tactics.keepers_merged [A163675] [A163675.P15907880135547929042.a, A163675.P11454917303674658960.a] []

end A163675

/-! ## A163675.P8965059239332821950

`A163661(n)+n`
-/

namespace A163675.P8965059239332821950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163661 n + (n : ℤ)

end

end A163675.P8965059239332821950

namespace A163675

/-- `A163661(n)+n` -/
def P8965059239332821950.Spec : Prop :=
  ∀ n, P8965059239332821950.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8965059239332821950.correct : P8965059239332821950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P8965059239332821950.a, A163675.P11454917303674658960.a] [A163661, A163661.P10068493561119576264.a]

end A163675

/-! ## A163675.P605597976771961149

`A163655(n)+3*n`
-/

namespace A163675.P605597976771961149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163655 n + (3 * n : ℤ)

end

end A163675.P605597976771961149

namespace A163675

/-- `A163655(n)+3*n` -/
def P605597976771961149.Spec : Prop :=
  ∀ n, P605597976771961149.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P605597976771961149.correct : P605597976771961149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P605597976771961149.a, A163675.P11454917303674658960.a] [A163655, A163655.P3896228820145787364.a]

end A163675

/-! ## A163675.P10743758471579046022

`A059270(n)+A028569(n)`
-/

namespace A163675.P10743758471579046022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059270 n + A028569 n

end

end A163675.P10743758471579046022

namespace A163675

/-- `A059270(n)+A028569(n)` -/
def P10743758471579046022.Spec : Prop :=
  ∀ n, P10743758471579046022.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10743758471579046022.correct : P10743758471579046022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P10743758471579046022.a, A163675.P11454917303674658960.a] [A028569, A028569.P13869279125010986353.a, A059270, A059270.P10030755250085824300.a]

end A163675

/-! ## A163675.P7413966053115643372

`A111396(n)+A004068(n)`
-/

namespace A163675.P7413966053115643372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n + A004068 n

end

end A163675.P7413966053115643372

namespace A163675

/-- `A111396(n)+A004068(n)` -/
def P7413966053115643372.Spec : Prop :=
  ∀ n, P7413966053115643372.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7413966053115643372.correct : P7413966053115643372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P7413966053115643372.a, A163675.P11454917303674658960.a] [A004068, A004068.P10357954129654491446.a, A111396, A111396.P7392532804184819900.a]

end A163675

/-! ## A163675.P12696626268821771209

`A140675(n)+A011379(n)`
-/

namespace A163675.P12696626268821771209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140675 n + A011379 n

end

end A163675.P12696626268821771209

namespace A163675

/-- `A140675(n)+A011379(n)` -/
def P12696626268821771209.Spec : Prop :=
  ∀ n, P12696626268821771209.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12696626268821771209.correct : P12696626268821771209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P12696626268821771209.a, A163675.P11454917303674658960.a] [A011379, A011379.P13170028565952122956.a, A140675, A140675.P7366285782023610294.a]

end A163675

/-! ## A163675.P13265055878808772993

`A140674(n)+A027444(n)`
-/

namespace A163675.P13265055878808772993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140674 n + A027444 n

end

end A163675.P13265055878808772993

namespace A163675

/-- `A140674(n)+A027444(n)` -/
def P13265055878808772993.Spec : Prop :=
  ∀ n, P13265055878808772993.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13265055878808772993.correct : P13265055878808772993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P13265055878808772993.a, A163675.P11454917303674658960.a] [A027444, A027444.P13486811862535796769.a, A140674, A140674.P14003363985059273217.a]

end A163675

/-! ## A163675.P8911542810094039084

`A147656(n)+A028566(n)`
-/

namespace A163675.P8911542810094039084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147656 n + A028566 n

end

end A163675.P8911542810094039084

namespace A163675

/-- `A147656(n)+A028566(n)` -/
def P8911542810094039084.Spec : Prop :=
  ∀ n, P8911542810094039084.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8911542810094039084.correct : P8911542810094039084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P8911542810094039084.a, A163675.P11454917303674658960.a] [A028566, A028566.P16217811333001459457.a, A147656, A147656.P10187990946585285587.a]

end A163675

/-! ## A163675.P11259516321881187279

`A151542(n)+A085490(n)`
-/

namespace A163675.P11259516321881187279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151542 n + A085490 n

end

end A163675.P11259516321881187279

namespace A163675

/-- `A151542(n)+A085490(n)` -/
def P11259516321881187279.Spec : Prop :=
  ∀ n, P11259516321881187279.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11259516321881187279.correct : P11259516321881187279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P11259516321881187279.a, A163675.P11454917303674658960.a] [A085490, A085490.P10919642999791457831.a, A151542, A151542.P7736533081600966635.a]

end A163675

/-! ## A163675.P13468540010575798192

`A160378(n)+A140678(n)`
-/

namespace A163675.P13468540010575798192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160378 n + A140678 n

end

end A163675.P13468540010575798192

namespace A163675

/-- `A160378(n)+A140678(n)` -/
def P13468540010575798192.Spec : Prop :=
  ∀ n, P13468540010575798192.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13468540010575798192.correct : P13468540010575798192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P13468540010575798192.a, A163675.P11454917303674658960.a] [A140678, A140678.P13318772034406866523.a, A160378, A160378.P10733098556939573286.a]

end A163675

/-! ## A163675.P18040994689094759726

`A212331(n)+A121670(n)`
-/

namespace A163675.P18040994689094759726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212331 n + A121670 n

end

end A163675.P18040994689094759726

namespace A163675

/-- `A212331(n)+A121670(n)` -/
def P18040994689094759726.Spec : Prop :=
  ∀ n, P18040994689094759726.a n = A163675 n

end A163675

/-! ## A163675.P9853862249393711663

`A242659(n)+A152740(n)`
-/

namespace A163675.P9853862249393711663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242659 n + A152740 n

end

end A163675.P9853862249393711663

namespace A163675

/-- `A242659(n)+A152740(n)` -/
def P9853862249393711663.Spec : Prop :=
  ∀ n, P9853862249393711663.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9853862249393711663.correct : P9853862249393711663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P9853862249393711663.a, A163675.P11454917303674658960.a] [A152740, A152740.P17073623935816506137.a, A242659, A242659.P11891183138377020416.a]

end A163675

/-! ## A163675.P7642254129402917207

`A279895(n)+A155965(n)`
-/

namespace A163675.P7642254129402917207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279895 n + A155965 n

end

end A163675.P7642254129402917207

namespace A163675

/-- `A279895(n)+A155965(n)` -/
def P7642254129402917207.Spec : Prop :=
  ∀ n, P7642254129402917207.a n = A163675 n

end A163675

/-! ## A163675.P15336832365380859496

`A370912(n)-A218471(n)`
-/

namespace A163675.P15336832365380859496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370912 n - A218471 n

end

end A163675.P15336832365380859496

namespace A163675

/-- `A370912(n)-A218471(n)` -/
def P15336832365380859496.Spec : Prop :=
  ∀ n, P15336832365380859496.a n = A163675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15336832365380859496.correct : P15336832365380859496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163675] [A163675.P15336832365380859496.a, A163675.P11454917303674658960.a] [A218471, A218471.P15875399518389417074.a, A370912, A370912.P13249200892205574452.a]

end A163675

/-! ## A163675.P17038959595774308040

`abs(A001489(n)-A163661(n))`
-/

namespace A163675.P17038959595774308040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n - A163661 n|

end

end A163675.P17038959595774308040

namespace A163675

/-- `abs(A001489(n)-A163661(n))` -/
def P17038959595774308040.Spec : Prop :=
  ∀ n, P17038959595774308040.a n = A163675 n

end A163675

/-!
# A163676: Triangle T(n,m) = 4mn + 2m + 2n - 1 read by rows.

The programs for A163676, the canonical program `A163676.P16943748916378509839` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163676 has offset 1).

The definition of A163676 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163676.P16943748916378509839

`A155156(C(row(n)+1, 2)+col(n)+1)-1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A163676

/-- `A155156(C(row(n)+1, 2)+col(n)+1)-1` -/
def P16943748916378509839.Spec : Prop :=
  ∀ n, P16943748916378509839.a n = A163676 (n + 1)

theorem P16943748916378509839.correct : P16943748916378509839.Spec := by
  intro n
  simp only [A163676, Nat.add_sub_cancel]

end A163676

/-! ## A163676.P17992054359714108268

`A155151(C(row(n)+1, 2)+col(n)+1)-3`
-/

namespace A163676.P17992054359714108268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) - 3

end

end A163676.P17992054359714108268

namespace A163676

/-- `A155151(C(row(n)+1, 2)+col(n)+1)-3` -/
def P17992054359714108268.Spec : Prop :=
  ∀ n, P17992054359714108268.a n = A163676 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17992054359714108268.correct : P17992054359714108268.Spec := by
  intro n
  simp only [A163676, Nat.add_sub_cancel, A163676.P17992054359714108268.a, A163676.P16943748916378509839.a, A155151, A155151.P14048722157311829906.a, A155156, A155156.P11088672852986007837.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163676

/-! ## A163676.P11425392588986971881

`6*(row(n)+col(n))+4*row(n)*col(n)+7`
-/

namespace A163676.P11425392588986971881
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) + 4 * SequenceMachineLib.triRow n * SequenceMachineLib.triCol n + 7

end

end A163676.P11425392588986971881

namespace A163676

/-- `6*(row(n)+col(n))+4*row(n)*col(n)+7` -/
def P11425392588986971881.Spec : Prop :=
  ∀ n, (P11425392588986971881.a n : ℤ) = A163676 (n + 1)

end A163676

/-! ## A163676.P12780111669661789663

`A155156(1+n)-1`
-/

namespace A163676.P12780111669661789663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155156 (1 + n) - 1

end

end A163676.P12780111669661789663

namespace A163676

/-- `A155156(1+n)-1` -/
def P12780111669661789663.Spec : Prop :=
  ∀ n, P12780111669661789663.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P2866127493338759015

`A172292(1+n)-2`
-/

namespace A163676.P2866127493338759015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172292 (1 + n) - 2

end

end A163676.P2866127493338759015

namespace A163676

/-- `A172292(1+n)-2` -/
def P2866127493338759015.Spec : Prop :=
  ∀ n, P2866127493338759015.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P16856117788610730883

`A155151(n+1)-3`
-/

namespace A163676.P16856117788610730883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155151 (n + 1) - 3

end

end A163676.P16856117788610730883

namespace A163676

/-- `A155151(n+1)-3` -/
def P16856117788610730883.Spec : Prop :=
  ∀ n, P16856117788610730883.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P1380894612759057389

`2*A144562(n+1)+1`
-/

namespace A163676.P1380894612759057389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144562 (n + 1) + 1

end

end A163676.P1380894612759057389

namespace A163676

/-- `2*A144562(n+1)+1` -/
def P1380894612759057389.Spec : Prop :=
  ∀ n, P1380894612759057389.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P5322270419579335979

`2*A083487(n+1)-1`
-/

namespace A163676.P5322270419579335979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083487 (n + 1) - 1

end

end A163676.P5322270419579335979

namespace A163676

/-- `2*A083487(n+1)-1` -/
def P5322270419579335979.Spec : Prop :=
  ∀ n, P5322270419579335979.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P4813436044368529777

`2*A154680(n+1)+3`
-/

namespace A163676.P4813436044368529777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154680 (n + 1) + 3

end

end A163676.P4813436044368529777

namespace A163676

/-- `2*A154680(n+1)+3` -/
def P4813436044368529777.Spec : Prop :=
  ∀ n, P4813436044368529777.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P17577420909001413416

`2*A144650(n+1)-3`
-/

namespace A163676.P17577420909001413416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144650 (n + 1) - 3

end

end A163676.P17577420909001413416

namespace A163676

/-- `2*A144650(n+1)-3` -/
def P17577420909001413416.Spec : Prop :=
  ∀ n, P17577420909001413416.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P4041084556409764895

`2*A154684(n+1)+5`
-/

namespace A163676.P4041084556409764895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154684 (n + 1) + 5

end

end A163676.P4041084556409764895

namespace A163676

/-- `2*A154684(n+1)+5` -/
def P4041084556409764895.Spec : Prop :=
  ∀ n, P4041084556409764895.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P3401910039880819330

`2*A155705(n+1)-5`
-/

namespace A163676.P3401910039880819330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155705 (n + 1) - 5

end

end A163676.P3401910039880819330

namespace A163676

/-- `2*A155705(n+1)-5` -/
def P3401910039880819330.Spec : Prop :=
  ∀ n, P3401910039880819330.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P14618944455830350581

`2*(A155546(n+1)+4)+1`
-/

namespace A163676.P14618944455830350581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155546 (n + 1) + 4) + 1

end

end A163676.P14618944455830350581

namespace A163676

/-- `2*(A155546(n+1)+4)+1` -/
def P14618944455830350581.Spec : Prop :=
  ∀ n, P14618944455830350581.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P11657283896224488755

`2*(A155550(n+1)+5)+1`
-/

namespace A163676.P11657283896224488755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155550 (n + 1) + 5) + 1

end

end A163676.P11657283896224488755

namespace A163676

/-- `2*(A155550(n+1)+5)+1` -/
def P11657283896224488755.Spec : Prop :=
  ∀ n, P11657283896224488755.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P11294563521775893906

`A144562(n+1)+A083487(n+1)`
-/

namespace A163676.P11294563521775893906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144562 (n + 1) + A083487 (n + 1)

end

end A163676.P11294563521775893906

namespace A163676

/-- `A144562(n+1)+A083487(n+1)` -/
def P11294563521775893906.Spec : Prop :=
  ∀ n, P11294563521775893906.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P13757201527812801372

`A154680(n+1)+A144650(n+1)`
-/

namespace A163676.P13757201527812801372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154680 (n + 1) + A144650 (n + 1)

end

end A163676.P13757201527812801372

namespace A163676

/-- `A154680(n+1)+A144650(n+1)` -/
def P13757201527812801372.Spec : Prop :=
  ∀ n, P13757201527812801372.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P6607175570004628070

`A163652(n+1)+A144670(n+1)`
-/

namespace A163676.P6607175570004628070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163652 (n + 1) + A144670 (n + 1)

end

end A163676.P6607175570004628070

namespace A163676

/-- `A163652(n+1)+A144670(n+1)` -/
def P6607175570004628070.Spec : Prop :=
  ∀ n, P6607175570004628070.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P7337809255353145967

`A155550(n+1)+A154631(n+1)`
-/

namespace A163676.P7337809255353145967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155550 (n + 1) + A154631 (n + 1)

end

end A163676.P7337809255353145967

namespace A163676

/-- `A155550(n+1)+A154631(n+1)` -/
def P7337809255353145967.Spec : Prop :=
  ∀ n, P7337809255353145967.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P6759641878201664300

`A155546(n+1)+A154685(n+1)`
-/

namespace A163676.P6759641878201664300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155546 (n + 1) + A154685 (n + 1)

end

end A163676.P6759641878201664300

namespace A163676

/-- `A155546(n+1)+A154685(n+1)` -/
def P6759641878201664300.Spec : Prop :=
  ∀ n, P6759641878201664300.a n = A163676 (n + 1)

end A163676

/-! ## A163676.P162534444050060090

`A155705(n+1)+A154684(n+1)`
-/

namespace A163676.P162534444050060090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155705 (n + 1) + A154684 (n + 1)

end

end A163676.P162534444050060090

namespace A163676

/-- `A155705(n+1)+A154684(n+1)` -/
def P162534444050060090.Spec : Prop :=
  ∀ n, P162534444050060090.a n = A163676 (n + 1)

end A163676

/-!
# A163678: Smaller prime p in Ormiston pairs (p, q) with q - p = 18.

The programs for A163678, there is no canonical definition to state claims against.
-/

/-! ## A163678.P6851740470290980666

`∩[A069567(n+1), A209875(n+1)]`
-/

namespace A163678.P6851740470290980666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209875 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163678.P6851740470290980666

/-! ## A163678.P738564285311748127

`∩[A072274(2*n+1), A209875(n+2)]`
-/

namespace A163678.P738564285311748127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072274 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209875 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163678.P738564285311748127

/-! ## A163678.P9779914262014920424

`∩[A031936(n+1), A069567(n+1)]`
-/

namespace A163678.P9779914262014920424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163678.P9779914262014920424

/-! ## A163678.P16772401172146460082

`p?[A072274(2*(n+1))-18]`
-/

namespace A163678.P16772401172146460082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072274 (2 * (n + 1)) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163678.P16772401172146460082

/-! ## A163678.P17749423801619051554

`A069567(A005100(n+1)%A224774(n+1))`
-/

namespace A163678.P17749423801619051554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069567 (Int.tmod (A005100 (n + 1)) (A224774 (n + 1))).toNat

end

end A163678.P17749423801619051554

/-!
# A163679: Smaller prime p in Ormiston pairs (p, q) with q - p = 36.

The programs for A163679, there is no canonical definition to state claims against.
-/

/-! ## A163679.P2299424102022081446

`∩[A069567(n+1), A134117(n+1)]`
-/

namespace A163679.P2299424102022081446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163679.P2299424102022081446

/-! ## A163679.P6726725405816245698

`∩[A072274(2*n+1), A134117(n+2)]`
-/

namespace A163679.P6726725405816245698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072274 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134117 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163679.P6726725405816245698

/-!
# A163680: Smaller prime p in Ormiston pairs (p, q) with q - p = 54.

The programs for A163680, there is no canonical definition to state claims against.
-/

/-! ## A163680.P13130613745585410705

`∩[A069567(n+1), A204666(n+1)]`
-/

namespace A163680.P13130613745585410705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204666 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163680.P13130613745585410705

/-! ## A163680.P2243280849518186008

`∩[A072274(2*n+3), A204666(n+1)]`
-/

namespace A163680.P2243280849518186008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072274 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204666 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163680.P2243280849518186008

/-!
# A163683: a(n) = n^2*(2*n + 5).

The programs for A163683, the canonical program `A163683.P9077121025577207897` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163683 has offset 0).

The definition of A163683 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(2*n+5)` (program `A163683.P9077121025577207897`, by `A163683.P9077121025577207897.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163683.P9077121025577207897

`n²*(2*n+5)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163683

/-- `n²*(2*n+5)` -/
def P9077121025577207897.Spec : Prop :=
  ∀ n, (P9077121025577207897.a n : ℤ) = A163683 n

theorem P9077121025577207897.correct : P9077121025577207897.Spec := by
  intro n
  simp only [A163683]

end A163683

/-! ## A163683.P8962607101422711974

`ogf((7x+8x^2-3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A163683.P8962607101422711974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 8, -3] [1, -4, 6, -4, 1] n

end

end A163683.P8962607101422711974

namespace A163683

/-- `ogf((7x+8x^2-3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P8962607101422711974.Spec : Prop :=
  ∀ n, P8962607101422711974.a n = A163683 n

/-- Found by the tactic `generating_function`. -/
theorem P8962607101422711974.correct : P8962607101422711974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163683, Nat.add_sub_cancel, A163683.P8962607101422711974.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A163683

/-! ## A163683.P13346054015493315917

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=7, a(2)=36, a(3)=99`
-/

namespace A163683.P13346054015493315917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 7, 36, 99] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A163683.P13346054015493315917

namespace A163683

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13346054015493315917.Spec : Prop :=
  ∀ n, P13346054015493315917.a n = A163683 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13346054015493315917.correct : P13346054015493315917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A163683, Nat.add_sub_cancel, A163683.P13346054015493315917.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A163683, Nat.add_sub_cancel, A163683.P13346054015493315917.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A163683

/-! ## A163683.P17082008611959657545

`∑{#}[n-1, 4*(#+1)*n+2*(#+1)+2*n-1]`
-/

namespace A163683.P17082008611959657545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((4 * (k + 1) * n + 2 * (k + 1) + 2 * n : ℤ) - 1)

end

end A163683.P17082008611959657545

namespace A163683

/-- `∑{#}[n-1, 4*(#+1)*n+2*(#+1)+2*n-1]` -/
def P17082008611959657545.Spec : Prop :=
  ∀ n, P17082008611959657545.a n = A163683 n

end A163683

/-! ## A163683.P13494367047588026902

`n*∑[a(n-1)+4]` with `a(0)=0, a(1)=7`
-/

namespace A163683.P13494367047588026902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163683.P13494367047588026902

namespace A163683

/-- `n*∑[a(n-1)+4]` -/
def P13494367047588026902.Spec : Prop :=
  ∀ n, (P13494367047588026902.a n : ℤ) = A163683 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13494367047588026902.correct : P13494367047588026902.Spec := by
  sequence_tactic Tactics.keepers_merged [A163683] [A163683.P13494367047588026902.f1, A163683.P13494367047588026902.a, A163683.P9077121025577207897.a] []

end A163683

/-! ## A163683.P3395997984986803490

`n*∑[record[xor(3, n)]]-3*n`
-/

namespace A163683.P3395997984986803490
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - (3 * n : ℤ)

end

end A163683.P3395997984986803490

namespace A163683

/-- `n*∑[record[xor(3, n)]]-3*n` -/
def P3395997984986803490.Spec : Prop :=
  ∀ n, P3395997984986803490.a n = A163683 n

end A163683

/-! ## A163683.P17146651882358510620

`record[2*n*(3-n)²]-n²`
-/

namespace A163683.P17146651882358510620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * (3 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n ^ 2 : ℤ)

end

end A163683.P17146651882358510620

namespace A163683

/-- `record[2*n*(3-n)²]-n²` -/
def P17146651882358510620.Spec : Prop :=
  ∀ n, P17146651882358510620.a n = A163683 n

end A163683

/-! ## A163683.P13504156753501738357

`n*C(2*n+3, 2)-3*n`
-/

namespace A163683.P13504156753501738357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * Nat.choose (2 * n + 3) 2 : ℤ) - (3 * n : ℤ)

end

end A163683.P13504156753501738357

namespace A163683

/-- `n*C(2*n+3, 2)-3*n` -/
def P13504156753501738357.Spec : Prop :=
  ∀ n, P13504156753501738357.a n = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P13504156753501738357.correct : P13504156753501738357.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P13504156753501738357.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P8039839405307610125

`lcm(n, n*(2*n*(n+2)+n))`
-/

namespace A163683.P8039839405307610125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n * (2 * (n * (n + 2)) + n))

end

end A163683.P8039839405307610125

namespace A163683

/-- `lcm(n, n*(2*n*(n+2)+n))` -/
def P8039839405307610125.Spec : Prop :=
  ∀ n, (P8039839405307610125.a n : ℤ) = A163683 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P8039839405307610125.correct : P8039839405307610125.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P8039839405307610125.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A163683

/-! ## A163683.P14977192199158650046

`2*n+(n+3)*C(2*n, 2)+n`
-/

namespace A163683.P14977192199158650046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + ((n + 3) * Nat.choose (2 * n) 2 + n)

end

end A163683.P14977192199158650046

namespace A163683

/-- `2*n+(n+3)*C(2*n, 2)+n` -/
def P14977192199158650046.Spec : Prop :=
  ∀ n, (P14977192199158650046.a n : ℤ) = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P14977192199158650046.correct : P14977192199158650046.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P14977192199158650046.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P12533440614353423039

`(2*n+1)*record[n*(n-2)]-2*n`
-/

namespace A163683.P12533440614353423039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (2 * n : ℤ)

end

end A163683.P12533440614353423039

namespace A163683

/-- `(2*n+1)*record[n*(n-2)]-2*n` -/
def P12533440614353423039.Spec : Prop :=
  ∀ n, P12533440614353423039.a n = A163683 n

end A163683

/-! ## A163683.P4007216400687778440

`(2*n+1)*(n+2)*gcd(n, 2*n)-2*n`
-/

namespace A163683.P4007216400687778440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * ((n + 2) * Nat.gcd n (2 * n)) : ℤ) - (2 * n : ℤ)

end

end A163683.P4007216400687778440

namespace A163683

/-- `(2*n+1)*(n+2)*gcd(n, 2*n)-2*n` -/
def P4007216400687778440.Spec : Prop :=
  ∀ n, P4007216400687778440.a n = A163683 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P4007216400687778440.correct : P4007216400687778440.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P4007216400687778440.a, A163683.P9077121025577207897.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A163683

/-! ## A163683.P4205690708520470047

`(2*n+1)*n*(n+2)-and(2*n+1, 2*n)`
-/

namespace A163683.P4205690708520470047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (n * (n + 2)) : ℤ) - (Nat.land (2 * n + 1) (2 * n) : ℤ)

end

end A163683.P4205690708520470047

namespace A163683

/-- `(2*n+1)*n*(n+2)-and(2*n+1, 2*n)` -/
def P4205690708520470047.Spec : Prop :=
  ∀ n, P4205690708520470047.a n = A163683 n

end A163683

/-! ## A163683.P9544619426630282768

`A163832(n)-n`
-/

namespace A163683.P9544619426630282768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163832 n - (n : ℤ)

end

end A163683.P9544619426630282768

namespace A163683

/-- `A163832(n)-n` -/
def P9544619426630282768.Spec : Prop :=
  ∀ n, P9544619426630282768.a n = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P9544619426630282768.correct : P9544619426630282768.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P9544619426630282768.a, A163683.P9077121025577207897.a, A163832, A163832.P13239804443281733024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P16985320947863040715

`A163815(n)-3*n`
-/

namespace A163683.P16985320947863040715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163815 n - (3 * n : ℤ)

end

end A163683.P16985320947863040715

namespace A163683

/-- `A163815(n)-3*n` -/
def P16985320947863040715.Spec : Prop :=
  ∀ n, P16985320947863040715.a n = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P16985320947863040715.correct : P16985320947863040715.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P16985320947863040715.a, A163683.P9077121025577207897.a, A163815, A163815.P6753554903624383614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P2987755421386445491

`A099721(n)+(2*n)²`
-/

namespace A163683.P2987755421386445491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099721 n + ((2 * n) ^ 2 : ℤ)

end

end A163683.P2987755421386445491

namespace A163683

/-- `A099721(n)+(2*n)²` -/
def P2987755421386445491.Spec : Prop :=
  ∀ n, P2987755421386445491.a n = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P2987755421386445491.correct : P2987755421386445491.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P2987755421386445491.a, A163683.P9077121025577207897.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P716338547356689583

`A275709(n)+2*n²`
-/

namespace A163683.P716338547356689583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275709 n + (2 * n ^ 2 : ℤ)

end

end A163683.P716338547356689583

namespace A163683

/-- `A275709(n)+2*n²` -/
def P716338547356689583.Spec : Prop :=
  ∀ n, P716338547356689583.a n = A163683 n

/-- Found by the tactic `unfold_references`. -/
theorem P716338547356689583.correct : P716338547356689583.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P716338547356689583.a, A163683.P9077121025577207897.a, A275709, A275709.P9405816799488244254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P3526840778308968490

`n²+A258617(n)/2`
-/

namespace A163683.P3526840778308968490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) + (A258617 n : ℚ) / 2

end

end A163683.P3526840778308968490

namespace A163683

/-- `n²+A258617(n)/2` -/
def P3526840778308968490.Spec : Prop :=
  ∀ n, P3526840778308968490.a n = (A163683 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3526840778308968490.correct : P3526840778308968490.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P3526840778308968490.a, A163683.P9077121025577207897.a, A258617, A258617.P17463677008758038945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P839109210191378073

`(A258618(n)+n²)/2`
-/

namespace A163683.P839109210191378073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258618 n + (n ^ 2 : ℤ) : ℚ) / 2

end

end A163683.P839109210191378073

namespace A163683

/-- `(A258618(n)+n²)/2` -/
def P839109210191378073.Spec : Prop :=
  ∀ n, P839109210191378073.a n = (A163683 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P839109210191378073.correct : P839109210191378073.Spec := by
  intro n
  simp only [A163683, Nat.add_sub_cancel, A163683.P839109210191378073.a, A163683.P9077121025577207897.a, A258618, A258618.P12239949455466632365.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163683

/-! ## A163683.P13221198423598051783

`∑[2*A270710(n)]+2-n`
-/

namespace A163683.P13221198423598051783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A270710 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 - (n : ℤ)

end

end A163683.P13221198423598051783

namespace A163683

/-- `∑[2*A270710(n)]+2-n` -/
def P13221198423598051783.Spec : Prop :=
  ∀ n, P13221198423598051783.a n = A163683 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13221198423598051783.correct : P13221198423598051783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163683] [A163683.P13221198423598051783.f1, A163683.P13221198423598051783.a, A163683.P9077121025577207897.a] [A270710, A270710.P7193795266762276404.a]

end A163683

/-!
# A163684: Number of n X n binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163684, there is no canonical definition to state claims against.
-/

/-! ## A163684.P18111700653991474776

`A391818((n+1)²+n²)`
-/

namespace A163684.P18111700653991474776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 ((n + 1) ^ 2 + n ^ 2)

end

end A163684.P18111700653991474776

/-!
# A163685: Number of n X 2 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163685, the canonical program `A163685.P10654618114412449373` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163685 has offset 1).

The definition of A163685 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163685.P2829385359626781563

`ogf((1+x+x^3+x^4-x^5)/(1-2x+x^2-x^4))`
-/

namespace A163685.P2829385359626781563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 1, 1, -1] [1, -2, 1, 0, -1] n

end

end A163685.P2829385359626781563

namespace A163685

/-- `ogf((1+x+x^3+x^4-x^5)/(1-2x+x^2-x^4))` -/
def P2829385359626781563.Spec : Prop :=
  ∀ n, P2829385359626781563.a n = A163685 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2829385359626781563.correct : P2829385359626781563.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163685, Nat.add_sub_cancel, A163685.P2829385359626781563.a, A163685.P10654618114412449373.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A163685

/-! ## A163685.P10654618114412449373

`2*a(n-1)-a(n-2)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=8, a(4)=13, a(5)=20`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163685

/-- `2*a(n-1)-a(n-2)+a(n-4)` -/
def P10654618114412449373.Spec : Prop :=
  ∀ n, P10654618114412449373.a n = A163685 (n + 1)

theorem P10654618114412449373.correct : P10654618114412449373.Spec := by
  intro n
  simp only [A163685, Nat.add_sub_cancel]

end A163685

/-! ## A163685.P15715206836726729191

`A169985(n)+record[Δ[A226956(n)]]`
-/

namespace A163685.P15715206836726729191
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163685.P15715206836726729191

namespace A163685

/-- `A169985(n)+record[Δ[A226956(n)]]` -/
def P15715206836726729191.Spec : Prop :=
  ∀ n, P15715206836726729191.a n = A163685 (n + 1)

end A163685

/-! ## A163685.P14988478946614618577

`A169985(n)+Δ[A226956(n+2)]`
-/

namespace A163685.P14988478946614618577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 n + (f1 (n + 1) - f1 n)

end

end A163685.P14988478946614618577

namespace A163685

/-- `A169985(n)+Δ[A226956(n+2)]` -/
def P14988478946614618577.Spec : Prop :=
  ∀ n, P14988478946614618577.a n = A163685 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14988478946614618577.correct : P14988478946614618577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163685] [A163685.P14988478946614618577.f1, A163685.P14988478946614618577.a, A163685.P10654618114412449373.a] [A169985, A169985.P6149354836751180711.a, A226956, A226956.P12621786179869718558.a]

end A163685

/-! ## A163685.P12093392908331353747

`record[A226956(n)-Δ[A329723(n)]]`
-/

namespace A163685.P12093392908331353747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329723 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163685.P12093392908331353747

namespace A163685

/-- `record[A226956(n)-Δ[A329723(n)]]` -/
def P12093392908331353747.Spec : Prop :=
  ∀ n, P12093392908331353747.a n = A163685 (n + 1)

end A163685

/-!
# A163686: Number of n X 3 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163686, the canonical program `A163686.P11105858877473574905` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163686 has offset 1).

The definition of A163686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 307 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163686.P11105858877473574905

`ogf((1+2x^2-6x^3+10x^4-4x^5-2x^6+4x^7+6x^8+2x^9-3x^10-2x^11)/(1-5x+10x^2-10x^3+2x^4+6x^5-6x^6+2x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163686

/-- `ogf((1+2x^2-6x^3+10x^4-4x^5-2x^6+4x^7+6x^8+2x^9-3x^10-2x^11)/(1-5x+10x^2-10x^3+2x^4+6x^5-6x^6+2x^7+x^8-x^9))` -/
def P11105858877473574905.Spec : Prop :=
  ∀ n, P11105858877473574905.a n = A163686 (n + 1)

theorem P11105858877473574905.correct : P11105858877473574905.Spec := by
  intro n
  simp only [A163686, Nat.add_sub_cancel]

end A163686

/-! ## A163686.P7033475336140004576

`A391818(∑[n+3]+1)`
-/

namespace A163686.P7033475336140004576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A163686.P7033475336140004576

namespace A163686

/-- `A391818(∑[n+3]+1)` -/
def P7033475336140004576.Spec : Prop :=
  ∀ n, P7033475336140004576.a n = A163686 (n + 1)

end A163686

/-! ## A163686.P3719603684060733163

`record[A391818(n+1)/A051142(n+3)]`
-/

namespace A163686.P3719603684060733163
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A391818 (n + 1) : ℚ) / (A051142 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163686.P3719603684060733163

namespace A163686

/-- `record[A391818(n+1)/A051142(n+3)]` -/
def P3719603684060733163.Spec : Prop :=
  ∀ n, P3719603684060733163.a n = (A163686 (n + 1) : ℚ)

end A163686

/-!
# A163687: Number of n X 4 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163687, there is no canonical definition to state claims against.
-/

/-! ## A163687.P350337010615585105

`A391818(∑[n+4]+3)`
-/

namespace A163687.P350337010615585105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A163687.P350337010615585105

/-!
# A163688: Number of n X 5 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163688, there is no canonical definition to state claims against.
-/

/-! ## A163688.P17116494710722290955

`A391818(A374005(n+1))`
-/

namespace A163688.P17116494710722290955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374005 (n + 1)).toNat

end

end A163688.P17116494710722290955

/-!
# A163689: Number of n X 6 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163689, there is no canonical definition to state claims against.
-/

/-! ## A163689.P711200612522098081

`A391818(A374007(n+1))`
-/

namespace A163689.P711200612522098081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374007 (n + 1)).toNat

end

end A163689.P711200612522098081

/-!
# A163690: Number of n X 7 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163690, there is no canonical definition to state claims against.
-/

/-! ## A163690.P7845730840237922961

`A391818(A374008(n+1))`
-/

namespace A163690.P7845730840237922961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374008 (n + 1)).toNat

end

end A163690.P7845730840237922961

/-!
# A163691: Number of n X 8 binary arrays with all 1's connected, a path of 1's from upper left corner to lower right corner, and no 1 having more than two 1's adjacent.

The programs for A163691, there is no canonical definition to state claims against.
-/

/-! ## A163691.P12032270730380931322

`A391818(A374009(n+1))`
-/

namespace A163691.P12032270730380931322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374009 (n + 1)).toNat

end

end A163691.P12032270730380931322

/-!
# A163692: Number of n X 9 binary arrays with all 1s connected, a path of 1s from upper left corner to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163692, there is no canonical definition to state claims against.
-/

/-! ## A163692.P6417966984977352808

`A391818(A374010(n+1))`
-/

namespace A163692.P6417966984977352808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374010 (n + 1)).toNat

end

end A163692.P6417966984977352808

/-!
# A163693: Number of n X 10 binary arrays with all 1's connected, a path of 1's from upper left corner to lower right corner, and no 1 having more than two 1's adjacent.

The programs for A163693, there is no canonical definition to state claims against.
-/

/-! ## A163693.P1820487563628632060

`A391818(A374011(n+1))`
-/

namespace A163693.P1820487563628632060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391818 (A374011 (n + 1)).toNat

end

end A163693.P1820487563628632060

/-!
# A163694: Number of n X n binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163694, there is no canonical definition to state claims against.
-/

/-! ## A163694.P17199117102492931234

`A391823(∑[4*n]+1)`
-/

namespace A163694.P17199117102492931234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391823 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A163694.P17199117102492931234

/-!
# A163695: Number of n X 2 binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163695, the canonical program `A163695.P11478173791877846260` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163695 has offset 1).

The definition of A163695 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163695.P13200135775334676287

`ogf((2+3x-x^3)/(1-x-x^2))`
-/

namespace A163695.P13200135775334676287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, 0, -1] [1, -1, -1] n

end

end A163695.P13200135775334676287

namespace A163695

/-- `ogf((2+3x-x^3)/(1-x-x^2))` -/
def P13200135775334676287.Spec : Prop :=
  ∀ n, P13200135775334676287.a n = A163695 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13200135775334676287.correct : P13200135775334676287.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163695, Nat.add_sub_cancel, A163695.P13200135775334676287.a, A163695.P11478173791877846260.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A163695

/-! ## A163695.P11478173791877846260

`a(n-1)+a(n-2)` with `a(0)=2, a(1)=5, a(2)=7, a(3)=11`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163695

/-- `a(n-1)+a(n-2)` -/
def P11478173791877846260.Spec : Prop :=
  ∀ n, (P11478173791877846260.a n : ℤ) = A163695 (n + 1)

theorem P11478173791877846260.correct : P11478173791877846260.Spec := by
  intro n
  simp only [A163695, Nat.add_sub_cancel]

end A163695

/-! ## A163695.P17078446950510651341

`round(ϕ*a(n-1))` with `a(0)=2, a(1)=5, a(2)=7`
-/

namespace A163695.P17078446950510651341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5, 7] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))

end

end A163695.P17078446950510651341

namespace A163695

/-- `round(ϕ*a(n-1))` -/
def P17078446950510651341.Spec : Prop :=
  ∀ n, P17078446950510651341.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P251930000435744318

`a(n-1)-(char[3]-a(n-2))` with `a(0)=2, a(1)=5`
-/

namespace A163695.P251930000435744318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A163695.P251930000435744318

namespace A163695

/-- `a(n-1)-(char[3]-a(n-2))` -/
def P251930000435744318.Spec : Prop :=
  ∀ n, P251930000435744318.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P11285655004862068289

`record[a(n-1)-floor(-a(n-2))]` with `a(0)=2, a(1)=5, a(2)=2, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A163695.P11285655004862068289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 5, 2, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163695.P11285655004862068289

namespace A163695

/-- `record[a(n-1)-floor(-a(n-2))]` -/
def P11285655004862068289.Spec : Prop :=
  ∀ n, P11285655004862068289.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P7446427469426939896

`record[a(n-1)-round(-a(n-2))]` with `a(0)=2, a(1)=5, a(2)=2, a(3)=1`

`round` is left out, it is the identity on integers.
-/

namespace A163695.P7446427469426939896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 5, 2, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163695.P7446427469426939896

namespace A163695

/-- `record[a(n-1)-round(-a(n-2))]` -/
def P7446427469426939896.Spec : Prop :=
  ∀ n, P7446427469426939896.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P17508356812460711094

`char[1]+∑[A169985(n)]+1`
-/

namespace A163695.P17508356812460711094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A163695.P17508356812460711094

namespace A163695

/-- `char[1]+∑[A169985(n)]+1` -/
def P17508356812460711094.Spec : Prop :=
  ∀ n, P17508356812460711094.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P4681516240558318299

`char[1]+∑[char[1]+A000032(n)]`
-/

namespace A163695.P4681516240558318299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ) + A000032 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A163695.P4681516240558318299

namespace A163695

/-- `char[1]+∑[char[1]+A000032(n)]` -/
def P4681516240558318299.Spec : Prop :=
  ∀ n, P4681516240558318299.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P1127918042049466504

`char[1]+record[A000032(char[2]+n)]`
-/

namespace A163695.P1127918042049466504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ((if ∃ j, f3 j = n then 1 else 0) + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A163695.P1127918042049466504

namespace A163695

/-- `char[1]+record[A000032(char[2]+n)]` -/
def P1127918042049466504.Spec : Prop :=
  ∀ n, P1127918042049466504.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P5036215666004780192

`xor(C(n, n²), A000032(n+2))`
-/

namespace A163695.P5036215666004780192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Nat.choose n (n ^ 2) : ℤ) (A000032 (n + 2))

end

end A163695.P5036215666004780192

namespace A163695

/-- `xor(C(n, n²), A000032(n+2))` -/
def P5036215666004780192.Spec : Prop :=
  ∀ n, P5036215666004780192.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P2527168463108149397

`round(ratio[A000045(n+3)]^(n+2))`
-/

namespace A163695.P2527168463108149397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((f1 (n + 1) : ℚ) / (f1 n : ℚ)) ^ (n + 2))

end

end A163695.P2527168463108149397

namespace A163695

/-- `round(ratio[A000045(n+3)]^(n+2))` -/
def P2527168463108149397.Spec : Prop :=
  ∀ n, P2527168463108149397.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P7272023563865904746

`char[1]+A000032(ceil(sqrt(n*(n+4))))`
-/

namespace A163695.P7272023563865904746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A000032 ⌈Real.sqrt (n * (n + 4) : ℝ)⌉.toNat

end

end A163695.P7272023563865904746

namespace A163695

/-- `char[1]+A000032(ceil(sqrt(n*(n+4))))` -/
def P7272023563865904746.Spec : Prop :=
  ∀ n, P7272023563865904746.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P14779962430561086680

`A288219(n)+A063524(n)`
-/

namespace A163695.P14779962430561086680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n + A063524 n

end

end A163695.P14779962430561086680

namespace A163695

/-- `A288219(n)+A063524(n)` -/
def P14779962430561086680.Spec : Prop :=
  ∀ n, P14779962430561086680.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P3900621976241593261

`A288219(n)-A159075(n)`
-/

namespace A163695.P3900621976241593261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n - A159075 n

end

end A163695.P3900621976241593261

namespace A163695

/-- `A288219(n)-A159075(n)` -/
def P3900621976241593261.Spec : Prop :=
  ∀ n, P3900621976241593261.a n = A163695 (n + 1)

end A163695

/-! ## A163695.P11744107467054111572

`A104435(n+1)+A014739(n)`
-/

namespace A163695.P11744107467054111572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104435 (n + 1) + A014739 n

end

end A163695.P11744107467054111572

namespace A163695

/-- `A104435(n+1)+A014739(n)` -/
def P11744107467054111572.Spec : Prop :=
  ∀ n, P11744107467054111572.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11744107467054111572.correct : P11744107467054111572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P11744107467054111572.a, A163695.P11478173791877846260.a] [A014739, A014739.P6366722670631811608.a, A104435, A104435.P924208720899666777.a]

end A163695

/-! ## A163695.P14603059879817103975

`A163733(n+1)+A000285(n)`
-/

namespace A163695.P14603059879817103975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (n + 1) + A000285 n

end

end A163695.P14603059879817103975

namespace A163695

/-- `A163733(n+1)+A000285(n)` -/
def P14603059879817103975.Spec : Prop :=
  ∀ n, P14603059879817103975.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14603059879817103975.correct : P14603059879817103975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P14603059879817103975.a, A163695.P11478173791877846260.a] [A000285, A000285.P4375140302630972773.a, A163733, A163733.P10566443872996321996.a]

end A163695

/-! ## A163695.P14015511636761609973

`A169985(n)+A000204(n+1)`
-/

namespace A163695.P14015511636761609973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 n + A000204 (n + 1)

end

end A163695.P14015511636761609973

namespace A163695

/-- `A169985(n)+A000204(n+1)` -/
def P14015511636761609973.Spec : Prop :=
  ∀ n, P14015511636761609973.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14015511636761609973.correct : P14015511636761609973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P14015511636761609973.a, A163695.P11478173791877846260.a] [A000204, A000204.P16665566879852712575.a, A169985, A169985.P6149354836751180711.a]

end A163695

/-! ## A163695.P15438687943632502104

`A001610(n)+A169985(n)+1`
-/

namespace A163695.P15438687943632502104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n + (A169985 n + 1)

end

end A163695.P15438687943632502104

namespace A163695

/-- `A001610(n)+A169985(n)+1` -/
def P15438687943632502104.Spec : Prop :=
  ∀ n, P15438687943632502104.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15438687943632502104.correct : P15438687943632502104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P15438687943632502104.a, A163695.P11478173791877846260.a] [A001610, A001610.P768124038299274592.a, A169985, A169985.P6149354836751180711.a]

end A163695

/-! ## A163695.P1472629555100703431

`A373566(n)+A128588(n+1)`
-/

namespace A163695.P1472629555100703431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373566 n + A128588 (n + 1)

end

end A163695.P1472629555100703431

namespace A163695

/-- `A373566(n)+A128588(n+1)` -/
def P1472629555100703431.Spec : Prop :=
  ∀ n, P1472629555100703431.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1472629555100703431.correct : P1472629555100703431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P1472629555100703431.a, A163695.P11478173791877846260.a] [A128588, A128588.P3651552534347073619.a, A373566, A373566.P5157134453378657965.a]

end A163695

/-! ## A163695.P5112573634501403937

`A001610(n)+A324015(n)+2`
-/

namespace A163695.P5112573634501403937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n + (A324015 n + 2)

end

end A163695.P5112573634501403937

namespace A163695

/-- `A001610(n)+A324015(n)+2` -/
def P5112573634501403937.Spec : Prop :=
  ∀ n, P5112573634501403937.a n = A163695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5112573634501403937.correct : P5112573634501403937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163695] [A163695.P5112573634501403937.a, A163695.P11478173791877846260.a] [A001610, A001610.P768124038299274592.a, A324015, A324015.P10072133132101994897.a]

end A163695

/-!
# A163696: Number of n X 3 binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163696, the canonical program `A163696.P4672222350668468528` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163696 has offset 1).

The definition of A163696 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 307 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163696.P4672222350668468528

`ogf((3-x-x^2+x^4+5x^6-x^7-2x^8)/(1-4x+5x^2-2x^3-x^4+2x^5-x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163696

/-- `ogf((3-x-x^2+x^4+5x^6-x^7-2x^8)/(1-4x+5x^2-2x^3-x^4+2x^5-x^6))` -/
def P4672222350668468528.Spec : Prop :=
  ∀ n, P4672222350668468528.a n = A163696 (n + 1)

theorem P4672222350668468528.correct : P4672222350668468528.Spec := by
  intro n
  simp only [A163696, Nat.add_sub_cancel]

end A163696

/-! ## A163696.P8339191324832260699

`A391823(∑[n+3]+1)`
-/

namespace A163696.P8339191324832260699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391823 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A163696.P8339191324832260699

namespace A163696

/-- `A391823(∑[n+3]+1)` -/
def P8339191324832260699.Spec : Prop :=
  ∀ n, P8339191324832260699.a n = A163696 (n + 1)

end A163696

/-!
# A163697: Number of n X 4 binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163697, the canonical program `A163697.P13806731702919110355` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163697 has offset 1).

The definition of A163697 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163697.P13806731702919110355

`ogf((4-3x+6x^2-4x^3-5x^4+3x^5+132x^6+58x^7+18x^8-54x^9-114x^10-46x^11-19x^12-33x^13-13x^14)/(1-6x+13x^2-14x^3+7x^4+9x^5-16x^6+8x^7-2x^8-11x^9-x^10-3x^11-4x^12-x^13))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163697

/-- `ogf((4-3x+6x^2-4x^3-5x^4+3x^5+132x^6+58x^7+18x^8-54x^9-114x^10-46x^11-19x^12-33x^13-13x^14)/(1-6x+13x^2-14x^3+7x^4+9x^5-16x^6+8x^7-2x^8-11x^9-x^10-3x^11-4x^12-x^13))` -/
def P13806731702919110355.Spec : Prop :=
  ∀ n, P13806731702919110355.a n = A163697 (n + 1)

theorem P13806731702919110355.correct : P13806731702919110355.Spec := by
  intro n
  simp only [A163697, Nat.add_sub_cancel]

end A163697

/-! ## A163697.P13461153897823214327

`A391823(A141214(n+1))`
-/

namespace A163697.P13461153897823214327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391823 (A141214 (n + 1)).toNat

end

end A163697.P13461153897823214327

namespace A163697

/-- `A391823(A141214(n+1))` -/
def P13461153897823214327.Spec : Prop :=
  ∀ n, P13461153897823214327.a n = A163697 (n + 1)

end A163697

/-!
# A163698: Number of n X 5 binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163698, there is no canonical definition to state claims against.
-/

/-! ## A163698.P5619199232685630556

`A391823(A141214(n+2)-1)`
-/

namespace A163698.P5619199232685630556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391823 (A141214 (n + 2) - 1).toNat

end

end A163698.P5619199232685630556

/-!
# A163699: Number of n X 6 binary arrays with all 1s connected, a path of 1s from top row to lower right corner, and no 1 having more than two 1s adjacent.

The programs for A163699, there is no canonical definition to state claims against.
-/

/-! ## A163699.P13850949177684351590

`A391823(A052905(n+3))`
-/

namespace A163699.P13850949177684351590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391823 (A052905 (n + 3)).toNat

end

end A163699.P13850949177684351590

