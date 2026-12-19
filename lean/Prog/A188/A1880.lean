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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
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
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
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
# A188000: Number of nondecreasing arrangements of n numbers x(i) in -(n+5)..(n+5) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188000, there is no canonical definition to state claims against.
-/

/-! ## A188000.P14959360706014274050

`A188002(eq[7, A200370(n+1)])`
-/

namespace A188000.P14959360706014274050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200370 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188000.P14959360706014274050

/-!
# A188001: Number of nondecreasing arrangements of n numbers x(i) in -(n+6)..(n+6) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188001, there is no canonical definition to state claims against.
-/

/-! ## A188001.P6130549031071678175

`A344292(A125691(n+1))`
-/

namespace A188001.P6130549031071678175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344292 (A125691 (n + 1)).toNat

end

end A188001.P6130549031071678175

/-!
# A188003: Number of nondecreasing arrangements of 3 numbers x(i) in -(n+1)..(n+1) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188003, the canonical program `A188003.P15185431841001096043` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188003 has offset 1).

The definition of A188003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 200 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188003.P15038034181700663460

`ceil(A349538(2+n)/4)`
-/

namespace A188003.P15038034181700663460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A349538 (2 + n) : ℚ) / 4⌉

end

end A188003.P15038034181700663460

namespace A188003

/-- `ceil(A349538(2+n)/4)` -/
def P15038034181700663460.Spec : Prop :=
  ∀ n, P15038034181700663460.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P1056568414215377180

`ceil(A211432(n+2)/8)`
-/

namespace A188003.P1056568414215377180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A211432 (n + 2) : ℚ) / 8⌉

end

end A188003.P1056568414215377180

namespace A188003

/-- `ceil(A211432(n+2)/8)` -/
def P1056568414215377180.Spec : Prop :=
  ∀ n, P1056568414215377180.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P11190485543287168789

`∑[A256452(2+n)]+2`
-/

namespace A188003.P11190485543287168789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256452 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A188003.P11190485543287168789

namespace A188003

/-- `∑[A256452(2+n)]+2` -/
def P11190485543287168789.Spec : Prop :=
  ∀ n, P11190485543287168789.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P15185431841001096043

`A063468(n+2)+3+n`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A188003

/-- `A063468(n+2)+3+n` -/
def P15185431841001096043.Spec : Prop :=
  ∀ n, P15185431841001096043.a n = A188003 (n + 1)

theorem P15185431841001096043.correct : P15185431841001096043.Spec := by
  intro n
  simp only [A188003, Nat.add_sub_cancel]

end A188003

/-! ## A188003.P7746359393994139077

`∑[A338939(2*(n+2))]+2`
-/

namespace A188003.P7746359393994139077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338939 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A188003.P7746359393994139077

namespace A188003

/-- `∑[A338939(2*(n+2))]+2` -/
def P7746359393994139077.Spec : Prop :=
  ∀ n, P7746359393994139077.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P5049357454345430207

`∑[A046109(n+2)/4]+2`
-/

namespace A188003.P5049357454345430207
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046109 (n + 2) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A188003.P5049357454345430207

namespace A188003

/-- `∑[A046109(n+2)/4]+2` -/
def P5049357454345430207.Spec : Prop :=
  ∀ n, P5049357454345430207.a n = (A188003 (n + 1) : ℚ)

end A188003

/-! ## A188003.P8247233105693667104

`2*A224921(n+3)+n+3`
-/

namespace A188003.P8247233105693667104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A224921 (n + 3) + (n + 3 : ℤ)

end

end A188003.P8247233105693667104

namespace A188003

/-- `2*A224921(n+3)+n+3` -/
def P8247233105693667104.Spec : Prop :=
  ∀ n, P8247233105693667104.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P5566153374303100939

`∑[A256452(A004273(n)+5)]`
-/

namespace A188003.P5566153374303100939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256452 (A004273 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188003.P5566153374303100939

namespace A188003

/-- `∑[A256452(A004273(n)+5)]` -/
def P5566153374303100939.Spec : Prop :=
  ∀ n, P5566153374303100939.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P6329633446777573198

`∑[A000005(A170818(n+2)²)]+2`
-/

namespace A188003.P6329633446777573198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A170818 (n + 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A188003.P6329633446777573198

namespace A188003

/-- `∑[A000005(A170818(n+2)²)]+2` -/
def P6329633446777573198.Spec : Prop :=
  ∀ n, P6329633446777573198.a n = A188003 (n + 1)

end A188003

/-! ## A188003.P15742768710809589657

`∑[A002654((n+2)²)]+2`
-/

namespace A188003.P15742768710809589657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002654 ((n + 2) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A188003.P15742768710809589657

namespace A188003

/-- `∑[A002654((n+2)²)]+2` -/
def P15742768710809589657.Spec : Prop :=
  ∀ n, P15742768710809589657.a n = A188003 (n + 1)

end A188003

/-!
# A188004: Number of nondecreasing arrangements of 4 numbers x(i) in -(n+2)..(n+2) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188004, there is no canonical definition to state claims against.
-/

/-! ## A188004.P9244282040267976395

`A188002(∑[n+3]+7)`
-/

namespace A188004.P9244282040267976395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A188004.P9244282040267976395

/-!
# A188005: Number of nondecreasing arrangements of 5 numbers x(i) in -(n+3)..(n+3) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188005, there is no canonical definition to state claims against.
-/

/-! ## A188005.P9103554157549099754

`A188002(A167499(n+3))`
-/

namespace A188005.P9103554157549099754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (A167499 (n + 3)).toNat

end

end A188005.P9103554157549099754

/-!
# A188006: Number of nondecreasing arrangements of 6 numbers x(i) in -(n+4)..(n+4) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188006, there is no canonical definition to state claims against.
-/

/-! ## A188006.P17760242987353780103

`A188002(A166136(n+4))`
-/

namespace A188006.P17760242987353780103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (A166136 (n + 4)).toNat

end

end A188006.P17760242987353780103

/-!
# A188007: Number of nondecreasing arrangements of 7 numbers x(i) in -(n+5)..(n+5) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188007, there is no canonical definition to state claims against.
-/

/-! ## A188007.P12268778445671782543

`A188002(A056119(n)+28)`
-/

namespace A188007.P12268778445671782543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (A056119 n + 28).toNat

end

end A188007.P12268778445671782543

/-!
# A188008: Number of nondecreasing arrangements of 8 numbers x(i) in -(n+6)..(n+6) with the sum of sign(x(i))*x(i)^2 zero.

The programs for A188008, there is no canonical definition to state claims against.
-/

/-! ## A188008.P70858497987412573

`A188002(eq[13, A066657(n)])`
-/

namespace A188008.P70858497987412573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188002 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188008.P70858497987412573

/-!
# A188009: a(n) = [nr] - [nr-kr] - [kr], where r=(1+sqrt(5))/2, k=2, [ ]=floor.

The programs for A188009, the canonical program `A188009.P134641851213232026` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188009 has offset 1).

The definition of A188009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188009.P3107837275063577286

`Δ[floor(floor(n/ϕ)/ϕ²)]`
-/

namespace A188009.P3107837275063577286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(n : ℝ) / Real.goldenRatio⌋ : ℝ) / Real.goldenRatio ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188009.P3107837275063577286

namespace A188009

/-- `Δ[floor(floor(n/ϕ)/ϕ²)]` -/
def P3107837275063577286.Spec : Prop :=
  ∀ n, P3107837275063577286.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P8354548597534456545

`char[∩[floor((n+1)*ϕ), ceil(ϕ*n)]]`
-/

namespace A188009.P8354548597534456545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.goldenRatio⌋

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (n : ℝ)⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188009.P8354548597534456545

namespace A188009

/-- `char[∩[floor((n+1)*ϕ), ceil(ϕ*n)]]` -/
def P8354548597534456545.Spec : Prop :=
  ∀ n, (P8354548597534456545.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P8697949978490831530

`(floor((n+1)*ϕ)-1)%comp[ceil(ϕ*ceil(ϕ*n))]`
-/

namespace A188009.P8697949978490831530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (⌈Real.goldenRatio * (n : ℝ)⌉ : ℝ)⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊(n + 1 : ℝ) * Real.goldenRatio⌋ - 1) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A188009.P8697949978490831530

namespace A188009

/-- `(floor((n+1)*ϕ)-1)%comp[ceil(ϕ*ceil(ϕ*n))]` -/
def P8697949978490831530.Spec : Prop :=
  ∀ n, P8697949978490831530.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P10420938977335226363

`char[A089910(n+1)]`
-/

namespace A188009.P10420938977335226363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089910 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P10420938977335226363

namespace A188009

/-- `char[A089910(n+1)]` -/
def P10420938977335226363.Spec : Prop :=
  ∀ n, (P10420938977335226363.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P16179712628918401864

`char[A276885(n+2)]`
-/

namespace A188009.P16179712628918401864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276885 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P16179712628918401864

namespace A188009

/-- `char[A276885(n+2)]` -/
def P16179712628918401864.Spec : Prop :=
  ∀ n, (P16179712628918401864.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P8031247510797093443

`col(A215024(n)%4)`
-/

namespace A188009.P8031247510797093443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A215024 n) 4).toNat

end

end A188009.P8031247510797093443

namespace A188009

/-- `col(A215024(n)%4)` -/
def P8031247510797093443.Spec : Prop :=
  ∀ n, (P8031247510797093443.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P4534136842265633054

`and(2, A215022(n))/2`
-/

namespace A188009.P4534136842265633054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land 2 (A215022 n) : ℚ) / 2

end

end A188009.P4534136842265633054

namespace A188009

/-- `and(2, A215022(n))/2` -/
def P4534136842265633054.Spec : Prop :=
  ∀ n, P4534136842265633054.a n = (A188009 (n + 1) : ℚ)

end A188009

/-! ## A188009.P6528706707296375179

`char[Δ[A400621(n+1)]]`
-/

namespace A188009.P6528706707296375179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400621 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P6528706707296375179

namespace A188009

/-- `char[Δ[A400621(n+1)]]` -/
def P6528706707296375179.Spec : Prop :=
  ∀ n, (P6528706707296375179.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P8926383286298089465

`char[Δ[A026353(n+2)]]`
-/

namespace A188009.P8926383286298089465
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026353 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P8926383286298089465

namespace A188009

/-- `char[Δ[A026353(n+2)]]` -/
def P8926383286298089465.Spec : Prop :=
  ∀ n, (P8926383286298089465.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P578775947710555515

`char[A003623(n+1)+1]`
-/

namespace A188009.P578775947710555515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P578775947710555515

namespace A188009

/-- `char[A003623(n+1)+1]` -/
def P578775947710555515.Spec : Prop :=
  ∀ n, (P578775947710555515.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P17133168413037340474

`char[A035336(n+1)+2]`
-/

namespace A188009.P17133168413037340474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035336 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P17133168413037340474

namespace A188009

/-- `char[A035336(n+1)+2]` -/
def P17133168413037340474.Spec : Prop :=
  ∀ n, (P17133168413037340474.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P9825442265394531016

`char[comp[A188010(n+1)-1]]`
-/

namespace A188009.P9825442265394531016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188010 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188009.P9825442265394531016

namespace A188009

/-- `char[comp[A188010(n+1)-1]]` -/
def P9825442265394531016.Spec : Prop :=
  ∀ n, (P9825442265394531016.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P17415081546319095521

`char[A187952(2*(n+1))+1]`
-/

namespace A188009.P17415081546319095521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187952 (2 * (n + 1)) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P17415081546319095521

namespace A188009

/-- `char[A187952(2*(n+1))+1]` -/
def P17415081546319095521.Spec : Prop :=
  ∀ n, (P17415081546319095521.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P12422468570603560910

`char[A188016(2*(n+1))-1]`
-/

namespace A188009.P12422468570603560910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188016 (2 * (n + 1)) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188009.P12422468570603560910

namespace A188009

/-- `char[A188016(2*(n+1))-1]` -/
def P12422468570603560910.Spec : Prop :=
  ∀ n, (P12422468570603560910.a n : ℤ) = A188009 (n + 1)

end A188009

/-! ## A188009.P134641851213232026

`A096270(n-A078588(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A188009

/-- `A096270(n-A078588(n))` -/
def P134641851213232026.Spec : Prop :=
  ∀ n, P134641851213232026.a n = A188009 (n + 1)

theorem P134641851213232026.correct : P134641851213232026.Spec := by
  intro n
  simp only [A188009, Nat.add_sub_cancel]

end A188009

/-! ## A188009.P15122004135375368364

`A188432(A026351(n)-n)`
-/

namespace A188009.P15122004135375368364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188432 (A026351 n - (n : ℤ)).toNat

end

end A188009.P15122004135375368364

namespace A188009

/-- `A188432(A026351(n)-n)` -/
def P15122004135375368364.Spec : Prop :=
  ∀ n, P15122004135375368364.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P11132520260740647981

`and(A060142(n), A316342(n))`
-/

namespace A188009.P11132520260740647981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060142 n) (A316342 n)

end

end A188009.P11132520260740647981

namespace A188009

/-- `and(A060142(n), A316342(n))` -/
def P11132520260740647981.Spec : Prop :=
  ∀ n, P11132520260740647981.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P6177096307212252175

`and(A280873(n), A316342(n))`
-/

namespace A188009.P6177096307212252175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A280873 n) (A316342 n)

end

end A188009.P6177096307212252175

namespace A188009

/-- `and(A280873(n), A316342(n))` -/
def P6177096307212252175.Spec : Prop :=
  ∀ n, P6177096307212252175.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P11783728740676157133

`and(A316342(n), A358654(n))`
-/

namespace A188009.P11783728740676157133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A316342 n) (A358654 n)

end

end A188009.P11783728740676157133

namespace A188009

/-- `and(A316342(n), A358654(n))` -/
def P11783728740676157133.Spec : Prop :=
  ∀ n, P11783728740676157133.a n = A188009 (n + 1)

end A188009

/-! ## A188009.P4469404243977969402

`and(A316342(n), A381579(n))`
-/

namespace A188009.P4469404243977969402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A316342 n) (A381579 n)

end

end A188009.P4469404243977969402

namespace A188009

/-- `and(A316342(n), A381579(n))` -/
def P4469404243977969402.Spec : Prop :=
  ∀ n, P4469404243977969402.a n = A188009 (n + 1)

end A188009

/-!
# A188010: Positions of 0 in A188009; complement of A101866.

The programs for A188010, the canonical program `A188010.P5856067489415805661` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188010 has offset 1).

The definition of A188010 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188010.P7221082894247429480

`∑[runs[runs[ceil(n/ϕ²)]]]`
-/

namespace A188010.P7221082894247429480
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio ^ 2⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188010.P7221082894247429480

namespace A188010

/-- `∑[runs[runs[ceil(n/ϕ²)]]]` -/
def P7221082894247429480.Spec : Prop :=
  ∀ n, (P7221082894247429480.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P15205521861243793002

`comp[2*ceil(ϕ*n)+n]`
-/

namespace A188010.P15205521861243793002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈Real.goldenRatio * (n : ℝ)⌉ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188010.P15205521861243793002

namespace A188010

/-- `comp[2*ceil(ϕ*n)+n]` -/
def P15205521861243793002.Spec : Prop :=
  ∀ n, (P15205521861243793002.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P5856067489415805661

`floor(∑[ϕ/a(n-1)])` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188010

/-- `floor(∑[ϕ/a(n-1)])` -/
def P5856067489415805661.Spec : Prop :=
  ∀ n, P5856067489415805661.a n = A188010 (n + 1)

theorem P5856067489415805661.correct : P5856067489415805661.Spec := by
  intro n
  simp only [A188010, Nat.add_sub_cancel]

end A188010

/-! ## A188010.P5119886189753248139

`floor(∑[ϕ²-a(n-1)])` with `a(0)=1, a(1)=1`
-/

namespace A188010.P5119886189753248139
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Real.goldenRatio ^ 2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A188010.P5119886189753248139

namespace A188010

/-- `floor(∑[ϕ²-a(n-1)])` -/
def P5119886189753248139.Spec : Prop :=
  ∀ n, P5119886189753248139.a n = A188010 (n + 1)

end A188010

/-! ## A188010.P18356835656963631380

`-ceil(-∑[ϕ/a(n-1)])` with `a(0)=1, a(1)=1`
-/

namespace A188010.P18356835656963631380
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈-(∑ j ∈ Finset.range (n + 1), f1 j)⌉

end

end A188010.P18356835656963631380

namespace A188010

/-- `-ceil(-∑[ϕ/a(n-1)])` -/
def P18356835656963631380.Spec : Prop :=
  ∀ n, P18356835656963631380.a n = A188010 (n + 1)

end A188010

/-! ## A188010.P9596406385657355288

`-ceil(-∑[ϕ²-a(n-1)])` with `a(0)=1, a(1)=1`
-/

namespace A188010.P9596406385657355288
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Real.goldenRatio ^ 2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈-(∑ j ∈ Finset.range (n + 1), f1 j)⌉

end

end A188010.P9596406385657355288

namespace A188010

/-- `-ceil(-∑[ϕ²-a(n-1)])` -/
def P9596406385657355288.Spec : Prop :=
  ∀ n, P9596406385657355288.a n = A188010 (n + 1)

end A188010

/-! ## A188010.P6890690542708994847

`ceil(ceil(a(n-1)/ϕ)/ϕ²+n)` with `a(0)=1`
-/

namespace A188010.P6890690542708994847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(⌈(a (n - 1) : ℝ) / Real.goldenRatio⌉ : ℝ) / Real.goldenRatio ^ 2 + (n : ℝ)⌉

end

end A188010.P6890690542708994847

namespace A188010

/-- `ceil(ceil(a(n-1)/ϕ)/ϕ²+n)` -/
def P6890690542708994847.Spec : Prop :=
  ∀ n, P6890690542708994847.a n = A188010 (n + 1)

end A188010

/-! ## A188010.P2897506152292950424

`comp[A089910(n+1)]+1`
-/

namespace A188010.P2897506152292950424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089910 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188010.P2897506152292950424

namespace A188010

/-- `comp[A089910(n+1)]+1` -/
def P2897506152292950424.Spec : Prop :=
  ∀ n, (P2897506152292950424.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P12674661656751368942

`comp[A276885(n+2)]+1`
-/

namespace A188010.P12674661656751368942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276885 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188010.P12674661656751368942

namespace A188010

/-- `comp[A276885(n+2)]+1` -/
def P12674661656751368942.Spec : Prop :=
  ∀ n, (P12674661656751368942.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P3363476394988198696

`comp[A003623(n+1)+1]+1`
-/

namespace A188010.P3363476394988198696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188010.P3363476394988198696

namespace A188010

/-- `comp[A003623(n+1)+1]+1` -/
def P3363476394988198696.Spec : Prop :=
  ∀ n, (P3363476394988198696.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P8682040298185173262

`comp[A035336(n+1)+2]+1`
-/

namespace A188010.P8682040298185173262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035336 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188010.P8682040298185173262

namespace A188010

/-- `comp[A035336(n+1)+2]+1` -/
def P8682040298185173262.Spec : Prop :=
  ∀ n, (P8682040298185173262.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P11459003223753156428

`∪[A026352(n), A026356(n+1)]`
-/

namespace A188010.P11459003223753156428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026356 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188010.P11459003223753156428

namespace A188010

/-- `∪[A026352(n), A026356(n+1)]` -/
def P11459003223753156428.Spec : Prop :=
  ∀ n, (P11459003223753156428.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P9174287032598846303

`∪[A000647(n), A188435(n+1)]`
-/

namespace A188010.P9174287032598846303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000647 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188010.P9174287032598846303

namespace A188010

/-- `∪[A000647(n), A188435(n+1)]` -/
def P9174287032598846303.Spec : Prop :=
  ∀ n, (P9174287032598846303.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P3521957081252529500

`∪[A001077(n), A188435(n+1)]`
-/

namespace A188010.P3521957081252529500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001077 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188010.P3521957081252529500

namespace A188010

/-- `∪[A001077(n), A188435(n+1)]` -/
def P3521957081252529500.Spec : Prop :=
  ∀ n, (P3521957081252529500.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P16024138255534472994

`∪[A002310(n), A188435(n+1)]`
-/

namespace A188010.P16024138255534472994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002310 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188010.P16024138255534472994

namespace A188010

/-- `∪[A002310(n), A188435(n+1)]` -/
def P16024138255534472994.Spec : Prop :=
  ∀ n, (P16024138255534472994.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P11664553699824144274

`∪[A002356(n), A188435(n+1)]`
-/

namespace A188010.P11664553699824144274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002356 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188010.P11664553699824144274

namespace A188010

/-- `∪[A002356(n), A188435(n+1)]` -/
def P11664553699824144274.Spec : Prop :=
  ∀ n, (P11664553699824144274.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P6941321308088266821

`A188018(n+1)-A188468(n+1)`
-/

namespace A188010.P6941321308088266821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (n + 1) - A188468 (n + 1)

end

end A188010.P6941321308088266821

namespace A188010

/-- `A188018(n+1)-A188468(n+1)` -/
def P6941321308088266821.Spec : Prop :=
  ∀ n, P6941321308088266821.a n = A188010 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6941321308088266821.correct : P6941321308088266821.Spec := by
  intro n
  simp only [A188010, Nat.add_sub_cancel, A188010.P6941321308088266821.a, A188010.P5856067489415805661.f1, A188010.P5856067489415805661.a, A188018, A188018.P1779164048503098880.a, A188468, A188468.P7650154338437049291.a, A004526, A004526.P10084182425416171735.a, A052938, A052938.P15385682642359846143.a, A130568, A130568.P15557830323958427983.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188010

/-! ## A188010.P7568214678340839039

`eq[A096270(n), A188011(n+1)]`
-/

namespace A188010.P7568214678340839039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188011 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188010.P7568214678340839039

namespace A188010

/-- `eq[A096270(n), A188011(n+1)]` -/
def P7568214678340839039.Spec : Prop :=
  ∀ n, (P7568214678340839039.a n : ℤ) = A188010 (n + 1)

end A188010

/-! ## A188010.P7470376937800585059

`∑[runs[A219609(n+2)]]`
-/

namespace A188010.P7470376937800585059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219609 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188010.P7470376937800585059

namespace A188010

/-- `∑[runs[A219609(n+2)]]` -/
def P7470376937800585059.Spec : Prop :=
  ∀ n, (P7470376937800585059.a n : ℤ) = A188010 (n + 1)

end A188010

/-!
# A188011: a(n) = floor(n*r) - floor(n*r-k*r) - floor(k*r), where r=(1+sqrt(5))/2, k=3.

The programs for A188011, the canonical program `A188011.P12941502559468805709` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188011 has offset 1).

The definition of A188011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188011.P2242288236331646262

`char[n+1+2*ceil(ϕ*(n+1))]+Δ[ceil(n/ϕ)]`
-/

namespace A188011.P2242288236331646262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + 2 * ⌈Real.goldenRatio * (n + 1 : ℝ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A188011.P2242288236331646262

namespace A188011

/-- `char[n+1+2*ceil(ϕ*(n+1))]+Δ[ceil(n/ϕ)]` -/
def P2242288236331646262.Spec : Prop :=
  ∀ n, P2242288236331646262.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P10786135471852931294

`Δ[fp[A188013(n+1)]]`
-/

namespace A188011.P10786135471852931294
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188013 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188011.P10786135471852931294

namespace A188011

/-- `Δ[fp[A188013(n+1)]]` -/
def P10786135471852931294.Spec : Prop :=
  ∀ n, P10786135471852931294.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P8500247961367005820

`char[A188013(1+n)-1]`
-/

namespace A188011.P8500247961367005820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188013 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188011.P8500247961367005820

namespace A188011

/-- `char[A188013(1+n)-1]` -/
def P8500247961367005820.Spec : Prop :=
  ∀ n, (P8500247961367005820.a n : ℤ) = A188011 (n + 1)

end A188011

/-! ## A188011.P9840899645500073211

`Δ[ceil(n/ϕ)]^A383671(n)`
-/

namespace A188011.P9840899645500073211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A383671 n : ℤ)

end

end A188011.P9840899645500073211

namespace A188011

/-- `Δ[ceil(n/ϕ)]^A383671(n)` -/
def P9840899645500073211.Spec : Prop :=
  ∀ n, P9840899645500073211.a n = (A188011 (n + 1) : ℚ)

end A188011

/-! ## A188011.P17756105403612823405

`a(A110006(n+1)-2)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A188011.P17756105403612823405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 1] fun n a =>
  a (A110006 (n + 1) - 2).toNat

end

end A188011.P17756105403612823405

namespace A188011

/-- `a(A110006(n+1)-2)` -/
def P17756105403612823405.Spec : Prop :=
  ∀ n, (P17756105403612823405.a n : ℤ) = A188011 (n + 1)

end A188011

/-! ## A188011.P67800254128703266

`xor(1, char[A188018(2*n+1)-1])`
-/

namespace A188011.P67800254128703266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (2 * n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A188011.P67800254128703266

namespace A188011

/-- `xor(1, char[A188018(2*n+1)-1])` -/
def P67800254128703266.Spec : Prop :=
  ∀ n, (P67800254128703266.a n : ℤ) = A188011 (n + 1)

end A188011

/-! ## A188011.P14919930612705746765

`A188433(A005206(n+1))`
-/

namespace A188011.P14919930612705746765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188433 (A005206 (n + 1)).toNat

end

end A188011.P14919930612705746765

namespace A188011

/-- `A188433(A005206(n+1))` -/
def P14919930612705746765.Spec : Prop :=
  ∀ n, P14919930612705746765.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P12941502559468805709

`A188014(A014675(n)+n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188011

/-- `A188014(A014675(n)+n)` -/
def P12941502559468805709.Spec : Prop :=
  ∀ n, P12941502559468805709.a n = A188011 (n + 1)

theorem P12941502559468805709.correct : P12941502559468805709.Spec := by
  intro n
  simp only [A188011, Nat.add_sub_cancel]

end A188011

/-! ## A188011.P16922874386624501203

`xor(A188436(n+1), A267936(n))`
-/

namespace A188011.P16922874386624501203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A188436 (n + 1)) (A267936 n)

end

end A188011.P16922874386624501203

namespace A188011

/-- `xor(A188436(n+1), A267936(n))` -/
def P16922874386624501203.Spec : Prop :=
  ∀ n, P16922874386624501203.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P8177482111934930084

`row(A188014(n+2)+Δ[floor(n/ϕ)])`
-/

namespace A188011.P8177482111934930084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A188014 (n + 2) + (f1 (n + 1) - f1 n)).toNat

end

end A188011.P8177482111934930084

namespace A188011

/-- `row(A188014(n+2)+Δ[floor(n/ϕ)])` -/
def P8177482111934930084.Spec : Prop :=
  ∀ n, (P8177482111934930084.a n : ℤ) = A188011 (n + 1)

end A188011

/-! ## A188011.P4453427990677230525

`A005713(A188014(n+2)+n)`
-/

namespace A188011.P4453427990677230525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (A188014 (n + 2) + (n : ℤ)).toNat

end

end A188011.P4453427990677230525

namespace A188011

/-- `A005713(A188014(n+2)+n)` -/
def P4453427990677230525.Spec : Prop :=
  ∀ n, P4453427990677230525.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P3855310857400784023

`A096270(A188014(n+2)+n)`
-/

namespace A188011.P3855310857400784023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 (A188014 (n + 2) + (n : ℤ)).toNat

end

end A188011.P3855310857400784023

namespace A188011

/-- `A096270(A188014(n+2)+n)` -/
def P3855310857400784023.Spec : Prop :=
  ∀ n, P3855310857400784023.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P1482050961005134953

`A114986(A188014(n+2)+n)`
-/

namespace A188011.P1482050961005134953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 (A188014 (n + 2) + (n : ℤ)).toNat

end

end A188011.P1482050961005134953

namespace A188011

/-- `A114986(A188014(n+2)+n)` -/
def P1482050961005134953.Spec : Prop :=
  ∀ n, P1482050961005134953.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P7752747658671612231

`A188017(A188014(n+2)+n+1)`
-/

namespace A188011.P7752747658671612231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (A188014 (n + 2) + (n + 1 : ℤ)).toNat

end

end A188011.P7752747658671612231

namespace A188011

/-- `A188017(A188014(n+2)+n+1)` -/
def P7752747658671612231.Spec : Prop :=
  ∀ n, P7752747658671612231.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P5941204550156013587

`A188031(A188014(n+2)+n+1)`
-/

namespace A188011.P5941204550156013587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188031 (A188014 (n + 2) + (n + 1 : ℤ)).toNat

end

end A188011.P5941204550156013587

namespace A188011

/-- `A188031(A188014(n+2)+n+1)` -/
def P5941204550156013587.Spec : Prop :=
  ∀ n, P5941204550156013587.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P15727612965591738309

`max(A188014(n+1), A188014(n+2))`
-/

namespace A188011.P15727612965591738309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A188014 (n + 1)) (A188014 (n + 2))

end

end A188011.P15727612965591738309

namespace A188011

/-- `max(A188014(n+1), A188014(n+2))` -/
def P15727612965591738309.Spec : Prop :=
  ∀ n, P15727612965591738309.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P12070485231895447782

`A188470(A002251(n+1))`
-/

namespace A188011.P12070485231895447782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188470 (A002251 (n + 1)).toNat

end

end A188011.P12070485231895447782

namespace A188011

/-- `A188470(A002251(n+1))` -/
def P12070485231895447782.Spec : Prop :=
  ∀ n, P12070485231895447782.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P17219849338735610028

`A188467(A000201(n+1))`
-/

namespace A188011.P17219849338735610028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188467 (A000201 (n + 1)).toNat

end

end A188011.P17219849338735610028

namespace A188011

/-- `A188467(A000201(n+1))` -/
def P17219849338735610028.Spec : Prop :=
  ∀ n, P17219849338735610028.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P6921673233086972760

`A188020(A001950(n+1))`
-/

namespace A188011.P6921673233086972760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A001950 (n + 1)).toNat

end

end A188011.P6921673233086972760

namespace A188011

/-- `A188020(A001950(n+1))` -/
def P6921673233086972760.Spec : Prop :=
  ∀ n, P6921673233086972760.a n = A188011 (n + 1)

end A188011

/-! ## A188011.P3210807762446313175

`A188017(A003622(n+1))`
-/

namespace A188011.P3210807762446313175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (A003622 (n + 1)).toNat

end

end A188011.P3210807762446313175

namespace A188011

/-- `A188017(A003622(n+1))` -/
def P3210807762446313175.Spec : Prop :=
  ∀ n, P3210807762446313175.a n = A188011 (n + 1)

end A188011

/-!
# A188012: Positions of 0 in A188011; complement of A188013.

The programs for A188012, the canonical program `A188012.P704335326196897509` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188012 has offset 1).

The definition of A188012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188012.P704335326196897509

`3*floor(n*ϕ)+2*n+3`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188012

/-- `3*floor(n*ϕ)+2*n+3` -/
def P704335326196897509.Spec : Prop :=
  ∀ n, P704335326196897509.a n = A188012 (n + 1)

theorem P704335326196897509.correct : P704335326196897509.Spec := by
  intro n
  simp only [A188012, Nat.add_sub_cancel]

end A188012

/-! ## A188012.P18181808902339375595

`A188026(n+1)%A188471(n+1)`
-/

namespace A188012.P18181808902339375595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188026 (n + 1)) (A188471 (n + 1))

end

end A188012.P18181808902339375595

namespace A188012

/-- `A188026(n+1)%A188471(n+1)` -/
def P18181808902339375595.Spec : Prop :=
  ∀ n, P18181808902339375595.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P17808546042495092910

`A003623(floor(ϕ*n)+1)`
-/

namespace A188012.P17808546042495092910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (⌊Real.goldenRatio * (n : ℝ)⌋ + 1).toNat

end

end A188012.P17808546042495092910

namespace A188012

/-- `A003623(floor(ϕ*n)+1)` -/
def P17808546042495092910.Spec : Prop :=
  ∀ n, P17808546042495092910.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P11601022144142165906

`A188473(A004277(n))`
-/

namespace A188012.P11601022144142165906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188473 (A004277 n).toNat

end

end A188012.P11601022144142165906

namespace A188012

/-- `A188473(A004277(n))` -/
def P11601022144142165906.Spec : Prop :=
  ∀ n, P11601022144142165906.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P17554605774821849375

`A188018(Δ[n²])`
-/

namespace A188012.P17554605774821849375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A188012.P17554605774821849375

namespace A188012

/-- `A188018(Δ[n²])` -/
def P17554605774821849375.Spec : Prop :=
  ∀ n, P17554605774821849375.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P8762292994156817704

`A188217(Δ[n²])`
-/

namespace A188012.P8762292994156817704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A188012.P8762292994156817704

namespace A188012

/-- `A188217(Δ[n²])` -/
def P8762292994156817704.Spec : Prop :=
  ∀ n, P8762292994156817704.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P4936535912396766496

`∩[A003234(n+1), A188217(n+1)]`
-/

namespace A188012.P4936535912396766496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P4936535912396766496

namespace A188012

/-- `∩[A003234(n+1), A188217(n+1)]` -/
def P4936535912396766496.Spec : Prop :=
  ∀ n, (P4936535912396766496.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P11831185281294320201

`∩[A003623(n+1), A188217(n+1)]`
-/

namespace A188012.P11831185281294320201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P11831185281294320201

namespace A188012

/-- `∩[A003623(n+1), A188217(n+1)]` -/
def P11831185281294320201.Spec : Prop :=
  ∀ n, (P11831185281294320201.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P12396126799572372799

`∩[A188032(n+1), A188217(n+1)]`
-/

namespace A188012.P12396126799572372799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188032 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P12396126799572372799

namespace A188012

/-- `∩[A188032(n+1), A188217(n+1)]` -/
def P12396126799572372799.Spec : Prop :=
  ∀ n, (P12396126799572372799.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P7665177113341312790

`∩[A190450(n+1), A188217(n+1)]`
-/

namespace A188012.P7665177113341312790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P7665177113341312790

namespace A188012

/-- `∩[A190450(n+1), A188217(n+1)]` -/
def P7665177113341312790.Spec : Prop :=
  ∀ n, (P7665177113341312790.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P16339578475544406087

`∩[A140400(n+1), A188217(n+1)]`
-/

namespace A188012.P16339578475544406087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P16339578475544406087

namespace A188012

/-- `∩[A140400(n+1), A188217(n+1)]` -/
def P16339578475544406087.Spec : Prop :=
  ∀ n, (P16339578475544406087.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P15738279120926558951

`A026274(∑[runs[ceil(n/ϕ)]]+n)`
-/

namespace A188012.P15738279120926558951
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026274 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A188012.P15738279120926558951

namespace A188012

/-- `A026274(∑[runs[ceil(n/ϕ)]]+n)` -/
def P15738279120926558951.Spec : Prop :=
  ∀ n, P15738279120926558951.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P7193018642077177327

`A004937(A026352(n))`
-/

namespace A188012.P7193018642077177327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 (A026352 n).toNat

end

end A188012.P7193018642077177327

namespace A188012

/-- `A004937(A026352(n))` -/
def P7193018642077177327.Spec : Prop :=
  ∀ n, P7193018642077177327.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P16086348688557760961

`A004957(A026351(n)+n)`
-/

namespace A188012.P16086348688557760961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (A026351 n + (n : ℤ)).toNat

end

end A188012.P16086348688557760961

namespace A188012

/-- `A004957(A026351(n)+n)` -/
def P16086348688557760961.Spec : Prop :=
  ∀ n, P16086348688557760961.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P13968451157261294576

`A026352(A026351(n)+n)`
-/

namespace A188012.P13968451157261294576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (A026351 n + (n : ℤ)).toNat

end

end A188012.P13968451157261294576

namespace A188012

/-- `A026352(A026351(n)+n)` -/
def P13968451157261294576.Spec : Prop :=
  ∀ n, P13968451157261294576.a n = A188012 (n + 1)

end A188012

/-! ## A188012.P11036865360446969763

`∩[A004937(n), A188217(n+1)]`
-/

namespace A188012.P11036865360446969763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P11036865360446969763

namespace A188012

/-- `∩[A004937(n), A188217(n+1)]` -/
def P11036865360446969763.Spec : Prop :=
  ∀ n, (P11036865360446969763.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P5456003372034011860

`∩[A004957(n), A188217(n+1)]`
-/

namespace A188012.P5456003372034011860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P5456003372034011860

namespace A188012

/-- `∩[A004957(n), A188217(n+1)]` -/
def P5456003372034011860.Spec : Prop :=
  ∀ n, (P5456003372034011860.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P5969717377649073800

`∩[A026352(n), A188217(n+1)]`
-/

namespace A188012.P5969717377649073800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P5969717377649073800

namespace A188012

/-- `∩[A026352(n), A188217(n+1)]` -/
def P5969717377649073800.Spec : Prop :=
  ∀ n, (P5969717377649073800.a n : ℤ) = A188012 (n + 1)

end A188012

/-! ## A188012.P6362760170762551707

`∩[A026274(n+1), A188217(n+1)]`
-/

namespace A188012.P6362760170762551707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026274 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188217 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188012.P6362760170762551707

namespace A188012

/-- `∩[A026274(n+1), A188217(n+1)]` -/
def P6362760170762551707.Spec : Prop :=
  ∀ n, (P6362760170762551707.a n : ℤ) = A188012 (n + 1)

end A188012

/-!
# A188013: Positions of 1 in A188011; complement of A188012.

The programs for A188013, the canonical program `A188013.P14836901118712276162` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188013 has offset 1).

The definition of A188013 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188013.P14836901118712276162

`comp[comp[ceil(ϕ*n)]*3-n-1]+1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188013

/-- `comp[comp[ceil(ϕ*n)]*3-n-1]+1` -/
def P14836901118712276162.Spec : Prop :=
  ∀ n, (P14836901118712276162.a n : ℤ) = A188013 (n + 1)

theorem P14836901118712276162.correct : P14836901118712276162.Spec := by
  intro n
  simp only [A188013, Nat.add_sub_cancel]

end A188013

/-! ## A188013.P13107257683198053365

`A005206(A188469(1+n))`
-/

namespace A188013.P13107257683198053365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A188469 (1 + n)).toNat

end

end A188013.P13107257683198053365

namespace A188013

/-- `A005206(A188469(1+n))` -/
def P13107257683198053365.Spec : Prop :=
  ∀ n, P13107257683198053365.a n = A188013 (n + 1)

end A188013

/-! ## A188013.P798999757772829915

`∪[A047924(n+1), A026351(n)]`
-/

namespace A188013.P798999757772829915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P798999757772829915

namespace A188013

/-- `∪[A047924(n+1), A026351(n)]` -/
def P798999757772829915.Spec : Prop :=
  ∀ n, (P798999757772829915.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P18106045921037517904

`∪[A188218(n+1), A026351(n)]`
-/

namespace A188013.P18106045921037517904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P18106045921037517904

namespace A188013

/-- `∪[A188218(n+1), A026351(n)]` -/
def P18106045921037517904.Spec : Prop :=
  ∀ n, (P18106045921037517904.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P7740154360016007296

`∪[A026351(n), A395718(n+1)]`
-/

namespace A188013.P7740154360016007296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395718 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P7740154360016007296

namespace A188013

/-- `∪[A026351(n), A395718(n+1)]` -/
def P7740154360016007296.Spec : Prop :=
  ∀ n, (P7740154360016007296.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P18366362114978079839

`comp[A003623(n+1)*A114986(n)]`
-/

namespace A188013.P18366362114978079839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (n + 1) * A114986 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188013.P18366362114978079839

namespace A188013

/-- `comp[A003623(n+1)*A114986(n)]` -/
def P18366362114978079839.Spec : Prop :=
  ∀ n, (P18366362114978079839.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P4848741046169758695

`∪[A003233(n+1), A188218(n+1)]`
-/

namespace A188013.P4848741046169758695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P4848741046169758695

namespace A188013

/-- `∪[A003233(n+1), A188218(n+1)]` -/
def P4848741046169758695.Spec : Prop :=
  ∀ n, (P4848741046169758695.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P3156010659634026380

`∪[A005653(n+1), A188218(n+1)]`
-/

namespace A188013.P3156010659634026380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P3156010659634026380

namespace A188013

/-- `∪[A005653(n+1), A188218(n+1)]` -/
def P3156010659634026380.Spec : Prop :=
  ∀ n, (P3156010659634026380.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P5108579216323869814

`∪[A007064(n+1), A188218(n+1)]`
-/

namespace A188013.P5108579216323869814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007064 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P5108579216323869814

namespace A188013

/-- `∪[A007064(n+1), A188218(n+1)]` -/
def P5108579216323869814.Spec : Prop :=
  ∀ n, (P5108579216323869814.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P5209330013285860712

`∪[A007066(n+1), A188218(n+1)]`
-/

namespace A188013.P5209330013285860712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P5209330013285860712

namespace A188013

/-- `∪[A007066(n+1), A188218(n+1)]` -/
def P5209330013285860712.Spec : Prop :=
  ∀ n, (P5209330013285860712.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P5430319375039128710

`∪[A007073(n+1), A188218(n+1)]`
-/

namespace A188013.P5430319375039128710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P5430319375039128710

namespace A188013

/-- `∪[A007073(n+1), A188218(n+1)]` -/
def P5430319375039128710.Spec : Prop :=
  ∀ n, (P5430319375039128710.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P9836802488784026572

`∪[A007074(n+1), A188218(n+1)]`
-/

namespace A188013.P9836802488784026572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007074 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P9836802488784026572

namespace A188013

/-- `∪[A007074(n+1), A188218(n+1)]` -/
def P9836802488784026572.Spec : Prop :=
  ∀ n, (P9836802488784026572.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P17940463966026273888

`∪[A026273(n+1), A188218(n+1)]`
-/

namespace A188013.P17940463966026273888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P17940463966026273888

namespace A188013

/-- `∪[A026273(n+1), A188218(n+1)]` -/
def P17940463966026273888.Spec : Prop :=
  ∀ n, (P17940463966026273888.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P11102700810349807330

`∪[A188191(n+1)+1, A026351(n)]`
-/

namespace A188013.P11102700810349807330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188191 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P11102700810349807330

namespace A188013

/-- `∪[A188191(n+1)+1, A026351(n)]` -/
def P11102700810349807330.Spec : Prop :=
  ∀ n, (P11102700810349807330.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P11894464812653091931

`∪[A026356(n+1), A188218(n+1)]`
-/

namespace A188013.P11894464812653091931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P11894464812653091931

namespace A188013

/-- `∪[A026356(n+1), A188218(n+1)]` -/
def P11894464812653091931.Spec : Prop :=
  ∀ n, (P11894464812653091931.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P10876628321404349035

`∪[A080746(n+1), A188218(n+1)]`
-/

namespace A188013.P10876628321404349035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P10876628321404349035

namespace A188013

/-- `∪[A080746(n+1), A188218(n+1)]` -/
def P10876628321404349035.Spec : Prop :=
  ∀ n, (P10876628321404349035.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P5166917326325663371

`∪[A089960(n+1), A188218(n+1)]`
-/

namespace A188013.P5166917326325663371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P5166917326325663371

namespace A188013

/-- `∪[A089960(n+1), A188218(n+1)]` -/
def P5166917326325663371.Spec : Prop :=
  ∀ n, (P5166917326325663371.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P229994740855550880

`∪[A140399(n+1), A188218(n+1)]`
-/

namespace A188013.P229994740855550880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P229994740855550880

namespace A188013

/-- `∪[A140399(n+1), A188218(n+1)]` -/
def P229994740855550880.Spec : Prop :=
  ∀ n, (P229994740855550880.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P641638465519068170

`∪[A184583(n+1), A188218(n+1)]`
-/

namespace A188013.P641638465519068170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P641638465519068170

namespace A188013

/-- `∪[A184583(n+1), A188218(n+1)]` -/
def P641638465519068170.Spec : Prop :=
  ∀ n, (P641638465519068170.a n : ℤ) = A188013 (n + 1)

end A188013

/-! ## A188013.P15292162157398062946

`∪[A184656(n+1), A188218(n+1)]`
-/

namespace A188013.P15292162157398062946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184656 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188013.P15292162157398062946

namespace A188013

/-- `∪[A184656(n+1), A188218(n+1)]` -/
def P15292162157398062946.Spec : Prop :=
  ∀ n, (P15292162157398062946.a n : ℤ) = A188013 (n + 1)

end A188013

/-!
# A188014: a(n) = [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=4, [ ]=floor.

The programs for A188014, the canonical program `A188014.P7770926066487780213` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188014 has offset 1).

The definition of A188014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188014.P13273818198639955813

`char[ceil(ϕ*ceil(∑[ϕ^(n%2)]))-1]`
-/

namespace A188014.P13273818198639955813
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (⌈∑ j ∈ Finset.range (n + 1), f2 j⌉ : ℝ)⌉ - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188014.P13273818198639955813

namespace A188014

/-- `char[ceil(ϕ*ceil(∑[ϕ^(n%2)]))-1]` -/
def P13273818198639955813.Spec : Prop :=
  ∀ n, (P13273818198639955813.a n : ℤ) = A188014 (n + 1)

end A188014

/-! ## A188014.P3357860214195460485

`Δ[fp[A188016(n+1)]]`
-/

namespace A188014.P3357860214195460485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188016 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188014.P3357860214195460485

namespace A188014

/-- `Δ[fp[A188016(n+1)]]` -/
def P3357860214195460485.Spec : Prop :=
  ∀ n, P3357860214195460485.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P10521225374656241781

`1-char[A188015(1+n)-1]`
-/

namespace A188014.P10521225374656241781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188015 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A188014.P10521225374656241781

namespace A188014

/-- `1-char[A188015(1+n)-1]` -/
def P10521225374656241781.Spec : Prop :=
  ∀ n, P10521225374656241781.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P13620424489113064996

`A097805(C(2, A356749(n)))`
-/

namespace A188014.P13620424489113064996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (Nat.choose 2 (A356749 n).toNat)

end

end A188014.P13620424489113064996

namespace A188014

/-- `A097805(C(2, A356749(n)))` -/
def P13620424489113064996.Spec : Prop :=
  ∀ n, P13620424489113064996.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P4363734275669616543

`A132393(C(2, A356749(n)))`
-/

namespace A188014.P4363734275669616543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (Nat.choose 2 (A356749 n).toNat)

end

end A188014.P4363734275669616543

namespace A188014

/-- `A132393(C(2, A356749(n)))` -/
def P4363734275669616543.Spec : Prop :=
  ∀ n, P4363734275669616543.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P16745080464511781387

`A267871(n)-A188467(n+1)`
-/

namespace A188014.P16745080464511781387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 n - A188467 (n + 1)

end

end A188014.P16745080464511781387

namespace A188014

/-- `A267871(n)-A188467(n+1)` -/
def P16745080464511781387.Spec : Prop :=
  ∀ n, P16745080464511781387.a n = A188014 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16745080464511781387.correct : P16745080464511781387.Spec := by
  intro n
  simp only [A188014, Nat.add_sub_cancel, A188014.P16745080464511781387.a, A188014.P7770926066487780213.f1, A188014.P7770926066487780213.a, A188467, A188467.P12427925613613652829.a, A267871, A267871.P8196801283214475345.f1, A267871.P8196801283214475345.a, A287523, A287523.P11772666393570193968.f1, A287523.P11772666393570193968.a, A289034, A289034.P3101325627668885776.a, A189479, A189479.P3233226813245329289.f1, A189479.P3233226813245329289.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188014

/-! ## A188014.P7770926066487780213

`A289034(A287523(n+1)+∑[A287523(n+1)])`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188014

/-- `A289034(A287523(n+1)+∑[A287523(n+1)])` -/
def P7770926066487780213.Spec : Prop :=
  ∀ n, P7770926066487780213.a n = A188014 (n + 1)

theorem P7770926066487780213.correct : P7770926066487780213.Spec := by
  intro n
  simp only [A188014, Nat.add_sub_cancel]

end A188014

/-! ## A188014.P10208151499109238658

`char[A001950(A188435(n+1))-A188435(n+1)]`
-/

namespace A188014.P10208151499109238658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A188435 (n + 1)).toNat - A188435 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188014.P10208151499109238658

namespace A188014

/-- `char[A001950(A188435(n+1))-A188435(n+1)]` -/
def P10208151499109238658.Spec : Prop :=
  ∀ n, (P10208151499109238658.a n : ℤ) = A188014 (n + 1)

end A188014

/-! ## A188014.P6122366359848836555

`A087117(A003754(A004753(A004753(A083368(n+1)))))`
-/

namespace A188014.P6122366359848836555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (A003754 (A004753 (A004753 (A083368 (n + 1)).toNat).toNat).toNat).toNat

end

end A188014.P6122366359848836555

namespace A188014

/-- `A087117(A003754(A004753(A004753(A083368(n+1)))))` -/
def P6122366359848836555.Spec : Prop :=
  ∀ n, P6122366359848836555.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P1408893684098900162

`A123070(A005206(n))-A060144(n+1)`
-/

namespace A188014.P1408893684098900162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123070 (A005206 n).toNat - A060144 (n + 1)

end

end A188014.P1408893684098900162

namespace A188014

/-- `A123070(A005206(n))-A060144(n+1)` -/
def P1408893684098900162.Spec : Prop :=
  ∀ n, P1408893684098900162.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P12246961084432389241

`A123070(A123070(n))-A060144(n+1)`
-/

namespace A188014.P12246961084432389241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123070 (A123070 n).toNat - A060144 (n + 1)

end

end A188014.P12246961084432389241

namespace A188014

/-- `A123070(A123070(n))-A060144(n+1)` -/
def P12246961084432389241.Spec : Prop :=
  ∀ n, P12246961084432389241.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P18273188329739983692

`A289034(A287523(n+1)+A101803(n+1))`
-/

namespace A188014.P18273188329739983692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289034 (A287523 (n + 1) + A101803 (n + 1)).toNat

end

end A188014.P18273188329739983692

namespace A188014

/-- `A289034(A287523(n+1)+A101803(n+1))` -/
def P18273188329739983692.Spec : Prop :=
  ∀ n, P18273188329739983692.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P1386488881634447224

`A188017(n+1)*A188017(n+3)`
-/

namespace A188014.P1386488881634447224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (n + 1) * A188017 (n + 3)

end

end A188014.P1386488881634447224

namespace A188014

/-- `A188017(n+1)*A188017(n+3)` -/
def P1386488881634447224.Spec : Prop :=
  ∀ n, P1386488881634447224.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P5181579644728000741

`A096270(n*A188470(A026351(n)))`
-/

namespace A188014.P5181579644728000741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 ((n : ℤ) * A188470 (A026351 n).toNat).toNat

end

end A188014.P5181579644728000741

namespace A188014

/-- `A096270(n*A188470(A026351(n)))` -/
def P5181579644728000741.Spec : Prop :=
  ∀ n, P5181579644728000741.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P16885241922202820089

`A188472(floor((n+1)*ϕ))`
-/

namespace A188014.P16885241922202820089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188472 ⌊(n + 1 : ℝ) * Real.goldenRatio⌋.toNat

end

end A188014.P16885241922202820089

namespace A188014

/-- `A188472(floor((n+1)*ϕ))` -/
def P16885241922202820089.Spec : Prop :=
  ∀ n, P16885241922202820089.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P9208029235089292882

`A188027(floor((n+1)*ϕ²)-1)`
-/

namespace A188014.P9208029235089292882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188027 (⌊(n + 1 : ℝ) * Real.goldenRatio ^ 2⌋ - 1).toNat

end

end A188014.P9208029235089292882

namespace A188014

/-- `A188027(floor((n+1)*ϕ²)-1)` -/
def P9208029235089292882.Spec : Prop :=
  ∀ n, P9208029235089292882.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P1587586716157340050

`A188031(A004957(n+1))`
-/

namespace A188014.P1587586716157340050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188031 (A004957 (n + 1)).toNat

end

end A188014.P1587586716157340050

namespace A188014

/-- `A188031(A004957(n+1))` -/
def P1587586716157340050.Spec : Prop :=
  ∀ n, P1587586716157340050.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P13410114983105043372

`A188034(A007066(n+2))`
-/

namespace A188014.P13410114983105043372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A007066 (n + 2)).toNat

end

end A188014.P13410114983105043372

namespace A188014

/-- `A188034(A007066(n+2))` -/
def P13410114983105043372.Spec : Prop :=
  ∀ n, P13410114983105043372.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P14881360939359734359

`A187950(A280513(n+2))`
-/

namespace A188014.P14881360939359734359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187950 (A280513 (n + 2)).toNat

end

end A188014.P14881360939359734359

namespace A188014

/-- `A187950(A280513(n+2))` -/
def P14881360939359734359.Spec : Prop :=
  ∀ n, P14881360939359734359.a n = A188014 (n + 1)

end A188014

/-! ## A188014.P7440485501727983477

`A395088(A215024(n))`
-/

namespace A188014.P7440485501727983477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395088 (A215024 n).toNat

end

end A188014.P7440485501727983477

namespace A188014

/-- `A395088(A215024(n))` -/
def P7440485501727983477.Spec : Prop :=
  ∀ n, P7440485501727983477.a n = A188014 (n + 1)

end A188014

/-!
# A188015: Positions of 0 in A188014; complement of A188016.

The programs for A188015, the canonical program `A188015.P4944563327904613526` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188015 has offset 1).

The definition of A188015 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188015.P15885381481708081122

`floor(ϕ*A188437(n+1))`
-/

namespace A188015.P15885381481708081122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (A188437 (n + 1) : ℝ)⌋

end

end A188015.P15885381481708081122

namespace A188015

/-- `floor(ϕ*A188437(n+1))` -/
def P15885381481708081122.Spec : Prop :=
  ∀ n, P15885381481708081122.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P4944563327904613526

`comp[A188016(n+1)-1]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188015

/-- `comp[A188016(n+1)-1]+1` -/
def P4944563327904613526.Spec : Prop :=
  ∀ n, (P4944563327904613526.a n : ℤ) = A188015 (n + 1)

theorem P4944563327904613526.correct : P4944563327904613526.Spec := by
  intro n
  simp only [A188015, Nat.add_sub_cancel]

end A188015

/-! ## A188015.P2321094070084533526

`∪[A002878(n), A188469(n+1)]`
-/

namespace A188015.P2321094070084533526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188469 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188015.P2321094070084533526

namespace A188015

/-- `∪[A002878(n), A188469(n+1)]` -/
def P2321094070084533526.Spec : Prop :=
  ∀ n, (P2321094070084533526.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P1863144447244005796

`∪[A026356(n+1)+2, A026352(n)]`
-/

namespace A188015.P1863144447244005796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026356 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188015.P1863144447244005796

namespace A188015

/-- `∪[A026356(n+1)+2, A026352(n)]` -/
def P1863144447244005796.Spec : Prop :=
  ∀ n, (P1863144447244005796.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P10788226901073989419

`∪[A188018(n+1)-2, A188018(n+1)]`
-/

namespace A188015.P10788226901073989419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188015.P10788226901073989419

namespace A188015

/-- `∪[A188018(n+1)-2, A188018(n+1)]` -/
def P10788226901073989419.Spec : Prop :=
  ∀ n, (P10788226901073989419.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P795531789093861360

`A000201(A188437(n+1))`
-/

namespace A188015.P795531789093861360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A188437 (n + 1)).toNat

end

end A188015.P795531789093861360

namespace A188015

/-- `A000201(A188437(n+1))` -/
def P795531789093861360.Spec : Prop :=
  ∀ n, P795531789093861360.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P9917009542658124433

`eq[1, C(2, A356749(n))²]+1`
-/

namespace A188015.P9917009542658124433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A356749 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A188015.P9917009542658124433

namespace A188015

/-- `eq[1, C(2, A356749(n))²]+1` -/
def P9917009542658124433.Spec : Prop :=
  ∀ n, (P9917009542658124433.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P13737116740607417305

`lt[n*A188014(A028310(n)), n]`
-/

namespace A188015.P13737116740607417305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A188014 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A188015.P13737116740607417305

namespace A188015

/-- `lt[n*A188014(A028310(n)), n]` -/
def P13737116740607417305.Spec : Prop :=
  ∀ n, (P13737116740607417305.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P15600955379561712434

`record[n-A078024(A083368(n+1))]`
-/

namespace A188015.P15600955379561712434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A078024 (A083368 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188015.P15600955379561712434

namespace A188015

/-- `record[n-A078024(A083368(n+1))]` -/
def P15600955379561712434.Spec : Prop :=
  ∀ n, P15600955379561712434.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P7106417911966505047

`lt[char[A188016(n+1)], A096270(n)]`
-/

namespace A188015.P7106417911966505047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188016 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A188015.P7106417911966505047

namespace A188015

/-- `lt[char[A188016(n+1)], A096270(n)]` -/
def P7106417911966505047.Spec : Prop :=
  ∀ n, (P7106417911966505047.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P17150191334092428432

`record[n+1-A188014(n+1)*A261585(n)]`
-/

namespace A188015.P17150191334092428432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A188014 (n + 1) * A261585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188015.P17150191334092428432

namespace A188015

/-- `record[n+1-A188014(n+1)*A261585(n)]` -/
def P17150191334092428432.Spec : Prop :=
  ∀ n, P17150191334092428432.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P11441838001053369449

`lt[A188014(A028310(n)), A096270(n)]`
-/

namespace A188015.P11441838001053369449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188015.P11441838001053369449

namespace A188015

/-- `lt[A188014(A028310(n)), A096270(n)]` -/
def P11441838001053369449.Spec : Prop :=
  ∀ n, (P11441838001053369449.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P14537373853358255416

`lt[A188436(A002251(n+1)), A096270(n)]`
-/

namespace A188015.P14537373853358255416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188436 (A002251 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188015.P14537373853358255416

namespace A188015

/-- `lt[A188436(A002251(n+1)), A096270(n)]` -/
def P14537373853358255416.Spec : Prop :=
  ∀ n, (P14537373853358255416.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P13565401016303109620

`comp[(n+1)*A188014(n+1)]`
-/

namespace A188015.P13565401016303109620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188015.P13565401016303109620

namespace A188015

/-- `comp[(n+1)*A188014(n+1)]` -/
def P13565401016303109620.Spec : Prop :=
  ∀ n, (P13565401016303109620.a n : ℤ) = A188015 (n + 1)

end A188015

/-! ## A188015.P15580862813748537062

`A188032(n+1)-A026272(A188032(n+1)-1)`
-/

namespace A188015.P15580862813748537062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188032 (n + 1) - A026272 (A188032 (n + 1) - 1).toNat

end

end A188015.P15580862813748537062

namespace A188015

/-- `A188032(n+1)-A026272(A188032(n+1)-1)` -/
def P15580862813748537062.Spec : Prop :=
  ∀ n, P15580862813748537062.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P1461601556395755904

`A026272(A188032(n+1))`
-/

namespace A188015.P1461601556395755904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026272 (A188032 (n + 1)).toNat

end

end A188015.P1461601556395755904

namespace A188015

/-- `A026272(A188032(n+1))` -/
def P1461601556395755904.Spec : Prop :=
  ∀ n, P1461601556395755904.a n = A188015 (n + 1)

end A188015

/-! ## A188015.P9023420338053250480

`record[A022290(A109613(A052499(n)))]`
-/

namespace A188015.P9023420338053250480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022290 (A109613 (A052499 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188015.P9023420338053250480

namespace A188015

/-- `record[A022290(A109613(A052499(n)))]` -/
def P9023420338053250480.Spec : Prop :=
  ∀ n, P9023420338053250480.a n = A188015 (n + 1)

end A188015

/-!
# A188016: Positions of 1 in A188014; complement of A188015.

The programs for A188016, the canonical program `A188016.P8834039496715161497` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188016 has offset 1).

The definition of A188016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188016.P12472258341534324359

`ceil(ϕ*ceil(∑[ϕ^(n%2)]))`
-/

namespace A188016.P12472258341534324359
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ : ℝ)⌉

end

end A188016.P12472258341534324359

namespace A188016

/-- `ceil(ϕ*ceil(∑[ϕ^(n%2)]))` -/
def P12472258341534324359.Spec : Prop :=
  ∀ n, P12472258341534324359.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P4012240745035998111

`ceil(ϕ*ceil(∑[ϕ/a(n-1)]))` with `a(0)=1`
-/

namespace A188016.P4012240745035998111
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ : ℝ)⌉

end

end A188016.P4012240745035998111

namespace A188016

/-- `ceil(ϕ*ceil(∑[ϕ/a(n-1)]))` -/
def P4012240745035998111.Spec : Prop :=
  ∀ n, P4012240745035998111.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P4172949787346219935

`ceil(ϕ*ceil(∑[ϕ²-a(n-1)]))` with `a(0)=1`
-/

namespace A188016.P4172949787346219935
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.goldenRatio ^ 2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ : ℝ)⌉

end

end A188016.P4172949787346219935

namespace A188016

/-- `ceil(ϕ*ceil(∑[ϕ²-a(n-1)]))` -/
def P4172949787346219935.Spec : Prop :=
  ∀ n, P4172949787346219935.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P14619381309260072396

`ceil(ϕ*A188435(n+1))`
-/

namespace A188016.P14619381309260072396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (A188435 (n + 1) : ℝ)⌉

end

end A188016.P14619381309260072396

namespace A188016

/-- `ceil(ϕ*A188435(n+1))` -/
def P14619381309260072396.Spec : Prop :=
  ∀ n, P14619381309260072396.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P5620816088776562783

`round(A188473(n+1)/ϕ)`
-/

namespace A188016.P5620816088776562783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A188473 (n + 1) : ℝ) / Real.goldenRatio)

end

end A188016.P5620816088776562783

namespace A188016

/-- `round(A188473(n+1)/ϕ)` -/
def P5620816088776562783.Spec : Prop :=
  ∀ n, P5620816088776562783.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P7320619326041455853

`A188030(n+1)-A188473(n+1)`
-/

namespace A188016.P7320619326041455853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188030 (n + 1) - A188473 (n + 1)

end

end A188016.P7320619326041455853

namespace A188016

/-- `A188030(n+1)-A188473(n+1)` -/
def P7320619326041455853.Spec : Prop :=
  ∀ n, P7320619326041455853.a n = A188016 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7320619326041455853.correct : P7320619326041455853.Spec := by
  intro n
  simp only [A188016, Nat.add_sub_cancel, A188016.P7320619326041455853.a, A188016.P8834039496715161497.a, A110654, A110654.P360289776162656549.a, A188030, A188030.P265076706034375144.a, A188435, A188435.P2824334305626450135.a, A188473, A188473.P2410951327315252382.a, A363057, A363057.P493503618799946074.a, A001468, A001468.P12360075344960480253.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188016

/-! ## A188016.P11610274753297331789

`A188473(n+1)-A188435(n+1)`
-/

namespace A188016.P11610274753297331789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188473 (n + 1) - A188435 (n + 1)

end

end A188016.P11610274753297331789

namespace A188016

/-- `A188473(n+1)-A188435(n+1)` -/
def P11610274753297331789.Spec : Prop :=
  ∀ n, P11610274753297331789.a n = A188016 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11610274753297331789.correct : P11610274753297331789.Spec := by
  intro n
  simp only [A188016, Nat.add_sub_cancel, A188016.P11610274753297331789.a, A188016.P8834039496715161497.a, A110654, A110654.P360289776162656549.a, A188435, A188435.P2824334305626450135.a, A188473, A188473.P2410951327315252382.a, A363057, A363057.P493503618799946074.a, A001468, A001468.P12360075344960480253.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188016

/-! ## A188016.P8834039496715161497

`2*A188435(n+1)-A110654(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188016

/-- `2*A188435(n+1)-A110654(n)` -/
def P8834039496715161497.Spec : Prop :=
  ∀ n, P8834039496715161497.a n = A188016 (n + 1)

theorem P8834039496715161497.correct : P8834039496715161497.Spec := by
  intro n
  simp only [A188016, Nat.add_sub_cancel]

end A188016

/-! ## A188016.P15058051239669770933

`A188468(A065475(n+1))`
-/

namespace A188016.P15058051239669770933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188468 (A065475 (n + 1)).toNat

end

end A188016.P15058051239669770933

namespace A188016

/-- `A188468(A065475(n+1))` -/
def P15058051239669770933.Spec : Prop :=
  ∀ n, P15058051239669770933.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P12449087149780782150

`A188473(n+1)/A188018(n+2)*A188468(n+2)`
-/

namespace A188016.P12449087149780782150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188473 (n + 1) : ℚ) / (A188018 (n + 2) : ℚ) * (A188468 (n + 2) : ℚ)

end

end A188016.P12449087149780782150

namespace A188016

/-- `A188473(n+1)/A188018(n+2)*A188468(n+2)` -/
def P12449087149780782150.Spec : Prop :=
  ∀ n, P12449087149780782150.a n = (A188016 (n + 1) : ℚ)

end A188016

/-! ## A188016.P7708437382599514251

`A004956(A188435(n+1))`
-/

namespace A188016.P7708437382599514251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (A188435 (n + 1)).toNat

end

end A188016.P7708437382599514251

namespace A188016

/-- `A004956(A188435(n+1))` -/
def P7708437382599514251.Spec : Prop :=
  ∀ n, P7708437382599514251.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P6408889480998719471

`A005843(A188435(n+1))-A110654(n)`
-/

namespace A188016.P6408889480998719471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A188435 (n + 1)).toNat - A110654 n

end

end A188016.P6408889480998719471

namespace A188016

/-- `A005843(A188435(n+1))-A110654(n)` -/
def P6408889480998719471.Spec : Prop :=
  ∀ n, P6408889480998719471.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P13649600549150611748

`A000201(∪[A000201(n+1), A007066(n+1)])+1`
-/

namespace A188016.P13649600549150611748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007066 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n) + 1

end

end A188016.P13649600549150611748

namespace A188016

/-- `A000201(∪[A000201(n+1), A007066(n+1)])+1` -/
def P13649600549150611748.Spec : Prop :=
  ∀ n, P13649600549150611748.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P6512198301885444589

`A189662(A188435(n+1)+1)-1`
-/

namespace A188016.P6512198301885444589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189662 (A188435 (n + 1) + 1).toNat - 1

end

end A188016.P6512198301885444589

namespace A188016

/-- `A189662(A188435(n+1)+1)-1` -/
def P6512198301885444589.Spec : Prop :=
  ∀ n, P6512198301885444589.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P6931641136870018039

`∩[A026277(n+1), A188468(n+1)]`
-/

namespace A188016.P6931641136870018039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188016.P6931641136870018039

namespace A188016

/-- `∩[A026277(n+1), A188468(n+1)]` -/
def P6931641136870018039.Spec : Prop :=
  ∀ n, (P6931641136870018039.a n : ℤ) = A188016 (n + 1)

end A188016

/-! ## A188016.P14629036623571037753

`∩[A188019(n+1)-2, A188019(n+1)]`
-/

namespace A188016.P14629036623571037753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188016.P14629036623571037753

namespace A188016

/-- `∩[A188019(n+1)-2, A188019(n+1)]` -/
def P14629036623571037753.Spec : Prop :=
  ∀ n, (P14629036623571037753.a n : ℤ) = A188016 (n + 1)

end A188016

/-! ## A188016.P14650898378728522472

`A026351(comp[A026351(n)*A189661(n+1)])`
-/

namespace A188016.P14650898378728522472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n * A189661 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A188016.P14650898378728522472

namespace A188016

/-- `A026351(comp[A026351(n)*A189661(n+1)])` -/
def P14650898378728522472.Spec : Prop :=
  ∀ n, P14650898378728522472.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P8709954517402311846

`A005206(A188473(n+1))`
-/

namespace A188016.P8709954517402311846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A188473 (n + 1)).toNat

end

end A188016.P8709954517402311846

namespace A188016

/-- `A005206(A188473(n+1))` -/
def P8709954517402311846.Spec : Prop :=
  ∀ n, P8709954517402311846.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P11290671630717201451

`filter[A026351(n), A188014(#)]`
-/

namespace A188016.P11290671630717201451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188014 (f1 j).toNat = 1) n)

end

end A188016.P11290671630717201451

namespace A188016

/-- `filter[A026351(n), A188014(#)]` -/
def P11290671630717201451.Spec : Prop :=
  ∀ n, P11290671630717201451.a n = A188016 (n + 1)

end A188016

/-! ## A188016.P3144259813663936082

`filter[A344180(n), A188014(#)]`
-/

namespace A188016.P3144259813663936082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188014 (f1 j).toNat = 1) n)

end

end A188016.P3144259813663936082

namespace A188016

/-- `filter[A344180(n), A188014(#)]` -/
def P3144259813663936082.Spec : Prop :=
  ∀ n, P3144259813663936082.a n = A188016 (n + 1)

end A188016

/-!
# A188017: [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=6, [ ]=floor.

The programs for A188017, the canonical program `A188017.P1836281172235948211` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188017 has offset 1).

The definition of A188017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188017.P434923353360917949

`Δ[fp[A188019(n+1)]]`
-/

namespace A188017.P434923353360917949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188017.P434923353360917949

namespace A188017

/-- `Δ[fp[A188019(n+1)]]` -/
def P434923353360917949.Spec : Prop :=
  ∀ n, P434923353360917949.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P12418133346873950927

`char[A188019(1+n)-1]`
-/

namespace A188017.P12418133346873950927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188017.P12418133346873950927

namespace A188017

/-- `char[A188019(1+n)-1]` -/
def P12418133346873950927.Spec : Prop :=
  ∀ n, (P12418133346873950927.a n : ℤ) = A188017 (n + 1)

end A188017

/-! ## A188017.P11945169254640057663

`xor(1, char[A188018(n+1)-1])`
-/

namespace A188017.P11945169254640057663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A188017.P11945169254640057663

namespace A188017

/-- `xor(1, char[A188018(n+1)-1])` -/
def P11945169254640057663.Spec : Prop :=
  ∀ n, (P11945169254640057663.a n : ℤ) = A188017 (n + 1)

end A188017

/-! ## A188017.P15406618935853671710

`A096270(A188020(n+2)+n)`
-/

namespace A188017.P15406618935853671710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 (A188020 (n + 2) + (n : ℤ)).toNat

end

end A188017.P15406618935853671710

namespace A188017

/-- `A096270(A188020(n+2)+n)` -/
def P15406618935853671710.Spec : Prop :=
  ∀ n, P15406618935853671710.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P1692775815534299947

`A114986(A188020(n+2)+n)`
-/

namespace A188017.P1692775815534299947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 (A188020 (n + 2) + (n : ℤ)).toNat

end

end A188017.P1692775815534299947

namespace A188017

/-- `A114986(A188020(n+2)+n)` -/
def P1692775815534299947.Spec : Prop :=
  ∀ n, P1692775815534299947.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P1127593024232563416

`A188014(A188020(n+2)+n+1)`
-/

namespace A188017.P1127593024232563416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (A188020 (n + 2) + (n + 1 : ℤ)).toNat

end

end A188017.P1127593024232563416

namespace A188017

/-- `A188014(A188020(n+2)+n+1)` -/
def P1127593024232563416.Spec : Prop :=
  ∀ n, P1127593024232563416.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P13123681250499934648

`A188467(A002251(n)+1)`
-/

namespace A188017.P13123681250499934648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188467 (A002251 n + 1).toNat

end

end A188017.P13123681250499934648

namespace A188017

/-- `A188467(A002251(n)+1)` -/
def P13123681250499934648.Spec : Prop :=
  ∀ n, P13123681250499934648.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P1836281172235948211

`char[Δ[6*A060144(n)]+n]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A188017

/-- `char[Δ[6*A060144(n)]+n]` -/
def P1836281172235948211.Spec : Prop :=
  ∀ n, (P1836281172235948211.a n : ℤ) = A188017 (n + 1)

theorem P1836281172235948211.correct : P1836281172235948211.Spec := by
  intro n
  simp only [A188017, Nat.add_sub_cancel]

end A188017

/-! ## A188017.P14689720435671963667

`A188034(A022419(n+1))`
-/

namespace A188017.P14689720435671963667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A022419 (n + 1)).toNat

end

end A188017.P14689720435671963667

namespace A188017

/-- `A188034(A022419(n+1))` -/
def P14689720435671963667.Spec : Prop :=
  ∀ n, P14689720435671963667.a n = A188017 (n + 1)

end A188017

/-! ## A188017.P7730897812727646475

`and(A005713(n), A342715(n+2))`
-/

namespace A188017.P7730897812727646475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005713 n) (A342715 (n + 2))

end

end A188017.P7730897812727646475

namespace A188017

/-- `and(A005713(n), A342715(n+2))` -/
def P7730897812727646475.Spec : Prop :=
  ∀ n, P7730897812727646475.a n = A188017 (n + 1)

end A188017

/-!
# A188018: Positions of 0 in A188017; complement of A188019.

The programs for A188018, the canonical program `A188018.P1779164048503098880` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188018 has offset 1).

The definition of A188018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188018.P6016974073280888884

`1-ceil(ϕ²*ceil(∑[ϕ/a(n-1)]))` with `a(0)=-1, a(1)=-1`
-/

namespace A188018.P6016974073280888884
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [-1, -1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌈Real.goldenRatio ^ 2 * (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ : ℝ)⌉

end

end A188018.P6016974073280888884

namespace A188018

/-- `1-ceil(ϕ²*ceil(∑[ϕ/a(n-1)]))` -/
def P6016974073280888884.Spec : Prop :=
  ∀ n, P6016974073280888884.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P16914334603850231754

`floor(ϕ*A188468(n+1))`
-/

namespace A188018.P16914334603850231754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (A188468 (n + 1) : ℝ)⌋

end

end A188018.P16914334603850231754

namespace A188018

/-- `floor(ϕ*A188468(n+1))` -/
def P16914334603850231754.Spec : Prop :=
  ∀ n, P16914334603850231754.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P11289405255400534386

`A003622(comp[floor(ϕ*(n+1))+floor(ϕ*(n+1))+n+2]+1)+2`
-/

namespace A188018.P11289405255400534386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ + (⌊Real.goldenRatio * (n + 1 : ℝ)⌋ + (n : ℤ)) + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) + 2

end

end A188018.P11289405255400534386

namespace A188018

/-- `A003622(comp[floor(ϕ*(n+1))+floor(ϕ*(n+1))+n+2]+1)+2` -/
def P11289405255400534386.Spec : Prop :=
  ∀ n, P11289405255400534386.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P1779164048503098880

`A188468(n+1)+A188010(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188018

/-- `A188468(n+1)+A188010(n+1)` -/
def P1779164048503098880.Spec : Prop :=
  ∀ n, P1779164048503098880.a n = A188018 (n + 1)

theorem P1779164048503098880.correct : P1779164048503098880.Spec := by
  intro n
  simp only [A188018, Nat.add_sub_cancel]

end A188018

/-! ## A188018.P2363145408180297494

`A004957(floor(∑[ϕ/a(n-1)]+ϕ))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A188018.P2363145408180297494
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 1, 1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 ⌊∑ j ∈ Finset.range (n + 1), f1 j + Real.goldenRatio⌋.toNat

end

end A188018.P2363145408180297494

namespace A188018

/-- `A004957(floor(∑[ϕ/a(n-1)]+ϕ))` -/
def P2363145408180297494.Spec : Prop :=
  ∀ n, P2363145408180297494.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P9055563251053466062

`A001950(comp[floor(ϕ*(n+1))+floor(ϕ*(n+1))+n+2]+1)+1`
-/

namespace A188018.P9055563251053466062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ + (⌊Real.goldenRatio * (n + 1 : ℝ)⌋ + (n : ℤ)) + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) + 1

end

end A188018.P9055563251053466062

namespace A188018

/-- `A001950(comp[floor(ϕ*(n+1))+floor(ϕ*(n+1))+n+2]+1)+1` -/
def P9055563251053466062.Spec : Prop :=
  ∀ n, P9055563251053466062.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P14458236528691652847

`A026352(floor(∑[ϕ/a(n-1)]+ϕ))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A188018.P14458236528691652847
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 1, 1] fun n f1 =>
  Real.goldenRatio / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 ⌊∑ j ∈ Finset.range (n + 1), f1 j + Real.goldenRatio⌋.toNat

end

end A188018.P14458236528691652847

namespace A188018

/-- `A026352(floor(∑[ϕ/a(n-1)]+ϕ))` -/
def P14458236528691652847.Spec : Prop :=
  ∀ n, P14458236528691652847.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P10595605191668706377

`∩[A188015(n+1)+2, A188015(n+1)]`
-/

namespace A188018.P10595605191668706377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188015 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188015 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188018.P10595605191668706377

namespace A188018

/-- `∩[A188015(n+1)+2, A188015(n+1)]` -/
def P10595605191668706377.Spec : Prop :=
  ∀ n, (P10595605191668706377.a n : ℤ) = A188018 (n + 1)

end A188018

/-! ## A188018.P2899577204377342964

`A000201(A188468(n+1))`
-/

namespace A188018.P2899577204377342964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A188468 (n + 1)).toNat

end

end A188018.P2899577204377342964

namespace A188018

/-- `A000201(A188468(n+1))` -/
def P2899577204377342964.Spec : Prop :=
  ∀ n, P2899577204377342964.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P17573271855471506312

`A188024(A188010(n+1)+1+n)`
-/

namespace A188018.P17573271855471506312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188024 (A188010 (n + 1) + 1 + (n : ℤ)).toNat

end

end A188018.P17573271855471506312

namespace A188018

/-- `A188024(A188010(n+1)+1+n)` -/
def P17573271855471506312.Spec : Prop :=
  ∀ n, P17573271855471506312.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P12551509930729359354

`comp[A188019(n+1)-1]+1`
-/

namespace A188018.P12551509930729359354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188018.P12551509930729359354

namespace A188018

/-- `comp[A188019(n+1)-1]+1` -/
def P12551509930729359354.Spec : Prop :=
  ∀ n, (P12551509930729359354.a n : ℤ) = A188018 (n + 1)

end A188018

/-! ## A188018.P8744716417258974591

`A188435(2*A188010(n+1))`
-/

namespace A188018.P8744716417258974591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (2 * A188010 (n + 1)).toNat

end

end A188018.P8744716417258974591

namespace A188018

/-- `A188435(2*A188010(n+1))` -/
def P8744716417258974591.Spec : Prop :=
  ∀ n, P8744716417258974591.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P17262583565735506352

`A188010(2*A188010(n+1)+1)`
-/

namespace A188018.P17262583565735506352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188010 (2 * A188010 (n + 1) + 1).toNat

end

end A188018.P17262583565735506352

namespace A188018

/-- `A188010(2*A188010(n+1)+1)` -/
def P17262583565735506352.Spec : Prop :=
  ∀ n, P17262583565735506352.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P17976188877434045678

`A188468(n+1)+A004526(A188468(n+1)+A004526(n))`
-/

namespace A188018.P17976188877434045678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188468 (n + 1) + A004526 (A188468 (n + 1) + A004526 n).toNat

end

end A188018.P17976188877434045678

namespace A188018

/-- `A188468(n+1)+A004526(A188468(n+1)+A004526(n))` -/
def P17976188877434045678.Spec : Prop :=
  ∀ n, P17976188877434045678.a n = A188018 (n + 1)

end A188018

/-! ## A188018.P1086389827532016119

`eq[A188020(n+1), A392842(n+1)]`
-/

namespace A188018.P1086389827532016119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392842 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188018.P1086389827532016119

namespace A188018

/-- `eq[A188020(n+1), A392842(n+1)]` -/
def P1086389827532016119.Spec : Prop :=
  ∀ n, (P1086389827532016119.a n : ℤ) = A188018 (n + 1)

end A188018

/-!
# A188019: Positions of 1 in A188017; complement of A188018.

The programs for A188019, the canonical program `A188019.P360833777733158539` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188019 has offset 1).

The definition of A188019 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188019.P360833777733158539

`comp[A188018(1+n)-1]+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188019

/-- `comp[A188018(1+n)-1]+1` -/
def P360833777733158539.Spec : Prop :=
  ∀ n, (P360833777733158539.a n : ℤ) = A188019 (n + 1)

theorem P360833777733158539.correct : P360833777733158539.Spec := by
  intro n
  simp only [A188019, Nat.add_sub_cancel]

end A188019

/-! ## A188019.P8256907733578109993

`comp[A004957(comp[A101868(n+1)])]`
-/

namespace A188019.P8256907733578109993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101868 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188019.P8256907733578109993

namespace A188019

/-- `comp[A004957(comp[A101868(n+1)])]` -/
def P8256907733578109993.Spec : Prop :=
  ∀ n, (P8256907733578109993.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P4260507342228163333

`comp[A001950(A188010(n+1))]+1`
-/

namespace A188019.P4260507342228163333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A188010 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188019.P4260507342228163333

namespace A188019

/-- `comp[A001950(A188010(n+1))]+1` -/
def P4260507342228163333.Spec : Prop :=
  ∀ n, (P4260507342228163333.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P4467304881220036572

`record[(n+1)*A188017(n+1)]`
-/

namespace A188019.P4467304881220036572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188017 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188019.P4467304881220036572

namespace A188019

/-- `record[(n+1)*A188017(n+1)]` -/
def P4467304881220036572.Spec : Prop :=
  ∀ n, P4467304881220036572.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P8856798478608512954

`filter[A003233(n+1), A188017(#)]`
-/

namespace A188019.P8856798478608512954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P8856798478608512954

namespace A188019

/-- `filter[A003233(n+1), A188017(#)]` -/
def P8856798478608512954.Spec : Prop :=
  ∀ n, P8856798478608512954.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P7811796815182696232

`filter[A187485(n+1), A188017(#)]`
-/

namespace A188019.P7811796815182696232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P7811796815182696232

namespace A188019

/-- `filter[A187485(n+1), A188017(#)]` -/
def P7811796815182696232.Spec : Prop :=
  ∀ n, P7811796815182696232.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P12802759769328703969

`filter[A187947(n+1), A188017(#)]`
-/

namespace A188019.P12802759769328703969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P12802759769328703969

namespace A188019

/-- `filter[A187947(n+1), A188017(#)]` -/
def P12802759769328703969.Spec : Prop :=
  ∀ n, P12802759769328703969.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P13856985839538394207

`filter[A188013(n+1), A188017(#)]`
-/

namespace A188019.P13856985839538394207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188013 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P13856985839538394207

namespace A188019

/-- `filter[A188013(n+1), A188017(#)]` -/
def P13856985839538394207.Spec : Prop :=
  ∀ n, P13856985839538394207.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P8467491243544307440

`filter[A188033(n+1), A188017(#)]`
-/

namespace A188019.P8467491243544307440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188033 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P8467491243544307440

namespace A188019

/-- `filter[A188033(n+1), A188017(#)]` -/
def P8467491243544307440.Spec : Prop :=
  ∀ n, P8467491243544307440.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P8124692943514838605

`filter[A188437(n+1), A188017(#)]`
-/

namespace A188019.P8124692943514838605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P8124692943514838605

namespace A188019

/-- `filter[A188437(n+1), A188017(#)]` -/
def P8124692943514838605.Spec : Prop :=
  ∀ n, P8124692943514838605.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P10827484739979206194

`filter[A242094(n+1), A188017(#)]`
-/

namespace A188019.P10827484739979206194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188017 (f1 j).toNat = 1) n)

end

end A188019.P10827484739979206194

namespace A188019

/-- `filter[A242094(n+1), A188017(#)]` -/
def P10827484739979206194.Spec : Prop :=
  ∀ n, P10827484739979206194.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P735651921657351300

`eq[A114986(n), A188020(n+1)]`
-/

namespace A188019.P735651921657351300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188019.P735651921657351300

namespace A188019

/-- `eq[A114986(n), A188020(n+1)]` -/
def P735651921657351300.Spec : Prop :=
  ∀ n, (P735651921657351300.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P2626946565334403744

`eq[A188020(n+1)+A000007(n), A096270(n)]`
-/

namespace A188019.P2626946565334403744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (n + 1) + A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188019.P2626946565334403744

namespace A188019

/-- `eq[A188020(n+1)+A000007(n), A096270(n)]` -/
def P2626946565334403744.Spec : Prop :=
  ∀ n, (P2626946565334403744.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P16100783714533607652

`record[A188017(A008619(n))+A025480(n)]`
-/

namespace A188019.P16100783714533607652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (A008619 n).toNat + A025480 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188019.P16100783714533607652

namespace A188019

/-- `record[A188017(A008619(n))+A025480(n)]` -/
def P16100783714533607652.Spec : Prop :=
  ∀ n, P16100783714533607652.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P11721487413515200325

`record[A188017(A008619(n))-A001057(n)]`
-/

namespace A188019.P11721487413515200325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (A008619 n).toNat - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188019.P11721487413515200325

namespace A188019

/-- `record[A188017(A008619(n))-A001057(n)]` -/
def P11721487413515200325.Spec : Prop :=
  ∀ n, P11721487413515200325.a n = A188019 (n + 1)

end A188019

/-! ## A188019.P10836049357749027396

`lt[∑[A188014(2*n+1)], A329130(n)]`
-/

namespace A188019.P10836049357749027396
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329130 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A188019.P10836049357749027396

namespace A188019

/-- `lt[∑[A188014(2*n+1)], A329130(n)]` -/
def P10836049357749027396.Spec : Prop :=
  ∀ n, (P10836049357749027396.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P15344293478750856011

`lt[A001950(2*n+3), A035338(A329130(n))]`
-/

namespace A188019.P15344293478750856011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035338 (A329130 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188019.P15344293478750856011

namespace A188019

/-- `lt[A001950(2*n+3), A035338(A329130(n))]` -/
def P15344293478750856011.Spec : Prop :=
  ∀ n, (P15344293478750856011.a n : ℤ) = A188019 (n + 1)

end A188019

/-! ## A188019.P15229939478765016334

`lt[A035336(2*n+5), A035339(A329130(n))]`
-/

namespace A188019.P15229939478765016334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035336 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035339 (A329130 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188019.P15229939478765016334

namespace A188019

/-- `lt[A035336(2*n+5), A035339(A329130(n))]` -/
def P15229939478765016334.Spec : Prop :=
  ∀ n, (P15229939478765016334.a n : ℤ) = A188019 (n + 1)

end A188019

/-!
# A188020: [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=7, [ ]=floor.

The programs for A188020, the canonical program `A188020.P10686154921417870516` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188020 has offset 1).

The definition of A188020 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188020.P1374131848571097457

`Δ[fp[A188025(n+1)]]`
-/

namespace A188020.P1374131848571097457
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188025 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188020.P1374131848571097457

namespace A188020

/-- `Δ[fp[A188025(n+1)]]` -/
def P1374131848571097457.Spec : Prop :=
  ∀ n, P1374131848571097457.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P14141847928946834588

`char[A188025(1+n)-1]`
-/

namespace A188020.P14141847928946834588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188025 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188020.P14141847928946834588

namespace A188020

/-- `char[A188025(1+n)-1]` -/
def P14141847928946834588.Spec : Prop :=
  ∀ n, (P14141847928946834588.a n : ℤ) = A188020 (n + 1)

end A188020

/-! ## A188020.P10686154921417870516

`A003849(n)*A188470(A123070(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188020

/-- `A003849(n)*A188470(A123070(n+1))` -/
def P10686154921417870516.Spec : Prop :=
  ∀ n, P10686154921417870516.a n = A188020 (n + 1)

theorem P10686154921417870516.correct : P10686154921417870516.Spec := by
  intro n
  simp only [A188020, Nat.add_sub_cancel]

end A188020

/-! ## A188020.P1125006724719336966

`A188027(1+n)*A188027(n+3)`
-/

namespace A188020.P1125006724719336966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188027 (1 + n) * A188027 (n + 3)

end

end A188020.P1125006724719336966

namespace A188020

/-- `A188027(1+n)*A188027(n+3)` -/
def P1125006724719336966.Spec : Prop :=
  ∀ n, P1125006724719336966.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P4467968579581794125

`A188014(A188031(n+5)+n)`
-/

namespace A188020.P4467968579581794125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (A188031 (n + 5) + (n : ℤ)).toNat

end

end A188020.P4467968579581794125

namespace A188020

/-- `A188014(A188031(n+5)+n)` -/
def P4467968579581794125.Spec : Prop :=
  ∀ n, P4467968579581794125.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P16667162616935724171

`A188034(A188031(n+5)+n)`
-/

namespace A188020.P16667162616935724171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A188031 (n + 5) + (n : ℤ)).toNat

end

end A188020.P16667162616935724171

namespace A188020

/-- `A188034(A188031(n+5)+n)` -/
def P16667162616935724171.Spec : Prop :=
  ∀ n, P16667162616935724171.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P15991585786093132723

`A096270(n)*A188034(A022419(n))`
-/

namespace A188020.P15991585786093132723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n * A188034 (A022419 n).toNat

end

end A188020.P15991585786093132723

namespace A188020

/-- `A096270(n)*A188034(A022419(n))` -/
def P15991585786093132723.Spec : Prop :=
  ∀ n, P15991585786093132723.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P2354143634859618810

`A089809(n+1)*A188034(A022419(n))`
-/

namespace A188020.P2354143634859618810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089809 (n + 1) * A188034 (A022419 n).toNat

end

end A188020.P2354143634859618810

namespace A188020

/-- `A089809(n+1)*A188034(A022419(n))` -/
def P2354143634859618810.Spec : Prop :=
  ∀ n, P2354143634859618810.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P1874467741642146919

`A188034(n+1)*A188034(A022419(n))`
-/

namespace A188020.P1874467741642146919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1) * A188034 (A022419 n).toNat

end

end A188020.P1874467741642146919

namespace A188020

/-- `A188034(n+1)*A188034(A022419(n))` -/
def P1874467741642146919.Spec : Prop :=
  ∀ n, P1874467741642146919.a n = A188020 (n + 1)

end A188020

/-! ## A188020.P18037064146008001562

`A108357(A232640(n+1))`
-/

namespace A188020.P18037064146008001562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108357 (A232640 (n + 1)).toNat

end

end A188020.P18037064146008001562

namespace A188020

/-- `A108357(A232640(n+1))` -/
def P18037064146008001562.Spec : Prop :=
  ∀ n, P18037064146008001562.a n = A188020 (n + 1)

end A188020

/-!
# A188021: Expansion of (x^2)/[(1-x)*(1-3*x^2-x^3)].

The programs for A188021, the canonical program `A188021.P11951133369711768480` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188021 has offset 0).

The definition of A188021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188021.P11951133369711768480

`a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188021

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-a(n-4)` -/
def P11951133369711768480.Spec : Prop :=
  ∀ n, P11951133369711768480.a n = A188021 n

theorem P11951133369711768480.correct : P11951133369711768480.Spec := by
  intro n
  simp only [A188021]

end A188021

/-! ## A188021.P1479898634659888552

`A187498(3*n)`
-/

namespace A188021.P1479898634659888552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187498 (3 * n)

end

end A188021.P1479898634659888552

namespace A188021

/-- `A187498(3*n)` -/
def P1479898634659888552.Spec : Prop :=
  ∀ n, P1479898634659888552.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1479898634659888552.correct : P1479898634659888552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P1479898634659888552.a, A188021.P11951133369711768480.a] [A187498, A187498.P2547254439826637731.a]

end A188021

/-! ## A188021.P10312308867904684078

`ogf(x^2/(1-x-3x^2+2x^3+x^4))`
-/

namespace A188021.P10312308867904684078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -1, -3, 2, 1] n

end

end A188021.P10312308867904684078

namespace A188021

/-- `ogf(x^2/(1-x-3x^2+2x^3+x^4))` -/
def P10312308867904684078.Spec : Prop :=
  ∀ n, P10312308867904684078.a n = A188021 n

/-- Found by the tactic `generating_function`. -/
theorem P10312308867904684078.correct : P10312308867904684078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188021, Nat.add_sub_cancel, A188021.P10312308867904684078.a, A188021.P11951133369711768480.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A188021

/-! ## A188021.P7655536537027279480

`∑[a(n-3)+3*a(n-2)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A188021.P7655536537027279480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 3) + 3 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188021.P7655536537027279480

namespace A188021

/-- `∑[a(n-3)+3*a(n-2)]` -/
def P7655536537027279480.Spec : Prop :=
  ∀ n, (P7655536537027279480.a n : ℤ) = A188021 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7655536537027279480.correct : P7655536537027279480.Spec := by
  sequence_tactic Tactics.keepers_merged [A188021] [A188021.P7655536537027279480.f1, A188021.P7655536537027279480.a, A188021.P11951133369711768480.a] []

end A188021

/-! ## A188021.P12293256882934332301

`1+3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A188021.P12293256882934332301
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  1 + 3 * a (n - 2) + a (n - 3)

end

end A188021.P12293256882934332301

namespace A188021

/-- `1+3*a(n-2)+a(n-3)` -/
def P12293256882934332301.Spec : Prop :=
  ∀ n, (P12293256882934332301.a n : ℤ) = A188021 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12293256882934332301.correct : P12293256882934332301.Spec := by
  sequence_tactic Tactics.keepers_merged [A188021] [A188021.P12293256882934332301.a, A188021.P11951133369711768480.a] []

end A188021

/-! ## A188021.P6021732048722166919

`A187496(3*n+2)`
-/

namespace A188021.P6021732048722166919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187496 (3 * n + 2)

end

end A188021.P6021732048722166919

namespace A188021

/-- `A187496(3*n+2)` -/
def P6021732048722166919.Spec : Prop :=
  ∀ n, P6021732048722166919.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6021732048722166919.correct : P6021732048722166919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P6021732048722166919.a, A188021.P11951133369711768480.a] [A187496, A187496.P846918191889463809.a]

end A188021

/-! ## A188021.P200262882457119974

`A187495(3*n+5)`
-/

namespace A188021.P200262882457119974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187495 (3 * n + 5)

end

end A188021.P200262882457119974

namespace A188021

/-- `A187495(3*n+5)` -/
def P200262882457119974.Spec : Prop :=
  ∀ n, P200262882457119974.a n = A188021 n

end A188021

/-! ## A188021.P1531109122307586131

`∑[A052931(n)-A188048(n)]`
-/

namespace A188021.P1531109122307586131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052931 n - A188048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188021.P1531109122307586131

namespace A188021

/-- `∑[A052931(n)-A188048(n)]` -/
def P1531109122307586131.Spec : Prop :=
  ∀ n, P1531109122307586131.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1531109122307586131.correct : P1531109122307586131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P1531109122307586131.f1, A188021.P1531109122307586131.a, A188021.P11951133369711768480.a] [A052931, A052931.P8197643211734053952.a, A188048, A188048.P15387653882527825682.a]

end A188021

/-! ## A188021.P15386963206471131617

`∑[A052931(n)-A187497(3*n+1)]`
-/

namespace A188021.P15386963206471131617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052931 n - A187497 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188021.P15386963206471131617

namespace A188021

/-- `∑[A052931(n)-A187497(3*n+1)]` -/
def P15386963206471131617.Spec : Prop :=
  ∀ n, P15386963206471131617.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15386963206471131617.correct : P15386963206471131617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P15386963206471131617.f1, A188021.P15386963206471131617.a, A188021.P11951133369711768480.a] [A052931, A052931.P8197643211734053952.a, A187497, A187497.P5167370357762348075.a]

end A188021

/-! ## A188021.P17832634303817066122

`∑[A188048(n)]-A061551(n)`
-/

namespace A188021.P17832634303817066122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A061551 n

end

end A188021.P17832634303817066122

namespace A188021

/-- `∑[A188048(n)]-A061551(n)` -/
def P17832634303817066122.Spec : Prop :=
  ∀ n, P17832634303817066122.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17832634303817066122.correct : P17832634303817066122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P17832634303817066122.f1, A188021.P17832634303817066122.a, A188021.P11951133369711768480.a] [A061551, A061551.P15914493708777200643.a, A188048, A188048.P15387653882527825682.a]

end A188021

/-! ## A188021.P14878634035363307355

`A188022(n+1)-A061551(n)`
-/

namespace A188021.P14878634035363307355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188022 (n + 1) - A061551 n

end

end A188021.P14878634035363307355

namespace A188021

/-- `A188022(n+1)-A061551(n)` -/
def P14878634035363307355.Spec : Prop :=
  ∀ n, P14878634035363307355.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14878634035363307355.correct : P14878634035363307355.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P14878634035363307355.a, A188021.P11951133369711768480.a] [A061551, A061551.P15914493708777200643.a, A188022, A188022.P8007241463055667073.a]

end A188021

/-! ## A188021.P12255884418424087830

`∑[A187497(3*n+1)]-A061551(n)`
-/

namespace A188021.P12255884418424087830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187497 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A061551 n

end

end A188021.P12255884418424087830

namespace A188021

/-- `∑[A187497(3*n+1)]-A061551(n)` -/
def P12255884418424087830.Spec : Prop :=
  ∀ n, P12255884418424087830.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12255884418424087830.correct : P12255884418424087830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P12255884418424087830.f1, A188021.P12255884418424087830.a, A188021.P11951133369711768480.a] [A061551, A061551.P15914493708777200643.a, A187497, A187497.P5167370357762348075.a]

end A188021

/-! ## A188021.P6545479396717134540

`A188048(n+1)+A052931(n)-A061551(n+1)`
-/

namespace A188021.P6545479396717134540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 (n + 1) + (A052931 n - A061551 (n + 1))

end

end A188021.P6545479396717134540

namespace A188021

/-- `A188048(n+1)+A052931(n)-A061551(n+1)` -/
def P6545479396717134540.Spec : Prop :=
  ∀ n, P6545479396717134540.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6545479396717134540.correct : P6545479396717134540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P6545479396717134540.a, A188021.P11951133369711768480.a] [A052931, A052931.P8197643211734053952.a, A061551, A061551.P15914493708777200643.a, A188048, A188048.P15387653882527825682.a]

end A188021

/-! ## A188021.P6652548275483764024

`Δ[A061551(n+1)]-A061551(n)`
-/

namespace A188021.P6652548275483764024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A061551 n

end

end A188021.P6652548275483764024

namespace A188021

/-- `Δ[A061551(n+1)]-A061551(n)` -/
def P6652548275483764024.Spec : Prop :=
  ∀ n, P6652548275483764024.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6652548275483764024.correct : P6652548275483764024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P6652548275483764024.f1, A188021.P6652548275483764024.a, A188021.P11951133369711768480.a] [A061551, A061551.P15914493708777200643.a]

end A188021

/-! ## A188021.P14033894594115345939

`A217733(n+1)-A065455(n+1)`
-/

namespace A188021.P14033894594115345939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217733 (n + 1) - A065455 (n + 1)

end

end A188021.P14033894594115345939

namespace A188021

/-- `A217733(n+1)-A065455(n+1)` -/
def P14033894594115345939.Spec : Prop :=
  ∀ n, P14033894594115345939.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14033894594115345939.correct : P14033894594115345939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P14033894594115345939.a, A188021.P11951133369711768480.a] [A065455, A065455.P777768816140198286.a, A217733, A217733.P2409440368573080498.a]

end A188021

/-! ## A188021.P14594623505669257495

`A217733(n)-Δ[Δ[A217733(n)]]`
-/

namespace A188021.P14594623505669257495
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217733 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217733 n - (f1 (n + 1) - f1 n)

end

end A188021.P14594623505669257495

namespace A188021

/-- `A217733(n)-Δ[Δ[A217733(n)]]` -/
def P14594623505669257495.Spec : Prop :=
  ∀ n, P14594623505669257495.a n = A188021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14594623505669257495.correct : P14594623505669257495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188021] [A188021.P14594623505669257495.f2, A188021.P14594623505669257495.f1, A188021.P14594623505669257495.a, A188021.P11951133369711768480.a] [A217733, A217733.P2409440368573080498.a]

end A188021

/-! ## A188021.P15160082809113460087

`∑[A076264(n)²%A076264(n+1)-A188048(n)]`
-/

namespace A188021.P15160082809113460087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076264 n ^ 2) (A076264 (n + 1)) - A188048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188021.P15160082809113460087

namespace A188021

/-- `∑[A076264(n)²%A076264(n+1)-A188048(n)]` -/
def P15160082809113460087.Spec : Prop :=
  ∀ n, P15160082809113460087.a n = A188021 n

end A188021

/-!
# A188022: Expansion of x*(1+x) / (1-3*x^2-x^3).

The programs for A188022, the canonical program `A188022.P8007241463055667073` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188022 has offset 0).

The definition of A188022 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+x^2)/(1-3x^2-x^3))` (program `A188022.P8007241463055667073`, by `A188022.P8007241463055667073.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A188022.P8007241463055667073

`ogf((x+x^2)/(1-3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188022

/-- `ogf((x+x^2)/(1-3x^2-x^3))` -/
def P8007241463055667073.Spec : Prop :=
  ∀ n, P8007241463055667073.a n = A188022 n

theorem P8007241463055667073.correct : P8007241463055667073.Spec := by
  intro n
  simp only [A188022]

end A188022

/-! ## A188022.P10279249142296002029

`3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A188022.P10279249142296002029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  3 * a (n - 2) + a (n - 3)

end

end A188022.P10279249142296002029

namespace A188022

/-- `3*a(n-2)+a(n-3)` -/
def P10279249142296002029.Spec : Prop :=
  ∀ n, (P10279249142296002029.a n : ℤ) = A188022 n

/-- Found by the tactic `generating_function`. -/
theorem P10279249142296002029.correct : P10279249142296002029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P10279249142296002029.a, A188022.P8007241463055667073.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188022

/-! ## A188022.P108143430437621412

`A187498(3*n+1)`
-/

namespace A188022.P108143430437621412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187498 (3 * n + 1)

end

end A188022.P108143430437621412

namespace A188022

/-- `A187498(3*n+1)` -/
def P108143430437621412.Spec : Prop :=
  ∀ n, P108143430437621412.a n = A188022 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P108143430437621412.correct : P108143430437621412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188022] [A188022.P108143430437621412.a, A188022.P8007241463055667073.a] [A187498, A187498.P2547254439826637731.a]

end A188022

/-! ## A188022.P16050334855195793300

`4*a(n-2)-(a(n-2)-a(n-3))` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A188022.P16050334855195793300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  4 * a (n - 2) - (a (n - 2) - a (n - 3))

end

end A188022.P16050334855195793300

namespace A188022

/-- `4*a(n-2)-(a(n-2)-a(n-3))` -/
def P16050334855195793300.Spec : Prop :=
  ∀ n, P16050334855195793300.a n = A188022 n

/-- Found by the tactic `generating_function`. -/
theorem P16050334855195793300.correct : P16050334855195793300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P16050334855195793300.a, A188022.P8007241463055667073.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188022

/-! ## A188022.P605912589744059433

`a(n-2)+a(n-2)+a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A188022.P605912589744059433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + a (n - 3)))

end

end A188022.P605912589744059433

namespace A188022

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-3)` -/
def P605912589744059433.Spec : Prop :=
  ∀ n, (P605912589744059433.a n : ℤ) = A188022 n

/-- Found by the tactic `generating_function`. -/
theorem P605912589744059433.correct : P605912589744059433.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P605912589744059433.a, A188022.P8007241463055667073.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188022

/-! ## A188022.P5138314159895725511

`A187497(3*n+2)`
-/

namespace A188022.P5138314159895725511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187497 (3 * n + 2)

end

end A188022.P5138314159895725511

namespace A188022

/-- `A187497(3*n+2)` -/
def P5138314159895725511.Spec : Prop :=
  ∀ n, P5138314159895725511.a n = A188022 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5138314159895725511.correct : P5138314159895725511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188022] [A188022.P5138314159895725511.a, A188022.P8007241463055667073.a] [A187497, A187497.P5167370357762348075.a]

end A188022

/-! ## A188022.P8307763135351386885

`∑[A188048(abs(1-n))]`
-/

namespace A188022.P8307763135351386885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188022.P8307763135351386885

namespace A188022

/-- `∑[A188048(abs(1-n))]` -/
def P8307763135351386885.Spec : Prop :=
  ∀ n, P8307763135351386885.a n = A188022 n

end A188022

/-! ## A188022.P8682687081306677546

`A188048(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A188022.P8682687081306677546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A188048 (n - 1) + a (n - 1)

end

end A188022.P8682687081306677546

namespace A188022

/-- `A188048(n-1)+a(n-1)` -/
def P8682687081306677546.Spec : Prop :=
  ∀ n, P8682687081306677546.a n = A188022 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8682687081306677546.correct : P8682687081306677546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188022] [A188022.P8682687081306677546.a, A188022.P8007241463055667073.a] [A188048, A188048.P15387653882527825682.a]

end A188022

/-! ## A188022.P2013780943496132989

`Δ[A061551(n)]`
-/

namespace A188022.P2013780943496132989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061551 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188022.P2013780943496132989

namespace A188022

/-- `Δ[A061551(n)]` -/
def P2013780943496132989.Spec : Prop :=
  ∀ n, P2013780943496132989.a n = A188022 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2013780943496132989.correct : P2013780943496132989.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P2013780943496132989.f1, A188022.P2013780943496132989.a, A188022.P8007241463055667073.a, A061551, A061551.P15914493708777200643.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1] [1, 0, -3, -1] [1, -1, -3, 2, 1] [1, -1, -6, 4, 11, -3, -5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188022

/-! ## A188022.P11089572624645495568

`∑[A188048(n)]-A188048(n)`
-/

namespace A188022.P11089572624645495568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A188048 n

end

end A188022.P11089572624645495568

namespace A188022

/-- `∑[A188048(n)]-A188048(n)` -/
def P11089572624645495568.Spec : Prop :=
  ∀ n, P11089572624645495568.a n = A188022 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11089572624645495568.correct : P11089572624645495568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188022] [A188022.P11089572624645495568.f1, A188022.P11089572624645495568.a, A188022.P8007241463055667073.a] [A188048, A188048.P15387653882527825682.a]

end A188022

/-! ## A188022.P13123372527907028569

`A061551(n+1)-A061551(n)`
-/

namespace A188022.P13123372527907028569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061551 (n + 1) - A061551 n

end

end A188022.P13123372527907028569

namespace A188022

/-- `A061551(n+1)-A061551(n)` -/
def P13123372527907028569.Spec : Prop :=
  ∀ n, P13123372527907028569.a n = A188022 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13123372527907028569.correct : P13123372527907028569.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P13123372527907028569.a, A188022.P8007241463055667073.a, A061551, A061551.P15914493708777200643.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1] [1, 0, -3, -1] [1, -1, -3, 2, 1] [1, -1, -6, 4, 11, -3, -5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188022

/-! ## A188022.P2940789110665587626

`A188048(n+1)+A188048(n+1)-A052931(n+1)`
-/

namespace A188022.P2940789110665587626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 (n + 1) + (A188048 (n + 1) - A052931 (n + 1))

end

end A188022.P2940789110665587626

namespace A188022

/-- `A188048(n+1)+A188048(n+1)-A052931(n+1)` -/
def P2940789110665587626.Spec : Prop :=
  ∀ n, P2940789110665587626.a n = A188022 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2940789110665587626.correct : P2940789110665587626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P2940789110665587626.a, A188022.P8007241463055667073.a, A052931, A052931.P8197643211734053952.a, A188048, A188048.P15387653882527825682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188022

/-! ## A188022.P12871725289946469497

`2*A188048(n+1)-A052931(n+1)`
-/

namespace A188022.P12871725289946469497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188048 (n + 1) - A052931 (n + 1)

end

end A188022.P12871725289946469497

namespace A188022

/-- `2*A188048(n+1)-A052931(n+1)` -/
def P12871725289946469497.Spec : Prop :=
  ∀ n, P12871725289946469497.a n = A188022 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12871725289946469497.correct : P12871725289946469497.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188022, Nat.add_sub_cancel, A188022.P12871725289946469497.a, A188022.P8007241463055667073.a, A052931, A052931.P8197643211734053952.a, A188048, A188048.P15387653882527825682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188022

/-! ## A188022.P16347523363095375508

`∑{#}[n, (-1)^(n-#)*C(n, #)*A123941(#)]`
-/

namespace A188022.P16347523363095375508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A123941 k : ℚ)

end

end A188022.P16347523363095375508

namespace A188022

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A123941(#)]` -/
def P16347523363095375508.Spec : Prop :=
  ∀ n, P16347523363095375508.a n = (A188022 n : ℚ)

end A188022

/-!
# A188023: Triangle read by rows, T(n,k) = k*A115361(n-1,k-1).

The programs for A188023, the canonical program `A188023.P2372481935540155922` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188023 has offset 1).

The definition of A188023 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A115361, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A188023.P2372481935540155922

`(col(n)+1)*A115361(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A188023

/-- `(col(n)+1)*A115361(C(row(n)+1, 2)+col(n))` -/
def P2372481935540155922.Spec : Prop :=
  ∀ n, P2372481935540155922.a n = A188023 (n + 1)

theorem P2372481935540155922.correct : P2372481935540155922.Spec := by
  intro n
  simp only [A188023, Nat.add_sub_cancel]

end A188023

/-! ## A188023.P6507666357786055999

`(col(n)+1)*A115361(n)`
-/

namespace A188023.P6507666357786055999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A115361 n

end

end A188023.P6507666357786055999

namespace A188023

/-- `(col(n)+1)*A115361(n)` -/
def P6507666357786055999.Spec : Prop :=
  ∀ n, P6507666357786055999.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P15780982331202560843

`(col(n)+1)*A115358(n)²`
-/

namespace A188023.P15780982331202560843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A115358 n ^ 2

end

end A188023.P15780982331202560843

namespace A188023

/-- `(col(n)+1)*A115358(n)²` -/
def P15780982331202560843.Spec : Prop :=
  ∀ n, P15780982331202560843.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P10876063722699566138

`and(1, A129691(n+1))*(col(n)+1)`
-/

namespace A188023.P10876063722699566138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A129691 (n + 1)) * (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A188023.P10876063722699566138

namespace A188023

/-- `and(1, A129691(n+1))*(col(n)+1)` -/
def P10876063722699566138.Spec : Prop :=
  ∀ n, P10876063722699566138.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P7198387689880313415

`A002260(1+n)*A115361(n)`
-/

namespace A188023.P7198387689880313415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (1 + n) * A115361 n

end

end A188023.P7198387689880313415

namespace A188023

/-- `A002260(1+n)*A115361(n)` -/
def P7198387689880313415.Spec : Prop :=
  ∀ n, P7198387689880313415.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P16905641566730418512

`(A002262(n)+1)*A115361(n)`
-/

namespace A188023.P16905641566730418512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A115361 n

end

end A188023.P16905641566730418512

namespace A188023

/-- `(A002262(n)+1)*A115361(n)` -/
def P16905641566730418512.Spec : Prop :=
  ∀ n, P16905641566730418512.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P5962911223545197861

`A050873(n+1)*A115361(n)`
-/

namespace A188023.P5962911223545197861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (n + 1) * A115361 n

end

end A188023.P5962911223545197861

namespace A188023

/-- `A050873(n+1)*A115361(n)` -/
def P5962911223545197861.Spec : Prop :=
  ∀ n, P5962911223545197861.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P10652467918809840024

`A115361(n)*A123275(n+1)`
-/

namespace A188023.P10652467918809840024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A123275 (n + 1)

end

end A188023.P10652467918809840024

namespace A188023

/-- `A115361(n)*A123275(n+1)` -/
def P10652467918809840024.Spec : Prop :=
  ∀ n, P10652467918809840024.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P14055092924243663

`A115361(n)*A127093(n+1)`
-/

namespace A188023.P14055092924243663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A127093 (n + 1)

end

end A188023.P14055092924243663

namespace A188023

/-- `A115361(n)*A127093(n+1)` -/
def P14055092924243663.Spec : Prop :=
  ∀ n, P14055092924243663.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P1935963681858982908

`A115361(n)*A175488(n+1)`
-/

namespace A188023.P1935963681858982908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A175488 (n + 1)

end

end A188023.P1935963681858982908

namespace A188023

/-- `A115361(n)*A175488(n+1)` -/
def P1935963681858982908.Spec : Prop :=
  ∀ n, P1935963681858982908.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P10847846730508909163

`A115361(n)*A327856(n+1)`
-/

namespace A188023.P10847846730508909163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A327856 (n + 1)

end

end A188023.P10847846730508909163

namespace A188023

/-- `A115361(n)*A327856(n+1)` -/
def P10847846730508909163.Spec : Prop :=
  ∀ n, P10847846730508909163.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P11304771304088651982

`A115361(n)*A334230(n+1)`
-/

namespace A188023.P11304771304088651982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A334230 (n + 1)

end

end A188023.P11304771304088651982

namespace A188023

/-- `A115361(n)*A334230(n+1)` -/
def P11304771304088651982.Spec : Prop :=
  ∀ n, P11304771304088651982.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P8833013979378797161

`A115361(n)*A357554(n+1)`
-/

namespace A188023.P8833013979378797161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A357554 (n + 1)

end

end A188023.P8833013979378797161

namespace A188023

/-- `A115361(n)*A357554(n+1)` -/
def P8833013979378797161.Spec : Prop :=
  ∀ n, P8833013979378797161.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P5524242860125495879

`lcm(A002260(n+1), A115358(n))`
-/

namespace A188023.P5524242860125495879
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002260 (n + 1)) (A115358 n)

end

end A188023.P5524242860125495879

namespace A188023

/-- `lcm(A002260(n+1), A115358(n))` -/
def P5524242860125495879.Spec : Prop :=
  ∀ n, (P5524242860125495879.a n : ℤ) = A188023 (n + 1)

end A188023

/-! ## A188023.P7210790685578780105

`A115361(n)*A307662(n+1)`
-/

namespace A188023.P7210790685578780105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115361 n * A307662 (n + 1)

end

end A188023.P7210790685578780105

namespace A188023

/-- `A115361(n)*A307662(n+1)` -/
def P7210790685578780105.Spec : Prop :=
  ∀ n, P7210790685578780105.a n = A188023 (n + 1)

end A188023

/-! ## A188023.P1299437835752132381

`A112544(n+1)*A115361(n)`
-/

namespace A188023.P1299437835752132381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112544 (n + 1) * A115361 n

end

end A188023.P1299437835752132381

namespace A188023

/-- `A112544(n+1)*A115361(n)` -/
def P1299437835752132381.Spec : Prop :=
  ∀ n, P1299437835752132381.a n = A188023 (n + 1)

end A188023

/-!
# A188024: Positions of 0 in A188020; complement of A188025.

The programs for A188024, the canonical program `A188024.P14928406718776886035` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188024 has offset 1).

The definition of A188024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5452 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188024.P2441733697672049985

`comp[A188025(n+1)-1]+1`
-/

namespace A188024.P2441733697672049985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188025 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188024.P2441733697672049985

namespace A188024

/-- `comp[A188025(n+1)-1]+1` -/
def P2441733697672049985.Spec : Prop :=
  ∀ n, (P2441733697672049985.a n : ℤ) = A188024 (n + 1)

end A188024

/-! ## A188024.P11720246733294679683

`∪[A188028(n+2)-2, A188028(n+2)]`
-/

namespace A188024.P11720246733294679683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188024.P11720246733294679683

namespace A188024

/-- `∪[A188028(n+2)-2, A188028(n+2)]` -/
def P11720246733294679683.Spec : Prop :=
  ∀ n, (P11720246733294679683.a n : ℤ) = A188024 (n + 1)

end A188024

/-! ## A188024.P533643732013089083

`a(n-1)+A188467(A060143(a(n-1))+1)+1` with `a(0)=1`
-/

namespace A188024.P533643732013089083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A188467 (A060143 (a (n - 1)).toNat + 1).toNat + 1)

end

end A188024.P533643732013089083

namespace A188024

/-- `a(n-1)+A188467(A060143(a(n-1))+1)+1` -/
def P533643732013089083.Spec : Prop :=
  ∀ n, P533643732013089083.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P4106436118469565727

`record[A323889(n)+A188020(A323889(n))]`
-/

namespace A188024.P4106436118469565727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323889 n + A188020 (A323889 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P4106436118469565727

namespace A188024

/-- `record[A323889(n)+A188020(A323889(n))]` -/
def P4106436118469565727.Spec : Prop :=
  ∀ n, P4106436118469565727.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P4448322738183778579

`eq[A028310(n)-n, A188020(A028310(n))]`
-/

namespace A188024.P4448322738183778579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188024.P4448322738183778579

namespace A188024

/-- `eq[A028310(n)-n, A188020(A028310(n))]` -/
def P4448322738183778579.Spec : Prop :=
  ∀ n, (P4448322738183778579.a n : ℤ) = A188024 (n + 1)

end A188024

/-! ## A188024.P11401734055160827213

`eq[A000007(n), A188020(A000007(n)+n)]`
-/

namespace A188024.P11401734055160827213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188024.P11401734055160827213

namespace A188024

/-- `eq[A000007(n), A188020(A000007(n)+n)]` -/
def P11401734055160827213.Spec : Prop :=
  ∀ n, (P11401734055160827213.a n : ℤ) = A188024 (n + 1)

end A188024

/-! ## A188024.P13890753842821140892

`comp[comp[A188020(n+2)+n]+1]+1`
-/

namespace A188024.P13890753842821140892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (n + 2) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A188024.P13890753842821140892

namespace A188024

/-- `comp[comp[A188020(n+2)+n]+1]+1` -/
def P13890753842821140892.Spec : Prop :=
  ∀ n, (P13890753842821140892.a n : ℤ) = A188024 (n + 1)

end A188024

/-! ## A188024.P14928406718776886035

`comp[A026351(n+1)*A188467(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188024

/-- `comp[A026351(n+1)*A188467(n+1)]` -/
def P14928406718776886035.Spec : Prop :=
  ∀ n, (P14928406718776886035.a n : ℤ) = A188024 (n + 1)

theorem P14928406718776886035.correct : P14928406718776886035.Spec := by
  intro n
  simp only [A188024, Nat.add_sub_cancel]

end A188024

/-! ## A188024.P1784296235067907349

`record[A188020(A008619(n))+A028242(n)]`
-/

namespace A188024.P1784296235067907349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A008619 n).toNat + A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P1784296235067907349

namespace A188024

/-- `record[A188020(A008619(n))+A028242(n)]` -/
def P1784296235067907349.Spec : Prop :=
  ∀ n, P1784296235067907349.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P3450504554566404755

`record[A008619(n)-A188027(A052938(n))]`
-/

namespace A188024.P3450504554566404755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A188027 (A052938 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P3450504554566404755

namespace A188024

/-- `record[A008619(n)-A188027(A052938(n))]` -/
def P3450504554566404755.Spec : Prop :=
  ∀ n, P3450504554566404755.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P11548031346348351123

`record[A188020(A003602(n+1))+A003602(n+1)]`
-/

namespace A188024.P11548031346348351123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A003602 (n + 1)).toNat + A003602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P11548031346348351123

namespace A188024

/-- `record[A188020(A003602(n+1))+A003602(n+1)]` -/
def P11548031346348351123.Spec : Prop :=
  ∀ n, P11548031346348351123.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P7812391523842285545

`record[A188020(A032742(n+1))+A032742(n+1)]`
-/

namespace A188024.P7812391523842285545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A032742 (n + 1)).toNat + A032742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P7812391523842285545

namespace A188024

/-- `record[A188020(A032742(n+1))+A032742(n+1)]` -/
def P7812391523842285545.Spec : Prop :=
  ∀ n, P7812391523842285545.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P13003222530493326296

`record[A188020(A154958(n))+A154958(n)]`
-/

namespace A188024.P13003222530493326296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A154958 n).toNat + A154958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P13003222530493326296

namespace A188024

/-- `record[A188020(A154958(n))+A154958(n)]` -/
def P13003222530493326296.Spec : Prop :=
  ∀ n, P13003222530493326296.a n = A188024 (n + 1)

end A188024

/-! ## A188024.P13844715071809560956

`record[A188020(A027750(n+1))+A027750(n+1)]`
-/

namespace A188024.P13844715071809560956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A027750 (n + 1)).toNat + A027750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188024.P13844715071809560956

namespace A188024

/-- `record[A188020(A027750(n+1))+A027750(n+1)]` -/
def P13844715071809560956.Spec : Prop :=
  ∀ n, P13844715071809560956.a n = A188024 (n + 1)

end A188024

/-!
# A188025: Positions of 1 in A188020; complement of A188024.

The programs for A188025, the canonical program `A188025.P8051068989946620211` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188025 has offset 1).

The definition of A188025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188025.P15741646616618112796

`ceil(ϕ*A188469(n+1))`
-/

namespace A188025.P15741646616618112796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (A188469 (n + 1) : ℝ)⌉

end

end A188025.P15741646616618112796

namespace A188025

/-- `ceil(ϕ*A188469(n+1))` -/
def P15741646616618112796.Spec : Prop :=
  ∀ n, P15741646616618112796.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P8051068989946620211

`A188469(n+1)+A188013(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188025

/-- `A188469(n+1)+A188013(n+1)` -/
def P8051068989946620211.Spec : Prop :=
  ∀ n, P8051068989946620211.a n = A188025 (n + 1)

theorem P8051068989946620211.correct : P8051068989946620211.Spec := by
  intro n
  simp only [A188025, Nat.add_sub_cancel]

end A188025

/-! ## A188025.P16923702886524401237

`A001950(A188013(n+1))`
-/

namespace A188025.P16923702886524401237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A188013 (n + 1)).toNat

end

end A188025.P16923702886524401237

namespace A188025

/-- `A001950(A188013(n+1))` -/
def P16923702886524401237.Spec : Prop :=
  ∀ n, P16923702886524401237.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P5673453463674269271

`record[A001950(n+1)*A188011(n+1)]`
-/

namespace A188025.P5673453463674269271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1) * A188011 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188025.P5673453463674269271

namespace A188025

/-- `record[A001950(n+1)*A188011(n+1)]` -/
def P5673453463674269271.Spec : Prop :=
  ∀ n, P5673453463674269271.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P5698602400250940703

`∩[A188029(n+1)-2, A188029(n+1)]`
-/

namespace A188025.P5698602400250940703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188029 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188025.P5698602400250940703

namespace A188025

/-- `∩[A188029(n+1)-2, A188029(n+1)]` -/
def P5698602400250940703.Spec : Prop :=
  ∀ n, (P5698602400250940703.a n : ℤ) = A188025 (n + 1)

end A188025

/-! ## A188025.P5746287523391871069

`A007067(A188469(n+1)-1)+2`
-/

namespace A188025.P5746287523391871069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007067 (A188469 (n + 1) - 1).toNat + 2

end

end A188025.P5746287523391871069

namespace A188025

/-- `A007067(A188469(n+1)-1)+2` -/
def P5746287523391871069.Spec : Prop :=
  ∀ n, P5746287523391871069.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P16771211889184046637

`A002251(A188469(n+1))`
-/

namespace A188025.P16771211889184046637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002251 (A188469 (n + 1)).toNat

end

end A188025.P16771211889184046637

namespace A188025

/-- `A002251(A188469(n+1))` -/
def P16771211889184046637.Spec : Prop :=
  ∀ n, P16771211889184046637.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P189893364944263589

`A022342(A188469(n+1)+1)`
-/

namespace A188025.P189893364944263589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (A188469 (n + 1) + 1).toNat

end

end A188025.P189893364944263589

namespace A188025

/-- `A022342(A188469(n+1)+1)` -/
def P189893364944263589.Spec : Prop :=
  ∀ n, P189893364944263589.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P5783402440348528002

`A000201(A188469(n+1)+1)-1`
-/

namespace A188025.P5783402440348528002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A188469 (n + 1) + 1).toNat - 1

end

end A188025.P5783402440348528002

namespace A188025

/-- `A000201(A188469(n+1)+1)-1` -/
def P5783402440348528002.Spec : Prop :=
  ∀ n, P5783402440348528002.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P10843038508537235020

`record[A026351(n+1)*A188467(n+1)]`
-/

namespace A188025.P10843038508537235020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (n + 1) * A188467 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188025.P10843038508537235020

namespace A188025

/-- `record[A026351(n+1)*A188467(n+1)]` -/
def P10843038508537235020.Spec : Prop :=
  ∀ n, P10843038508537235020.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P682335889442857368

`A026351(A188469(n+1)%(7*n+2))`
-/

namespace A188025.P682335889442857368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (Int.tmod (A188469 (n + 1)) (7 * n + 2 : ℤ)).toNat

end

end A188025.P682335889442857368

namespace A188025

/-- `A026351(A188469(n+1)%(7*n+2))` -/
def P682335889442857368.Spec : Prop :=
  ∀ n, P682335889442857368.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P16315832200758699284

`comp[A188024(n+1)-1]+1`
-/

namespace A188025.P16315832200758699284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188024 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188025.P16315832200758699284

namespace A188025

/-- `comp[A188024(n+1)-1]+1` -/
def P16315832200758699284.Spec : Prop :=
  ∀ n, (P16315832200758699284.a n : ℤ) = A188025 (n + 1)

end A188025

/-! ## A188025.P7894752893115140205

`A188019(A188013(n+1)+1+n)`
-/

namespace A188025.P7894752893115140205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (A188013 (n + 1) + 1 + (n : ℤ)).toNat

end

end A188025.P7894752893115140205

namespace A188025

/-- `A188019(A188013(n+1)+1+n)` -/
def P7894752893115140205.Spec : Prop :=
  ∀ n, P7894752893115140205.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P3765292202495096733

`A187485(2*∪[A187485(n+1), A188218(n+1)])`
-/

namespace A188025.P3765292202495096733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188218 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187485 (2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A188025.P3765292202495096733

namespace A188025

/-- `A187485(2*∪[A187485(n+1), A188218(n+1)])` -/
def P3765292202495096733.Spec : Prop :=
  ∀ n, P3765292202495096733.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P17827417428227045250

`eq[1, A188020(A028310(n))]`
-/

namespace A188025.P17827417428227045250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188020 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188025.P17827417428227045250

namespace A188025

/-- `eq[1, A188020(A028310(n))]` -/
def P17827417428227045250.Spec : Prop :=
  ∀ n, (P17827417428227045250.a n : ℤ) = A188025 (n + 1)

end A188025

/-! ## A188025.P5399494327517707978

`filter[A026351(n), A188020(#)]`
-/

namespace A188025.P5399494327517707978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188020 (f1 j).toNat = 1) n)

end

end A188025.P5399494327517707978

namespace A188025

/-- `filter[A026351(n), A188020(#)]` -/
def P5399494327517707978.Spec : Prop :=
  ∀ n, P5399494327517707978.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P10543811086703150892

`filter[A116966(n), A188020(#)]`
-/

namespace A188025.P10543811086703150892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188020 (f1 j).toNat = 1) n)

end

end A188025.P10543811086703150892

namespace A188025

/-- `filter[A116966(n), A188020(#)]` -/
def P10543811086703150892.Spec : Prop :=
  ∀ n, P10543811086703150892.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P16179344170714896029

`filter[A307295(n), A188020(#)]`
-/

namespace A188025.P16179344170714896029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188020 (f1 j).toNat = 1) n)

end

end A188025.P16179344170714896029

namespace A188025

/-- `filter[A307295(n), A188020(#)]` -/
def P16179344170714896029.Spec : Prop :=
  ∀ n, P16179344170714896029.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P7878911307398180782

`filter[A344180(n), A188020(#)]`
-/

namespace A188025.P7878911307398180782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188020 (f1 j).toNat = 1) n)

end

end A188025.P7878911307398180782

namespace A188025

/-- `filter[A344180(n), A188020(#)]` -/
def P7878911307398180782.Spec : Prop :=
  ∀ n, P7878911307398180782.a n = A188025 (n + 1)

end A188025

/-! ## A188025.P4808540246861703354

`filter[A001950(n+1), A188020(#)]`
-/

namespace A188025.P4808540246861703354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188020 (f1 j).toNat = 1) n)

end

end A188025.P4808540246861703354

namespace A188025

/-- `filter[A001950(n+1), A188020(#)]` -/
def P4808540246861703354.Spec : Prop :=
  ∀ n, P4808540246861703354.a n = A188025 (n + 1)

end A188025

/-!
# A188026: Positions of 0 in the zero-one sequence given by z(n)=[nr]-[nr-8r]-[8r], where r=(1+sqrt(5))/2, [ ]=floor, n>=1.

The programs for A188026, the canonical program `A188026.P8643850523822445030` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188026 has offset 1).

The definition of A188026 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188026.P8643850523822445030

`4*ceil(ϕ*comp[ceil(ϕ*n)])+n`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188026

/-- `4*ceil(ϕ*comp[ceil(ϕ*n)])+n` -/
def P8643850523822445030.Spec : Prop :=
  ∀ n, P8643850523822445030.a n = A188026 (n + 1)

theorem P8643850523822445030.correct : P8643850523822445030.Spec := by
  intro n
  simp only [A188026, Nat.add_sub_cancel]

end A188026

/-! ## A188026.P7420223626136007108

`floor(ϕ*A188471(n+1))`
-/

namespace A188026.P7420223626136007108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (A188471 (n + 1) : ℝ)⌋

end

end A188026.P7420223626136007108

namespace A188026

/-- `floor(ϕ*A188471(n+1))` -/
def P7420223626136007108.Spec : Prop :=
  ∀ n, P7420223626136007108.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P13911879222968580461

`ceil(A188012(n+1)/(1/ϕ)²)`
-/

namespace A188026.P13911879222968580461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A188012 (n + 1) : ℝ) / (1 / Real.goldenRatio) ^ 2⌉

end

end A188026.P13911879222968580461

namespace A188026

/-- `ceil(A188012(n+1)/(1/ϕ)²)` -/
def P13911879222968580461.Spec : Prop :=
  ∀ n, P13911879222968580461.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P168832151254769888

`A101642(A026352(n))`
-/

namespace A188026.P168832151254769888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101642 (A026352 n).toNat

end

end A188026.P168832151254769888

namespace A188026

/-- `A101642(A026352(n))` -/
def P168832151254769888.Spec : Prop :=
  ∀ n, P168832151254769888.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P9340877546042635535

`A188438(comp[floor(ϕ*(n+1))]+1)`
-/

namespace A188026.P9340877546042635535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188438 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A188026.P9340877546042635535

namespace A188026

/-- `A188438(comp[floor(ϕ*(n+1))]+1)` -/
def P9340877546042635535.Spec : Prop :=
  ∀ n, P9340877546042635535.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P9960533722741218854

`A188012(∑[runs[ceil(n/ϕ)]]+n+1)`
-/

namespace A188026.P9960533722741218854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188012 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 1))

end

end A188026.P9960533722741218854

namespace A188026

/-- `A188012(∑[runs[ceil(n/ϕ)]]+n+1)` -/
def P9960533722741218854.Spec : Prop :=
  ∀ n, P9960533722741218854.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P12556627109650659962

`record[A188438(n+1)/A001468(n)]`
-/

namespace A188026.P12556627109650659962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188438 (n + 1) : ℚ) / (A001468 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188026.P12556627109650659962

namespace A188026

/-- `record[A188438(n+1)/A001468(n)]` -/
def P12556627109650659962.Spec : Prop :=
  ∀ n, P12556627109650659962.a n = (A188026 (n + 1) : ℚ)

end A188026

/-! ## A188026.P9879695473680782832

`A188032(A284624(n+1))`
-/

namespace A188026.P9879695473680782832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188032 (A284624 (n + 1)).toNat

end

end A188026.P9879695473680782832

namespace A188026

/-- `A188032(A284624(n+1))` -/
def P9879695473680782832.Spec : Prop :=
  ∀ n, P9879695473680782832.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P16552404330243051101

`A081843(A047924(n))`
-/

namespace A188026.P16552404330243051101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081843 (A047924 n).toNat

end

end A188026.P16552404330243051101

namespace A188026

/-- `A081843(A047924(n))` -/
def P16552404330243051101.Spec : Prop :=
  ∀ n, P16552404330243051101.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P5995638726561704934

`A003623(A188434(n+1))`
-/

namespace A188026.P5995638726561704934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (A188434 (n + 1)).toNat

end

end A188026.P5995638726561704934

namespace A188026

/-- `A003623(A188434(n+1))` -/
def P5995638726561704934.Spec : Prop :=
  ∀ n, P5995638726561704934.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P14505513589244709351

`A004976(A276885(n+1)+1)`
-/

namespace A188026.P14505513589244709351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004976 (A276885 (n + 1) + 1).toNat

end

end A188026.P14505513589244709351

namespace A188026

/-- `A004976(A276885(n+1)+1)` -/
def P14505513589244709351.Spec : Prop :=
  ∀ n, P14505513589244709351.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P853852917959349282

`A188018(A288709(n+1))`
-/

namespace A188026.P853852917959349282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188018 (A288709 (n + 1)).toNat

end

end A188026.P853852917959349282

namespace A188026

/-- `A188018(A288709(n+1))` -/
def P853852917959349282.Spec : Prop :=
  ∀ n, P853852917959349282.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P1301018675850589072

`A188473(A188434(n+1)+n)`
-/

namespace A188026.P1301018675850589072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188473 (A188434 (n + 1) + (n : ℤ)).toNat

end

end A188026.P1301018675850589072

namespace A188026

/-- `A188473(A188434(n+1)+n)` -/
def P1301018675850589072.Spec : Prop :=
  ∀ n, P1301018675850589072.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P5160687979823126848

`A004937(A188012(n+1))`
-/

namespace A188026.P5160687979823126848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 (A188012 (n + 1)).toNat

end

end A188026.P5160687979823126848

namespace A188026

/-- `A004937(A188012(n+1))` -/
def P5160687979823126848.Spec : Prop :=
  ∀ n, P5160687979823126848.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P506698014204413280

`A026274(A026274(A026351(n)+n))`
-/

namespace A188026.P506698014204413280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026274 (A026274 (A026351 n + (n : ℤ)).toNat).toNat

end

end A188026.P506698014204413280

namespace A188026

/-- `A026274(A026274(A026351(n)+n))` -/
def P506698014204413280.Spec : Prop :=
  ∀ n, P506698014204413280.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P17914513803067039181

`A188028(A188012(n+1)+n+1)`
-/

namespace A188026.P17914513803067039181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (A188012 (n + 1) + (n + 1 : ℤ)).toNat

end

end A188026.P17914513803067039181

namespace A188026

/-- `A188028(A188012(n+1)+n+1)` -/
def P17914513803067039181.Spec : Prop :=
  ∀ n, P17914513803067039181.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P16354061780333063645

`filter[A188028(3*n+1), A123740(#)]`
-/

namespace A188026.P16354061780333063645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123740 (f1 j).toNat = 1) n)

end

end A188026.P16354061780333063645

namespace A188026

/-- `filter[A188028(3*n+1), A123740(#)]` -/
def P16354061780333063645.Spec : Prop :=
  ∀ n, P16354061780333063645.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P14894270326075636837

`A000201(A188471(n+1))`
-/

namespace A188026.P14894270326075636837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A188471 (n + 1)).toNat

end

end A188026.P14894270326075636837

namespace A188026

/-- `A000201(A188471(n+1))` -/
def P14894270326075636837.Spec : Prop :=
  ∀ n, P14894270326075636837.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P14487347538194524348

`A026355(A001950(A001950(A026351(n))))`
-/

namespace A188026.P14487347538194524348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026355 (A001950 (A001950 (A026351 n).toNat).toNat).toNat

end

end A188026.P14487347538194524348

namespace A188026

/-- `A026355(A001950(A001950(A026351(n))))` -/
def P14487347538194524348.Spec : Prop :=
  ∀ n, P14487347538194524348.a n = A188026 (n + 1)

end A188026

/-! ## A188026.P5123006038128381562

`A188435(2*A188012(n+1))`
-/

namespace A188026.P5123006038128381562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (2 * A188012 (n + 1)).toNat

end

end A188026.P5123006038128381562

namespace A188026

/-- `A188435(2*A188012(n+1))` -/
def P5123006038128381562.Spec : Prop :=
  ∀ n, P5123006038128381562.a n = A188026 (n + 1)

end A188026

/-!
# A188027: [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=9, [ ]=floor.

The programs for A188027, the canonical program `A188027.P12091893950310938703` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188027 has offset 1).

The definition of A188027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188027.P12091893950310938703

`Δ[fp[A188029(n+1)]]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188027

/-- `Δ[fp[A188029(n+1)]]` -/
def P12091893950310938703.Spec : Prop :=
  ∀ n, P12091893950310938703.a n = A188027 (n + 1)

theorem P12091893950310938703.correct : P12091893950310938703.Spec := by
  intro n
  simp only [A188027, Nat.add_sub_cancel]

end A188027

/-! ## A188027.P18208851304370995392

`char[A188029(1+n)-1]`
-/

namespace A188027.P18208851304370995392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188029 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188027.P18208851304370995392

namespace A188027

/-- `char[A188029(1+n)-1]` -/
def P18208851304370995392.Spec : Prop :=
  ∀ n, (P18208851304370995392.a n : ℤ) = A188027 (n + 1)

end A188027

/-! ## A188027.P7978116476892176394

`char[A004956(n+1)-A188470(n+1)]`
-/

namespace A188027.P7978116476892176394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1) - A188470 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188027.P7978116476892176394

namespace A188027

/-- `char[A004956(n+1)-A188470(n+1)]` -/
def P7978116476892176394.Spec : Prop :=
  ∀ n, (P7978116476892176394.a n : ℤ) = A188027 (n + 1)

end A188027

/-! ## A188027.P7637397292832242513

`or(A188034(n+1), A188034(n+4))`
-/

namespace A188027.P7637397292832242513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A188034 (n + 1)) (A188034 (n + 4))

end

end A188027.P7637397292832242513

namespace A188027

/-- `or(A188034(n+1), A188034(n+4))` -/
def P7637397292832242513.Spec : Prop :=
  ∀ n, P7637397292832242513.a n = A188027 (n + 1)

end A188027

/-! ## A188027.P5520108824241494430

`A188014(A050411(2+n))`
-/

namespace A188027.P5520108824241494430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (A050411 (2 + n)).toNat

end

end A188027.P5520108824241494430

namespace A188027

/-- `A188014(A050411(2+n))` -/
def P5520108824241494430.Spec : Prop :=
  ∀ n, P5520108824241494430.a n = A188027 (n + 1)

end A188027

/-! ## A188027.P18171250190051178826

`A096270(n)*A188034(A022417(n))`
-/

namespace A188027.P18171250190051178826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n * A188034 (A022417 n).toNat

end

end A188027.P18171250190051178826

namespace A188027

/-- `A096270(n)*A188034(A022417(n))` -/
def P18171250190051178826.Spec : Prop :=
  ∀ n, P18171250190051178826.a n = A188027 (n + 1)

end A188027

/-! ## A188027.P9222850101062104555

`A334413(5*A189378(n+1))`
-/

namespace A188027.P9222850101062104555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334413 (5 * A189378 (n + 1)).toNat

end

end A188027.P9222850101062104555

namespace A188027

/-- `A334413(5*A189378(n+1))` -/
def P9222850101062104555.Spec : Prop :=
  ∀ n, P9222850101062104555.a n = A188027 (n + 1)

end A188027

/-! ## A188027.P2180469302741053936

`A003849(A283234(A075318(A075318(n+1))))`
-/

namespace A188027.P2180469302741053936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (A283234 (A075318 (A075318 (n + 1)).toNat).toNat).toNat

end

end A188027.P2180469302741053936

namespace A188027

/-- `A003849(A283234(A075318(A075318(n+1))))` -/
def P2180469302741053936.Spec : Prop :=
  ∀ n, P2180469302741053936.a n = A188027 (n + 1)

end A188027

/-! ## A188027.P16449816287022922197

`A189479(A126892(n+1))`
-/

namespace A188027.P16449816287022922197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189479 (A126892 (n + 1)).toNat

end

end A188027.P16449816287022922197

namespace A188027

/-- `A189479(A126892(n+1))` -/
def P16449816287022922197.Spec : Prop :=
  ∀ n, P16449816287022922197.a n = A188027 (n + 1)

end A188027

/-!
# A188028: Positions of 0 in A188027; complement of A188029.

The programs for A188028, the canonical program `A188028.P12951466234224238439` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188028 has offset 1).

The definition of A188028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7082 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188028.P12951466234224238439

`record[floor(ϕ*(n+1))/A003986(A083368(n+2))]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A188028

/-- `record[floor(ϕ*(n+1))/A003986(A083368(n+2))]` -/
def P12951466234224238439.Spec : Prop :=
  ∀ n, P12951466234224238439.a n = (A188028 (n + 1) : ℚ)

end A188028

/-! ## A188028.P6220027557273866302

`eq[0, A188027(n+1)*n]+1`
-/

namespace A188028.P6220027557273866302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188027 (n + 1) * (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A188028.P6220027557273866302

namespace A188028

/-- `eq[0, A188027(n+1)*n]+1` -/
def P6220027557273866302.Spec : Prop :=
  ∀ n, (P6220027557273866302.a n : ℤ) = A188028 (n + 1)

end A188028

/-! ## A188028.P3393202653250252723

`record[n+1-A001068(n*A188027(n+1))]`
-/

namespace A188028.P3393202653250252723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A001068 ((n : ℤ) * A188027 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P3393202653250252723

namespace A188028

/-- `record[n+1-A001068(n*A188027(n+1))]` -/
def P3393202653250252723.Spec : Prop :=
  ∀ n, P3393202653250252723.a n = A188028 (n + 1)

end A188028

/-! ## A188028.P11546061933961771695

`record[n+1-A052938(n)*A188027(n+1)]`
-/

namespace A188028.P11546061933961771695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A052938 n * A188027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P11546061933961771695

namespace A188028

/-- `record[n+1-A052938(n)*A188027(n+1)]` -/
def P11546061933961771695.Spec : Prop :=
  ∀ n, P11546061933961771695.a n = A188028 (n + 1)

end A188028

/-! ## A188028.P2664274434726764789

`record[n+1-A071270(n*A188027(n+1))]`
-/

namespace A188028.P2664274434726764789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A071270 ((n : ℤ) * A188027 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P2664274434726764789

namespace A188028

/-- `record[n+1-A071270(n*A188027(n+1))]` -/
def P2664274434726764789.Spec : Prop :=
  ∀ n, P2664274434726764789.a n = A188028 (n + 1)

end A188028

/-! ## A188028.P7069836670888554415

`record[(n+1)/A052938(n*A188027(n+1))]`
-/

namespace A188028.P7069836670888554415
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A052938 ((n : ℤ) * A188027 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P7069836670888554415

namespace A188028

/-- `record[(n+1)/A052938(n*A188027(n+1))]` -/
def P7069836670888554415.Spec : Prop :=
  ∀ n, P7069836670888554415.a n = (A188028 (n + 1) : ℚ)

end A188028

/-! ## A188028.P10851548757367002516

`eq[A187950(A026351(n)), A188034(n+3)]`
-/

namespace A188028.P10851548757367002516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187950 (A026351 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188028.P10851548757367002516

namespace A188028

/-- `eq[A187950(A026351(n)), A188034(n+3)]` -/
def P10851548757367002516.Spec : Prop :=
  ∀ n, (P10851548757367002516.a n : ℤ) = A188028 (n + 1)

end A188028

/-! ## A188028.P17248072722563248503

`record[A003602(A188027(n+1)+A005408(n))]`
-/

namespace A188028.P17248072722563248503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A188027 (n + 1) + A005408 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P17248072722563248503

namespace A188028

/-- `record[A003602(A188027(n+1)+A005408(n))]` -/
def P17248072722563248503.Spec : Prop :=
  ∀ n, P17248072722563248503.a n = A188028 (n + 1)

end A188028

/-! ## A188028.P15986957310761181750

`record[A028242(A005843(n)-A188027(n+1))]`
-/

namespace A188028.P15986957310761181750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A005843 n - A188027 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188028.P15986957310761181750

namespace A188028

/-- `record[A028242(A005843(n)-A188027(n+1))]` -/
def P15986957310761181750.Spec : Prop :=
  ∀ n, P15986957310761181750.a n = A188028 (n + 1)

end A188028

/-!
# A188029: Positions of 1 in A188027; complement of A188028.

The programs for A188029, the canonical program `A188029.P9852327037226438625` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188029 has offset 1).

The definition of A188029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188029.P9852327037226438625

`∪[A188025(n+1)+2, A188025(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188029

/-- `∪[A188025(n+1)+2, A188025(n+1)]` -/
def P9852327037226438625.Spec : Prop :=
  ∀ n, (P9852327037226438625.a n : ℤ) = A188029 (n + 1)

theorem P9852327037226438625.correct : P9852327037226438625.Spec := by
  intro n
  simp only [A188029, Nat.add_sub_cancel]

end A188029

/-! ## A188029.P17703532146577960388

`A026351(eq[1, A188470(n+1)]+1)`
-/

namespace A188029.P17703532146577960388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188470 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A188029.P17703532146577960388

namespace A188029

/-- `A026351(eq[1, A188470(n+1)]+1)` -/
def P17703532146577960388.Spec : Prop :=
  ∀ n, P17703532146577960388.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P3546649449213796907

`record[A004956(n+1)*A188470(n+1)]`
-/

namespace A188029.P3546649449213796907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1) * A188470 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188029.P3546649449213796907

namespace A188029

/-- `record[A004956(n+1)*A188470(n+1)]` -/
def P3546649449213796907.Spec : Prop :=
  ∀ n, P3546649449213796907.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P11521828719557395680

`record[A026351(n+1)*A188470(n+1)]`
-/

namespace A188029.P11521828719557395680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (n + 1) * A188470 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188029.P11521828719557395680

namespace A188029

/-- `record[A026351(n+1)*A188470(n+1)]` -/
def P11521828719557395680.Spec : Prop :=
  ∀ n, P11521828719557395680.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P1744975391146898343

`record[(n+2)*A188027(n+2)]`
-/

namespace A188029.P1744975391146898343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A188027 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188029.P1744975391146898343

namespace A188029

/-- `record[(n+2)*A188027(n+2)]` -/
def P1744975391146898343.Spec : Prop :=
  ∀ n, P1744975391146898343.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P4738549363906359572

`filter[A026351(n), A188027(#)]`
-/

namespace A188029.P4738549363906359572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P4738549363906359572

namespace A188029

/-- `filter[A026351(n), A188027(#)]` -/
def P4738549363906359572.Spec : Prop :=
  ∀ n, P4738549363906359572.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P2408203382740704119

`filter[A344180(n), A188027(#)]`
-/

namespace A188029.P2408203382740704119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P2408203382740704119

namespace A188029

/-- `filter[A344180(n), A188027(#)]` -/
def P2408203382740704119.Spec : Prop :=
  ∀ n, P2408203382740704119.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P18384314341177365469

`filter[A003233(n+1), A188027(#)]`
-/

namespace A188029.P18384314341177365469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P18384314341177365469

namespace A188029

/-- `filter[A003233(n+1), A188027(#)]` -/
def P18384314341177365469.Spec : Prop :=
  ∀ n, P18384314341177365469.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P13725179261103238462

`filter[A004956(n+1), A188027(#)]`
-/

namespace A188029.P13725179261103238462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P13725179261103238462

namespace A188029

/-- `filter[A004956(n+1), A188027(#)]` -/
def P13725179261103238462.Spec : Prop :=
  ∀ n, P13725179261103238462.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P5034072165620473066

`filter[A092942(n+1), A188027(#)]`
-/

namespace A188029.P5034072165620473066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P5034072165620473066

namespace A188029

/-- `filter[A092942(n+1), A188027(#)]` -/
def P5034072165620473066.Spec : Prop :=
  ∀ n, P5034072165620473066.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P9961621895607221005

`filter[A054089(n+1), A188027(#)]`
-/

namespace A188029.P9961621895607221005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P9961621895607221005

namespace A188029

/-- `filter[A054089(n+1), A188027(#)]` -/
def P9961621895607221005.Spec : Prop :=
  ∀ n, P9961621895607221005.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P18036224963258710198

`filter[A282738(n), A188027(#)]`
-/

namespace A188029.P18036224963258710198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P18036224963258710198

namespace A188029

/-- `filter[A282738(n), A188027(#)]` -/
def P18036224963258710198.Spec : Prop :=
  ∀ n, P18036224963258710198.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P16540874918110588302

`filter[A152271(n), A188027(#)]`
-/

namespace A188029.P16540874918110588302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P16540874918110588302

namespace A188029

/-- `filter[A152271(n), A188027(#)]` -/
def P16540874918110588302.Spec : Prop :=
  ∀ n, P16540874918110588302.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P6093516674361093862

`filter[A158416(n), A188027(#)]`
-/

namespace A188029.P6093516674361093862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P6093516674361093862

namespace A188029

/-- `filter[A158416(n), A188027(#)]` -/
def P6093516674361093862.Spec : Prop :=
  ∀ n, P6093516674361093862.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P1113696774722062717

`eq[1, A188027(A008619(A004273(n)))]`
-/

namespace A188029.P1113696774722062717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188027 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188029.P1113696774722062717

namespace A188029

/-- `eq[1, A188027(A008619(A004273(n)))]` -/
def P1113696774722062717.Spec : Prop :=
  ∀ n, (P1113696774722062717.a n : ℤ) = A188029 (n + 1)

end A188029

/-! ## A188029.P17028630709987091815

`A008619(record[A188470(n+1)*A283233(n+1)])`
-/

namespace A188029.P17028630709987091815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188470 (n + 1) * A283233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A188029.P17028630709987091815

namespace A188029

/-- `A008619(record[A188470(n+1)*A283233(n+1)])` -/
def P17028630709987091815.Spec : Prop :=
  ∀ n, P17028630709987091815.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P7146079990743817432

`A028242(record[A188470(n+1)*A283233(n+1)])`
-/

namespace A188029.P7146079990743817432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188470 (n + 1) * A283233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A188029.P7146079990743817432

namespace A188029

/-- `A028242(record[A188470(n+1)*A283233(n+1)])` -/
def P7146079990743817432.Spec : Prop :=
  ∀ n, P7146079990743817432.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P3911282388747588866

`A052938(record[A188470(n+1)*A283233(n+1)])`
-/

namespace A188029.P3911282388747588866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188470 (n + 1) * A283233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A188029.P3911282388747588866

namespace A188029

/-- `A052938(record[A188470(n+1)*A283233(n+1)])` -/
def P3911282388747588866.Spec : Prop :=
  ∀ n, P3911282388747588866.a n = A188029 (n + 1)

end A188029

/-! ## A188029.P4849214789519848393

`filter[A019444(n+1), A188027(#)]`
-/

namespace A188029.P4849214789519848393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188027 (f1 j).toNat = 1) n)

end

end A188029.P4849214789519848393

namespace A188029

/-- `filter[A019444(n+1), A188027(#)]` -/
def P4849214789519848393.Spec : Prop :=
  ∀ n, P4849214789519848393.a n = A188029 (n + 1)

end A188029

/-!
# A188030: Positions of 1 in the zero-one sequence given by [nr]-[nr-10r]-[10r], where r=(1+sqrt(5))/2, [ ]=floor, n>=1.

The programs for A188030, the canonical program `A188030.P265076706034375144` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188030 has offset 1).

The definition of A188030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188030.P12580867859968235169

`ceil(ϕ*A188473(n+1))`
-/

namespace A188030.P12580867859968235169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio * (A188473 (n + 1) : ℝ)⌉

end

end A188030.P12580867859968235169

namespace A188030

/-- `ceil(ϕ*A188473(n+1))` -/
def P12580867859968235169.Spec : Prop :=
  ∀ n, P12580867859968235169.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P707563096422643312

`A188473(n+1)+A188016(n+1)`
-/

namespace A188030.P707563096422643312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188473 (n + 1) + A188016 (n + 1)

end

end A188030.P707563096422643312

namespace A188030

/-- `A188473(n+1)+A188016(n+1)` -/
def P707563096422643312.Spec : Prop :=
  ∀ n, P707563096422643312.a n = A188030 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P707563096422643312.correct : P707563096422643312.Spec := by
  intro n
  simp only [A188030, Nat.add_sub_cancel, A188030.P707563096422643312.a, A188030.P265076706034375144.a, A188016, A188016.P8834039496715161497.a, A188435, A188435.P2824334305626450135.a, A188473, A188473.P2410951327315252382.a, A110654, A110654.P360289776162656549.a, A363057, A363057.P493503618799946074.a, A001468, A001468.P12360075344960480253.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188030

/-! ## A188030.P265076706034375144

`A188435(n+1)+2*A188016(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188030

/-- `A188435(n+1)+2*A188016(n+1)` -/
def P265076706034375144.Spec : Prop :=
  ∀ n, P265076706034375144.a n = A188030 (n + 1)

theorem P265076706034375144.correct : P265076706034375144.Spec := by
  intro n
  simp only [A188030, Nat.add_sub_cancel]

end A188030

/-! ## A188030.P3168582132226616527

`2*A188473(n+1)-A188435(n+1)`
-/

namespace A188030.P3168582132226616527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188473 (n + 1) - A188435 (n + 1)

end

end A188030.P3168582132226616527

namespace A188030

/-- `2*A188473(n+1)-A188435(n+1)` -/
def P3168582132226616527.Spec : Prop :=
  ∀ n, P3168582132226616527.a n = A188030 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3168582132226616527.correct : P3168582132226616527.Spec := by
  intro n
  simp only [A188030, Nat.add_sub_cancel, A188030.P3168582132226616527.a, A188030.P265076706034375144.a, A188016, A188016.P8834039496715161497.a, A188435, A188435.P2824334305626450135.a, A188473, A188473.P2410951327315252382.a, A110654, A110654.P360289776162656549.a, A363057, A363057.P493503618799946074.a, A001468, A001468.P12360075344960480253.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188030

/-! ## A188030.P16548811170442882531

`A101868(A188435(n+1))`
-/

namespace A188030.P16548811170442882531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101868 (A188435 (n + 1)).toNat

end

end A188030.P16548811170442882531

namespace A188030

/-- `A101868(A188435(n+1))` -/
def P16548811170442882531.Spec : Prop :=
  ∀ n, P16548811170442882531.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P2157079421781752975

`A188434(ceil(∑[ϕ^(n%2)])+1)`
-/

namespace A188030.P2157079421781752975
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188434 (⌈∑ j ∈ Finset.range (n + 1), f1 j⌉ + 1).toNat

end

end A188030.P2157079421781752975

namespace A188030

/-- `A188434(ceil(∑[ϕ^(n%2)])+1)` -/
def P2157079421781752975.Spec : Prop :=
  ∀ n, P2157079421781752975.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P16611598165980379254

`A001950(A188016(n+1))`
-/

namespace A188030.P16611598165980379254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A188016 (n + 1)).toNat

end

end A188030.P16611598165980379254

namespace A188030

/-- `A001950(A188016(n+1))` -/
def P16611598165980379254.Spec : Prop :=
  ∀ n, P16611598165980379254.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P8003522782094991620

`A004937(∩[A188019(n+1)-2, A188019(n+1)])`
-/

namespace A188030.P8003522782094991620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188019 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004937 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A188030.P8003522782094991620

namespace A188030

/-- `A004937(∩[A188019(n+1)-2, A188019(n+1)])` -/
def P8003522782094991620.Spec : Prop :=
  ∀ n, P8003522782094991620.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P10048908953093634738

`∩[A188036(n+1)-2, A188036(n+1)]`
-/

namespace A188030.P10048908953093634738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188036 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188036 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188030.P10048908953093634738

namespace A188030

/-- `∩[A188036(n+1)-2, A188036(n+1)]` -/
def P10048908953093634738.Spec : Prop :=
  ∀ n, (P10048908953093634738.a n : ℤ) = A188030 (n + 1)

end A188030

/-! ## A188030.P16156074598443256124

`A188016(2*A188435(n+1))`
-/

namespace A188030.P16156074598443256124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188016 (2 * A188435 (n + 1)).toNat

end

end A188030.P16156074598443256124

namespace A188030

/-- `A188016(2*A188435(n+1))` -/
def P16156074598443256124.Spec : Prop :=
  ∀ n, P16156074598443256124.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P6674375463776671308

`∩[A188029(n+1)+1, A188029(n+1)]`
-/

namespace A188030.P6674375463776671308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188029 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188030.P6674375463776671308

namespace A188030

/-- `∩[A188029(n+1)+1, A188029(n+1)]` -/
def P6674375463776671308.Spec : Prop :=
  ∀ n, (P6674375463776671308.a n : ℤ) = A188030 (n + 1)

end A188030

/-! ## A188030.P13175316096176851057

`A002251(A188473(n+1))`
-/

namespace A188030.P13175316096176851057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002251 (A188473 (n + 1)).toNat

end

end A188030.P13175316096176851057

namespace A188030

/-- `A002251(A188473(n+1))` -/
def P13175316096176851057.Spec : Prop :=
  ∀ n, P13175316096176851057.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P428725370302437938

`A022342(A188473(n+1)+1)`
-/

namespace A188030.P428725370302437938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (A188473 (n + 1) + 1).toNat

end

end A188030.P428725370302437938

namespace A188030

/-- `A022342(A188473(n+1)+1)` -/
def P428725370302437938.Spec : Prop :=
  ∀ n, P428725370302437938.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P15628958450957389267

`A007067(∩[A188469(n+1)+2, A188469(n+1)])`
-/

namespace A188030.P15628958450957389267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188469 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188469 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007067 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A188030.P15628958450957389267

namespace A188030

/-- `A007067(∩[A188469(n+1)+2, A188469(n+1)])` -/
def P15628958450957389267.Spec : Prop :=
  ∀ n, P15628958450957389267.a n = A188030 (n + 1)

end A188030

/-! ## A188030.P12584716545991964788

`lt[1, A094570(A083368(n+2))]`
-/

namespace A188030.P12584716545991964788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094570 (A083368 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A188030.P12584716545991964788

namespace A188030

/-- `lt[1, A094570(A083368(n+2))]` -/
def P12584716545991964788.Spec : Prop :=
  ∀ n, (P12584716545991964788.a n : ℤ) = A188030 (n + 1)

end A188030

/-! ## A188030.P16797678220986226872

`eq[1, A188432(A188031(n+1)+n)]`
-/

namespace A188030.P16797678220986226872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188432 (A188031 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188030.P16797678220986226872

namespace A188030

/-- `eq[1, A188432(A188031(n+1)+n)]` -/
def P16797678220986226872.Spec : Prop :=
  ∀ n, (P16797678220986226872.a n : ℤ) = A188030 (n + 1)

end A188030

/-! ## A188030.P9959612498506161070

`eq[1, A191269(A188031(n+1)+n)]`
-/

namespace A188030.P9959612498506161070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191269 (A188031 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188030.P9959612498506161070

namespace A188030

/-- `eq[1, A191269(A188031(n+1)+n)]` -/
def P9959612498506161070.Spec : Prop :=
  ∀ n, (P9959612498506161070.a n : ℤ) = A188030 (n + 1)

end A188030

/-! ## A188030.P14171913035074506043

`eq[A188031(n+1), A392841(n+1)]`
-/

namespace A188030.P14171913035074506043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188031 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392841 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188030.P14171913035074506043

namespace A188030

/-- `eq[A188031(n+1), A392841(n+1)]` -/
def P14171913035074506043.Spec : Prop :=
  ∀ n, (P14171913035074506043.a n : ℤ) = A188030 (n + 1)

end A188030

/-!
# A188031: [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=11, [ ]=floor.

The programs for A188031, the canonical program `A188031.P16630675808967736686` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188031 has offset 1).

The definition of A188031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188031.P16630675808967736686

`Δ[fp[A188033(n+1)]]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A188031

/-- `Δ[fp[A188033(n+1)]]` -/
def P16630675808967736686.Spec : Prop :=
  ∀ n, P16630675808967736686.a n = A188031 (n + 1)

theorem P16630675808967736686.correct : P16630675808967736686.Spec := by
  intro n
  simp only [A188031, Nat.add_sub_cancel]

end A188031

/-! ## A188031.P6344241165025277941

`char[A188033(1+n)-1]`
-/

namespace A188031.P6344241165025277941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188033 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188031.P6344241165025277941

namespace A188031

/-- `char[A188033(1+n)-1]` -/
def P6344241165025277941.Spec : Prop :=
  ∀ n, (P6344241165025277941.a n : ℤ) = A188031 (n + 1)

end A188031

/-! ## A188031.P1297767652216578924

`A188034(A120613(n+2)+1)`
-/

namespace A188031.P1297767652216578924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A120613 (n + 2) + 1).toNat

end

end A188031.P1297767652216578924

namespace A188031

/-- `A188034(A120613(n+2)+1)` -/
def P1297767652216578924.Spec : Prop :=
  ∀ n, P1297767652216578924.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P13274738975112024877

`A096270(A188034(2+n)+n)`
-/

namespace A188031.P13274738975112024877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 (A188034 (2 + n) + (n : ℤ)).toNat

end

end A188031.P13274738975112024877

namespace A188031

/-- `A096270(A188034(2+n)+n)` -/
def P13274738975112024877.Spec : Prop :=
  ∀ n, P13274738975112024877.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P11805586283595609267

`A114986(A188034(n+2)+n)`
-/

namespace A188031.P11805586283595609267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 (A188034 (n + 2) + (n : ℤ)).toNat

end

end A188031.P11805586283595609267

namespace A188031

/-- `A114986(A188034(n+2)+n)` -/
def P11805586283595609267.Spec : Prop :=
  ∀ n, P11805586283595609267.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P2563682062282095352

`max(A188034(n+1), A188034(n+2))`
-/

namespace A188031.P2563682062282095352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A188034 (n + 1)) (A188034 (n + 2))

end

end A188031.P2563682062282095352

namespace A188031

/-- `max(A188034(n+1), A188034(n+2))` -/
def P2563682062282095352.Spec : Prop :=
  ∀ n, P2563682062282095352.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P1544517679493545765

`A188034(A022414(n+1))`
-/

namespace A188031.P1544517679493545765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A022414 (n + 1)).toNat

end

end A188031.P1544517679493545765

namespace A188031

/-- `A188034(A022414(n+1))` -/
def P1544517679493545765.Spec : Prop :=
  ∀ n, P1544517679493545765.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P7215166425786883768

`A188017(A101741(n+1))`
-/

namespace A188031.P7215166425786883768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188017 (A101741 (n + 1)).toNat

end

end A188031.P7215166425786883768

namespace A188031

/-- `A188017(A101741(n+1))` -/
def P7215166425786883768.Spec : Prop :=
  ∀ n, P7215166425786883768.a n = A188031 (n + 1)

end A188031

/-! ## A188031.P15833470070085072805

`A005614(A101863(n+1))`
-/

namespace A188031.P15833470070085072805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (A101863 (n + 1)).toNat

end

end A188031.P15833470070085072805

namespace A188031

/-- `A005614(A101863(n+1))` -/
def P15833470070085072805.Spec : Prop :=
  ∀ n, P15833470070085072805.a n = A188031 (n + 1)

end A188031

/-!
# A188032: Positions of 0 in A188031; complement of A188033.

The programs for A188032, the canonical program `A188032.P4612642274168787894` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188032 has offset 1).

The definition of A188032 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188032.P4612642274168787894

`ceil(ϕ²*A188015(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A188032

/-- `ceil(ϕ²*A188015(n+1))` -/
def P4612642274168787894.Spec : Prop :=
  ∀ n, P4612642274168787894.a n = A188032 (n + 1)

theorem P4612642274168787894.correct : P4612642274168787894.Spec := by
  intro n
  simp only [A188032, Nat.add_sub_cancel]

end A188032

/-! ## A188032.P1646066784722984288

`A003623(A188437(n+1))`
-/

namespace A188032.P1646066784722984288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (A188437 (n + 1)).toNat

end

end A188032.P1646066784722984288

namespace A188032

/-- `A003623(A188437(n+1))` -/
def P1646066784722984288.Spec : Prop :=
  ∀ n, P1646066784722984288.a n = A188032 (n + 1)

end A188032

/-! ## A188032.P7059465780949651738

`A004957(A188015(n+1))`
-/

namespace A188032.P7059465780949651738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004957 (A188015 (n + 1)).toNat

end

end A188032.P7059465780949651738

namespace A188032

/-- `A004957(A188015(n+1))` -/
def P7059465780949651738.Spec : Prop :=
  ∀ n, P7059465780949651738.a n = A188032 (n + 1)

end A188032

/-! ## A188032.P15880816061155496199

`A026352(∪[A026356(n+1)+2, A026352(n)])`
-/

namespace A188032.P15880816061155496199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026356 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026352 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A188032.P15880816061155496199

namespace A188032

/-- `A026352(∪[A026356(n+1)+2, A026352(n)])` -/
def P15880816061155496199.Spec : Prop :=
  ∀ n, P15880816061155496199.a n = A188032 (n + 1)

end A188032

/-! ## A188032.P13729719444542840300

`∩[A188028(n+1)+2, A188028(n+1)]`
-/

namespace A188032.P13729719444542840300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188032.P13729719444542840300

namespace A188032

/-- `∩[A188028(n+1)+2, A188028(n+1)]` -/
def P13729719444542840300.Spec : Prop :=
  ∀ n, (P13729719444542840300.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P5616745702478859577

`A188035(A188015(n+1)+n+1)`
-/

namespace A188032.P5616745702478859577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188035 (A188015 (n + 1) + (n + 1 : ℤ)).toNat

end

end A188032.P5616745702478859577

namespace A188032

/-- `A188035(A188015(n+1)+n+1)` -/
def P5616745702478859577.Spec : Prop :=
  ∀ n, P5616745702478859577.a n = A188032 (n + 1)

end A188032

/-! ## A188032.P6366923404940238383

`∩[A188035(n+1)-1, A188035(n+1)]`
-/

namespace A188032.P6366923404940238383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188035 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188032.P6366923404940238383

namespace A188032

/-- `∩[A188035(n+1)-1, A188035(n+1)]` -/
def P6366923404940238383.Spec : Prop :=
  ∀ n, (P6366923404940238383.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P16013399253676427367

`A188435(2*A188015(n+1))`
-/

namespace A188032.P16013399253676427367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (2 * A188015 (n + 1)).toNat

end

end A188032.P16013399253676427367

namespace A188032

/-- `A188435(2*A188015(n+1))` -/
def P16013399253676427367.Spec : Prop :=
  ∀ n, P16013399253676427367.a n = A188032 (n + 1)

end A188032

/-! ## A188032.P16076266162590216144

`comp[A188033(n+1)-1]+1`
-/

namespace A188032.P16076266162590216144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188033 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188032.P16076266162590216144

namespace A188032

/-- `comp[A188033(n+1)-1]+1` -/
def P16076266162590216144.Spec : Prop :=
  ∀ n, (P16076266162590216144.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P12111006327830102646

`eq[1, A131730(A356749(n))]`
-/

namespace A188032.P12111006327830102646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131730 (A356749 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188032.P12111006327830102646

namespace A188032

/-- `eq[1, A131730(A356749(n))]` -/
def P12111006327830102646.Spec : Prop :=
  ∀ n, (P12111006327830102646.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P11147688385230762315

`eq[2, A083381(A083368(n+1))]`
-/

namespace A188032.P11147688385230762315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083381 (A083368 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188032.P11147688385230762315

namespace A188032

/-- `eq[2, A083381(A083368(n+1))]` -/
def P11147688385230762315.Spec : Prop :=
  ∀ n, (P11147688385230762315.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P17877982937070909840

`lt[char[A188033(n+1)], A096270(n)]`
-/

namespace A188032.P17877982937070909840
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188033 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A188032.P17877982937070909840

namespace A188032

/-- `lt[char[A188033(n+1)], A096270(n)]` -/
def P17877982937070909840.Spec : Prop :=
  ∀ n, (P17877982937070909840.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P16072143851286069290

`eq[A188034(n+1), A392842(n+1)]`
-/

namespace A188032.P16072143851286069290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392842 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188032.P16072143851286069290

namespace A188032

/-- `eq[A188034(n+1), A392842(n+1)]` -/
def P16072143851286069290.Spec : Prop :=
  ∀ n, (P16072143851286069290.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P16057107727499172111

`lt[A094570(A083368(n+1)²), A083368(n+1)]`
-/

namespace A188032.P16057107727499172111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094570 (A083368 (n + 1) ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083368 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188032.P16057107727499172111

namespace A188032

/-- `lt[A094570(A083368(n+1)²), A083368(n+1)]` -/
def P16057107727499172111.Spec : Prop :=
  ∀ n, (P16057107727499172111.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P7058007751071726285

`eq[A114986(A002251(n)), A188034(n+1)]`
-/

namespace A188032.P7058007751071726285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 (A002251 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188032.P7058007751071726285

namespace A188032

/-- `eq[A114986(A002251(n)), A188034(n+1)]` -/
def P7058007751071726285.Spec : Prop :=
  ∀ n, (P7058007751071726285.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P8435779578872664804

`eq[A114986(A022342(n+1)), A188034(n+1)]`
-/

namespace A188032.P8435779578872664804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114986 (A022342 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188032.P8435779578872664804

namespace A188032

/-- `eq[A114986(A022342(n+1)), A188034(n+1)]` -/
def P8435779578872664804.Spec : Prop :=
  ∀ n, (P8435779578872664804.a n : ℤ) = A188032 (n + 1)

end A188032

/-! ## A188032.P8171140332786590944

`eq[A188034(n+1), A188034(A026351(n)+1)]`
-/

namespace A188032.P8171140332786590944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A026351 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188032.P8171140332786590944

namespace A188032

/-- `eq[A188034(n+1), A188034(A026351(n)+1)]` -/
def P8171140332786590944.Spec : Prop :=
  ∀ n, (P8171140332786590944.a n : ℤ) = A188032 (n + 1)

end A188032

/-!
# A188033: Positions of 1 in A188031; complement of A188032.

The programs for A188033, the canonical program `A188033.P10533942783404073744` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188033 has offset 1).

The definition of A188033 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188033.P10533942783404073744

`∪[A188036(n+1)-1, A188036(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A188033

/-- `∪[A188036(n+1)-1, A188036(n+1)]` -/
def P10533942783404073744.Spec : Prop :=
  ∀ n, (P10533942783404073744.a n : ℤ) = A188033 (n + 1)

theorem P10533942783404073744.correct : P10533942783404073744.Spec := by
  intro n
  simp only [A188033, Nat.add_sub_cancel]

end A188033

/-! ## A188033.P14794319632245554762

`record[(1+n)*A188031(n+1)]`
-/

namespace A188033.P14794319632245554762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A188031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188033.P14794319632245554762

namespace A188033

/-- `record[(1+n)*A188031(n+1)]` -/
def P14794319632245554762.Spec : Prop :=
  ∀ n, P14794319632245554762.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P6476662442927222703

`filter[A187947(1+n), A188031(#)]`
-/

namespace A188033.P6476662442927222703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187947 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188031 (f1 j).toNat = 1) n)

end

end A188033.P6476662442927222703

namespace A188033

/-- `filter[A187947(1+n), A188031(#)]` -/
def P6476662442927222703.Spec : Prop :=
  ∀ n, P6476662442927222703.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P15931013031281253105

`filter[A188013(n+1), A188031(#)]`
-/

namespace A188033.P15931013031281253105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188013 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188031 (f1 j).toNat = 1) n)

end

end A188033.P15931013031281253105

namespace A188033

/-- `filter[A188013(n+1), A188031(#)]` -/
def P15931013031281253105.Spec : Prop :=
  ∀ n, P15931013031281253105.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P14523805730543403284

`filter[A188437(n+1), A188031(#)]`
-/

namespace A188033.P14523805730543403284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188031 (f1 j).toNat = 1) n)

end

end A188033.P14523805730543403284

namespace A188033

/-- `filter[A188437(n+1), A188031(#)]` -/
def P14523805730543403284.Spec : Prop :=
  ∀ n, P14523805730543403284.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P13097413688519204993

`filter[A242094(n+1), A188031(#)]`
-/

namespace A188033.P13097413688519204993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188031 (f1 j).toNat = 1) n)

end

end A188033.P13097413688519204993

namespace A188033

/-- `filter[A242094(n+1), A188031(#)]` -/
def P13097413688519204993.Spec : Prop :=
  ∀ n, P13097413688519204993.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P16108608863465900809

`eq[1, A188034(A114986(n)+n)]`
-/

namespace A188033.P16108608863465900809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A114986 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188033.P16108608863465900809

namespace A188033

/-- `eq[1, A188034(A114986(n)+n)]` -/
def P16108608863465900809.Spec : Prop :=
  ∀ n, (P16108608863465900809.a n : ℤ) = A188033 (n + 1)

end A188033

/-! ## A188033.P6231389607612512322

`record[(A188031(n+1)+n)%A014193(n+1)]`
-/

namespace A188033.P6231389607612512322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188031 (n + 1) + (n : ℤ)) (A014193 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188033.P6231389607612512322

namespace A188033

/-- `record[(A188031(n+1)+n)%A014193(n+1)]` -/
def P6231389607612512322.Spec : Prop :=
  ∀ n, P6231389607612512322.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P6481733626143111130

`record[gcd(A188031(n+1)+n, A000027(n+1))]`
-/

namespace A188033.P6481733626143111130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A188031 (n + 1) + (n : ℤ)) (A000027 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188033.P6481733626143111130

namespace A188033

/-- `record[gcd(A188031(n+1)+n, A000027(n+1))]` -/
def P6481733626143111130.Spec : Prop :=
  ∀ n, (P6481733626143111130.a n : ℤ) = A188033 (n + 1)

end A188033

/-! ## A188033.P14729498795713589745

`eq[1, A188034(A120613(n+1)+1)]`
-/

namespace A188033.P14729498795713589745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A120613 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188033.P14729498795713589745

namespace A188033

/-- `eq[1, A188034(A120613(n+1)+1)]` -/
def P14729498795713589745.Spec : Prop :=
  ∀ n, (P14729498795713589745.a n : ℤ) = A188033 (n + 1)

end A188033

/-! ## A188033.P7855549877363431979

`eq[1, A188432(n+1)+A188034(n+1)]`
-/

namespace A188033.P7855549877363431979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188432 (n + 1) + A188034 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188033.P7855549877363431979

namespace A188033

/-- `eq[1, A188432(n+1)+A188034(n+1)]` -/
def P7855549877363431979.Spec : Prop :=
  ∀ n, (P7855549877363431979.a n : ℤ) = A188033 (n + 1)

end A188033

/-! ## A188033.P1711416888151425447

`eq[A188034(n+1)+A000007(n), A096270(n)]`
-/

namespace A188033.P1711416888151425447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1) + A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188033.P1711416888151425447

namespace A188033

/-- `eq[A188034(n+1)+A000007(n), A096270(n)]` -/
def P1711416888151425447.Spec : Prop :=
  ∀ n, (P1711416888151425447.a n : ℤ) = A188033 (n + 1)

end A188033

/-! ## A188033.P17486384065036871010

`record[A188031(A052938(n))+A025480(n)]`
-/

namespace A188033.P17486384065036871010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188031 (A052938 n).toNat + A025480 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188033.P17486384065036871010

namespace A188033

/-- `record[A188031(A052938(n))+A025480(n)]` -/
def P17486384065036871010.Spec : Prop :=
  ∀ n, P17486384065036871010.a n = A188033 (n + 1)

end A188033

/-! ## A188033.P8453427221481519121

`record[A188031(A052938(n))-A001057(n)]`
-/

namespace A188033.P8453427221481519121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188031 (A052938 n).toNat - A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188033.P8453427221481519121

namespace A188033

/-- `record[A188031(A052938(n))-A001057(n)]` -/
def P8453427221481519121.Spec : Prop :=
  ∀ n, P8453427221481519121.a n = A188033 (n + 1)

end A188033

/-!
# A188034: [nr]-[nr-kr]-[kr], where r=(1+sqrt(5))/2, k=12, [ ]=floor.

The programs for A188034, the canonical program `A188034.P1990084002153887556` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188034 has offset 1).

The definition of A188034 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188034.P3321217957525036995

`Δ[fp[A188036(n+1)]]`
-/

namespace A188034.P3321217957525036995
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188036 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188034.P3321217957525036995

namespace A188034

/-- `Δ[fp[A188036(n+1)]]` -/
def P3321217957525036995.Spec : Prop :=
  ∀ n, P3321217957525036995.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P7087815995649078987

`char[comp[A188035(n+1)-1]]`
-/

namespace A188034.P7087815995649078987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188035 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188034.P7087815995649078987

namespace A188034

/-- `char[comp[A188035(n+1)-1]]` -/
def P7087815995649078987.Spec : Prop :=
  ∀ n, (P7087815995649078987.a n : ℤ) = A188034 (n + 1)

end A188034

/-! ## A188034.P5191393256045769048

`col(2-C(4, A356749(n))%4)`
-/

namespace A188034.P5191393256045769048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 - ((Nat.choose 4 (A356749 n).toNat % 4 : ℕ) : ℤ)).toNat

end

end A188034.P5191393256045769048

namespace A188034

/-- `col(2-C(4, A356749(n))%4)` -/
def P5191393256045769048.Spec : Prop :=
  ∀ n, (P5191393256045769048.a n : ℤ) = A188034 (n + 1)

end A188034

/-! ## A188034.P1990084002153887556

`A097805(C(4, A356749(n)))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A188034

/-- `A097805(C(4, A356749(n)))` -/
def P1990084002153887556.Spec : Prop :=
  ∀ n, P1990084002153887556.a n = A188034 (n + 1)

theorem P1990084002153887556.correct : P1990084002153887556.Spec := by
  intro n
  simp only [A188034, Nat.add_sub_cancel]

end A188034

/-! ## A188034.P17764272960623558587

`A132393(C(4, A356749(n)))`
-/

namespace A188034.P17764272960623558587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (Nat.choose 4 (A356749 n).toNat)

end

end A188034.P17764272960623558587

namespace A188034

/-- `A132393(C(4, A356749(n)))` -/
def P17764272960623558587.Spec : Prop :=
  ∀ n, P17764272960623558587.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P4913415411344529500

`char[A188033(n+1)]*A096270(n)`
-/

namespace A188034.P4913415411344529500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188033 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A096270 n

end

end A188034.P4913415411344529500

namespace A188034

/-- `char[A188033(n+1)]*A096270(n)` -/
def P4913415411344529500.Spec : Prop :=
  ∀ n, P4913415411344529500.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P10692876421048248230

`and(1, A392867(C(4, A356749(n))+1))`
-/

namespace A188034.P10692876421048248230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A392867 (Nat.choose 4 (A356749 n).toNat + 1))

end

end A188034.P10692876421048248230

namespace A188034

/-- `and(1, A392867(C(4, A356749(n))+1))` -/
def P10692876421048248230.Spec : Prop :=
  ∀ n, P10692876421048248230.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P8560545573045591223

`A096270(n*A188031(A028310(n)))`
-/

namespace A188034.P8560545573045591223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096270 ((n : ℤ) * A188031 (A028310 n).toNat).toNat

end

end A188034.P8560545573045591223

namespace A188034

/-- `A096270(n*A188031(A028310(n)))` -/
def P8560545573045591223.Spec : Prop :=
  ∀ n, P8560545573045591223.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P2666827492960599117

`A188014(7*A188030(2*n+3))`
-/

namespace A188034.P2666827492960599117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (7 * A188030 (2 * n + 3)).toNat

end

end A188034.P2666827492960599117

namespace A188034

/-- `A188014(7*A188030(2*n+3))` -/
def P2666827492960599117.Spec : Prop :=
  ∀ n, P2666827492960599117.a n = A188034 (n + 1)

end A188034

/-! ## A188034.P1595865431220101141

`A284387(A368649(A003231(A190723(A003231(n+1)))))`
-/

namespace A188034.P1595865431220101141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284387 (A368649 (A003231 (A190723 (A003231 (n + 1)).toNat).toNat).toNat).toNat

end

end A188034.P1595865431220101141

namespace A188034

/-- `A284387(A368649(A003231(A190723(A003231(n+1)))))` -/
def P1595865431220101141.Spec : Prop :=
  ∀ n, P1595865431220101141.a n = A188034 (n + 1)

end A188034

/-!
# A188035: Positions of 0 in A188034; complement of A188036.

The programs for A188035, the canonical program `A188035.P9563837123544036393` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188035 has offset 1).

The definition of A188035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5836 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188035.P5810835307691934673

`comp[A188036(n+1)-1]+1`
-/

namespace A188035.P5810835307691934673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188036 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188035.P5810835307691934673

namespace A188035

/-- `comp[A188036(n+1)-1]+1` -/
def P5810835307691934673.Spec : Prop :=
  ∀ n, (P5810835307691934673.a n : ℤ) = A188035 (n + 1)

end A188035

/-! ## A188035.P3023781763527614771

`lt[A000040(n+1)*A188034(n+1), 1]+1`
-/

namespace A188035.P3023781763527614771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A188034 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A188035.P3023781763527614771

namespace A188035

/-- `lt[A000040(n+1)*A188034(n+1), 1]+1` -/
def P3023781763527614771.Spec : Prop :=
  ∀ n, (P3023781763527614771.a n : ℤ) = A188035 (n + 1)

end A188035

/-! ## A188035.P9563837123544036393

`eq[A000007(n), A188034(A000007(n)+n)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A188035

/-- `eq[A000007(n), A188034(A000007(n)+n)]` -/
def P9563837123544036393.Spec : Prop :=
  ∀ n, (P9563837123544036393.a n : ℤ) = A188035 (n + 1)

theorem P9563837123544036393.correct : P9563837123544036393.Spec := by
  intro n
  simp only [A188035, Nat.add_sub_cancel]

end A188035

/-! ## A188035.P8444379860181538790

`A061395(p?[A188034(n+1)+A000040(n+1)])`
-/

namespace A188035.P8444379860181538790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A188035.P8444379860181538790

namespace A188035

/-- `A061395(p?[A188034(n+1)+A000040(n+1)])` -/
def P8444379860181538790.Spec : Prop :=
  ∀ n, P8444379860181538790.a n = A188035 (n + 1)

end A188035

/-! ## A188035.P9601184529445585304

`record[A026242(A188034(n+1)+A099267(n+1))]`
-/

namespace A188035.P9601184529445585304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026242 (A188034 (n + 1) + A099267 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188035.P9601184529445585304

namespace A188035

/-- `record[A026242(A188034(n+1)+A099267(n+1))]` -/
def P9601184529445585304.Spec : Prop :=
  ∀ n, P9601184529445585304.a n = A188035 (n + 1)

end A188035

/-! ## A188035.P15680861348483187982

`comp[(n+1)*A188034(n+1)]`
-/

namespace A188035.P15680861348483187982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188035.P15680861348483187982

namespace A188035

/-- `comp[(n+1)*A188034(n+1)]` -/
def P15680861348483187982.Spec : Prop :=
  ∀ n, (P15680861348483187982.a n : ℤ) = A188035 (n + 1)

end A188035

/-! ## A188035.P3989046307055373067

`eq[A000007(n), A188034(A065033(2*n))]`
-/

namespace A188035.P3989046307055373067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188035.P3989046307055373067

namespace A188035

/-- `eq[A000007(n), A188034(A065033(2*n))]` -/
def P3989046307055373067.Spec : Prop :=
  ∀ n, (P3989046307055373067.a n : ℤ) = A188035 (n + 1)

end A188035

/-! ## A188035.P3722471277823715470

`record[A028242(A005843(n)-A188034(n+1))]`
-/

namespace A188035.P3722471277823715470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A005843 n - A188034 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188035.P3722471277823715470

namespace A188035

/-- `record[A028242(A005843(n)-A188034(n+1))]` -/
def P3722471277823715470.Spec : Prop :=
  ∀ n, P3722471277823715470.a n = A188035 (n + 1)

end A188035

/-! ## A188035.P3438011755084533445

`A049084(p?[A188034(n+1)+A000040(n+1)])`
-/

namespace A188035.P3438011755084533445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A188035.P3438011755084533445

namespace A188035

/-- `A049084(p?[A188034(n+1)+A000040(n+1)])` -/
def P3438011755084533445.Spec : Prop :=
  ∀ n, P3438011755084533445.a n = A188035 (n + 1)

end A188035

/-!
# A188036: Positions of 1 in A188034; complement of A188035.

The programs for A188036, the canonical program `A188036.P7745725903006571327` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188036 has offset 1).

The definition of A188036 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7133 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188036.P7745725903006571327

`comp[A188035(n+1)-1]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188036

/-- `comp[A188035(n+1)-1]+1` -/
def P7745725903006571327.Spec : Prop :=
  ∀ n, (P7745725903006571327.a n : ℤ) = A188036 (n + 1)

theorem P7745725903006571327.correct : P7745725903006571327.Spec := by
  intro n
  simp only [A188036, Nat.add_sub_cancel]

end A188036

/-! ## A188036.P8356089023830531009

`record[2*A188034(2+n)+n]`
-/

namespace A188036.P8356089023830531009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188034 (2 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188036.P8356089023830531009

namespace A188036

/-- `record[2*A188034(2+n)+n]` -/
def P8356089023830531009.Spec : Prop :=
  ∀ n, P8356089023830531009.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P2471765778086676934

`lt[0, A188034(n+1)*n]+1`
-/

namespace A188036.P2471765778086676934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (n + 1) * (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A188036.P2471765778086676934

namespace A188036

/-- `lt[0, A188034(n+1)*n]+1` -/
def P2471765778086676934.Spec : Prop :=
  ∀ n, (P2471765778086676934.a n : ℤ) = A188036 (n + 1)

end A188036

/-! ## A188036.P16069651679507246734

`filter[A026351(n), A188034(#)]`
-/

namespace A188036.P16069651679507246734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P16069651679507246734

namespace A188036

/-- `filter[A026351(n), A188034(#)]` -/
def P16069651679507246734.Spec : Prop :=
  ∀ n, P16069651679507246734.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P8945704077928084159

`filter[A344180(n), A188034(#)]`
-/

namespace A188036.P8945704077928084159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P8945704077928084159

namespace A188036

/-- `filter[A344180(n), A188034(#)]` -/
def P8945704077928084159.Spec : Prop :=
  ∀ n, P8945704077928084159.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P4715421233350905090

`filter[A001963(n+1), A188034(#)]`
-/

namespace A188036.P4715421233350905090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P4715421233350905090

namespace A188036

/-- `filter[A001963(n+1), A188034(#)]` -/
def P4715421233350905090.Spec : Prop :=
  ∀ n, P4715421233350905090.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P7865921946978733460

`filter[A001967(n+1), A188034(#)]`
-/

namespace A188036.P7865921946978733460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001967 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P7865921946978733460

namespace A188036

/-- `filter[A001967(n+1), A188034(#)]` -/
def P7865921946978733460.Spec : Prop :=
  ∀ n, P7865921946978733460.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P489451481015698010

`filter[A003233(n+1), A188034(#)]`
-/

namespace A188036.P489451481015698010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P489451481015698010

namespace A188036

/-- `filter[A003233(n+1), A188034(#)]` -/
def P489451481015698010.Spec : Prop :=
  ∀ n, P489451481015698010.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P260428096071983280

`filter[A003258(n+1), A188034(#)]`
-/

namespace A188036.P260428096071983280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P260428096071983280

namespace A188036

/-- `filter[A003258(n+1), A188034(#)]` -/
def P260428096071983280.Spec : Prop :=
  ∀ n, P260428096071983280.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P4679769494131053995

`filter[A004956(n+1), A188034(#)]`
-/

namespace A188036.P4679769494131053995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004956 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P4679769494131053995

namespace A188036

/-- `filter[A004956(n+1), A188034(#)]` -/
def P4679769494131053995.Spec : Prop :=
  ∀ n, P4679769494131053995.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P17700129943019384268

`filter[A005653(n+1), A188034(#)]`
-/

namespace A188036.P17700129943019384268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P17700129943019384268

namespace A188036

/-- `filter[A005653(n+1), A188034(#)]` -/
def P17700129943019384268.Spec : Prop :=
  ∀ n, P17700129943019384268.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P8527932532679501694

`filter[A026277(n+1), A188034(#)]`
-/

namespace A188036.P8527932532679501694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026277 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P8527932532679501694

namespace A188036

/-- `filter[A026277(n+1), A188034(#)]` -/
def P8527932532679501694.Spec : Prop :=
  ∀ n, P8527932532679501694.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P16630053781796663846

`A026351(eq[1, A188034(A026351(n))])`
-/

namespace A188036.P16630053781796663846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A026351 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026351 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188036.P16630053781796663846

namespace A188036

/-- `A026351(eq[1, A188034(A026351(n))])` -/
def P16630053781796663846.Spec : Prop :=
  ∀ n, P16630053781796663846.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P3682441879124188603

`eq[1, A188034(A000007(n)+n)]`
-/

namespace A188036.P3682441879124188603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188034 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188036.P3682441879124188603

namespace A188036

/-- `eq[1, A188034(A000007(n)+n)]` -/
def P3682441879124188603.Spec : Prop :=
  ∀ n, (P3682441879124188603.a n : ℤ) = A188036 (n + 1)

end A188036

/-! ## A188036.P317483568247798318

`lt[∑[2*A188014(n+1)], A329130(n)]`
-/

namespace A188036.P317483568247798318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188014 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329130 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A188036.P317483568247798318

namespace A188036

/-- `lt[∑[2*A188014(n+1)], A329130(n)]` -/
def P317483568247798318.Spec : Prop :=
  ∀ n, (P317483568247798318.a n : ℤ) = A188036 (n + 1)

end A188036

/-! ## A188036.P15007428013200267806

`A061395(p?[A000040(n+1)*A188034(n+1)])`
-/

namespace A188036.P15007428013200267806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A188034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A188036.P15007428013200267806

namespace A188036

/-- `A061395(p?[A000040(n+1)*A188034(n+1)])` -/
def P15007428013200267806.Spec : Prop :=
  ∀ n, P15007428013200267806.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P3381603021187769150

`filter[A054089(n+1), A188034(#)]`
-/

namespace A188036.P3381603021187769150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P3381603021187769150

namespace A188036

/-- `filter[A054089(n+1), A188034(#)]` -/
def P3381603021187769150.Spec : Prop :=
  ∀ n, P3381603021187769150.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P2125291509124100229

`filter[A282738(n), A188034(#)]`
-/

namespace A188036.P2125291509124100229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P2125291509124100229

namespace A188036

/-- `filter[A282738(n), A188034(#)]` -/
def P2125291509124100229.Spec : Prop :=
  ∀ n, P2125291509124100229.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P9076973660007783662

`filter[A152271(n), A188034(#)]`
-/

namespace A188036.P9076973660007783662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P9076973660007783662

namespace A188036

/-- `filter[A152271(n), A188034(#)]` -/
def P9076973660007783662.Spec : Prop :=
  ∀ n, P9076973660007783662.a n = A188036 (n + 1)

end A188036

/-! ## A188036.P12753540822643718987

`filter[A158416(n), A188034(#)]`
-/

namespace A188036.P12753540822643718987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188034 (f1 j).toNat = 1) n)

end

end A188036.P12753540822643718987

namespace A188036

/-- `filter[A158416(n), A188034(#)]` -/
def P12753540822643718987.Spec : Prop :=
  ∀ n, P12753540822643718987.a n = A188036 (n + 1)

end A188036

/-!
# A188037: a(n) = floor(n*r) - 1 - floor((n-1)*r), where r = sqrt(2).

The programs for A188037, the canonical program `A188037.P8986179650995583249` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188037 has offset 1).

The definition of A188037 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188037.P8986179650995583249

`floor((n+1)*sqrt(2))-1-floor(n*sqrt(2))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188037

/-- `floor((n+1)*sqrt(2))-1-floor(n*sqrt(2))` -/
def P8986179650995583249.Spec : Prop :=
  ∀ n, P8986179650995583249.a n = A188037 (n + 1)

theorem P8986179650995583249.correct : P8986179650995583249.Spec := by
  intro n
  simp only [A188037, Nat.add_sub_cancel]

end A188037

/-! ## A188037.P13002036104283375476

`col(Δ[floor(sqrt(2)*n)])`
-/

namespace A188037.P13002036104283375476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (f1 (n + 1) - f1 n).toNat

end

end A188037.P13002036104283375476

namespace A188037

/-- `col(Δ[floor(sqrt(2)*n)])` -/
def P13002036104283375476.Spec : Prop :=
  ∀ n, (P13002036104283375476.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P1669443685776641538

`3%Δ[floor(sqrt(2)*n)]`
-/

namespace A188037.P1669443685776641538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n)

end

end A188037.P1669443685776641538

namespace A188037

/-- `3%Δ[floor(sqrt(2)*n)]` -/
def P1669443685776641538.Spec : Prop :=
  ∀ n, P1669443685776641538.a n = A188037 (n + 1)

end A188037

/-! ## A188037.P14108356782291988743

`val(Δ[floor(sqrt(2)*n)], 2)`
-/

namespace A188037.P14108356782291988743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A188037.P14108356782291988743

namespace A188037

/-- `val(Δ[floor(sqrt(2)*n)], 2)` -/
def P14108356782291988743.Spec : Prop :=
  ∀ n, (P14108356782291988743.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P1800164871222603854

`C(Δ[floor(sqrt(2)*n)], 2)`
-/

namespace A188037.P1800164871222603854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A188037.P1800164871222603854

namespace A188037

/-- `C(Δ[floor(sqrt(2)*n)], 2)` -/
def P1800164871222603854.Spec : Prop :=
  ∀ n, (P1800164871222603854.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P11145098661891786846

`log2(Δ[floor(n*sqrt(2))]!)`
-/

namespace A188037.P11145098661891786846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.factorial (f1 (n + 1) - f1 n).toNat : ℝ)

end

end A188037.P11145098661891786846

namespace A188037

/-- `log2(Δ[floor(n*sqrt(2))]!)` -/
def P11145098661891786846.Spec : Prop :=
  ∀ n, P11145098661891786846.a n = (A188037 (n + 1) : ℝ)

end A188037

/-! ## A188037.P14051913497134274849

`∑{e}[Δ[floor(sqrt(2)*n)], #]`
-/

namespace A188037.P14051913497134274849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 : ℝ) * (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A188037.P14051913497134274849

namespace A188037

/-- `∑{e}[Δ[floor(sqrt(2)*n)], #]` -/
def P14051913497134274849.Spec : Prop :=
  ∀ n, (P14051913497134274849.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P2273297680293521250

`Δ[floor(n²/(a(n-1)+2*n+1))]` with `a(0)=0`
-/

namespace A188037.P2273297680293521250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ⌊(n ^ 2 : ℚ) / (f1 (n - 1) + (2 * n + 1 : ℤ) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188037.P2273297680293521250

namespace A188037

/-- `Δ[floor(n²/(a(n-1)+2*n+1))]` -/
def P2273297680293521250.Spec : Prop :=
  ∀ n, P2273297680293521250.a n = A188037 (n + 1)

end A188037

/-! ## A188037.P7463119481960373441

`log2(Δ[A001951(n)])`
-/

namespace A188037.P7463119481960373441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A188037.P7463119481960373441

namespace A188037

/-- `log2(Δ[A001951(n)])` -/
def P7463119481960373441.Spec : Prop :=
  ∀ n, P7463119481960373441.a n = (A188037 (n + 1) : ℝ)

end A188037

/-! ## A188037.P2602899696668268751

`char[A003151(n+1)]`
-/

namespace A188037.P2602899696668268751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P2602899696668268751

namespace A188037

/-- `char[A003151(n+1)]` -/
def P2602899696668268751.Spec : Prop :=
  ∀ n, (P2602899696668268751.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P8518919332642539818

`and(1, A191405(n)+1)`
-/

namespace A188037.P8518919332642539818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A191405 n + 1)

end

end A188037.P8518919332642539818

namespace A188037

/-- `and(1, A191405(n)+1)` -/
def P8518919332642539818.Spec : Prop :=
  ∀ n, P8518919332642539818.a n = A188037 (n + 1)

end A188037

/-! ## A188037.P12057859034853040247

`char[∑[A097509(n)]-1]`
-/

namespace A188037.P12057859034853040247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097509 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P12057859034853040247

namespace A188037

/-- `char[∑[A097509(n)]-1]` -/
def P12057859034853040247.Spec : Prop :=
  ∀ n, (P12057859034853040247.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P11576229577361151438

`char[record[A109250(n+1)]]`
-/

namespace A188037.P11576229577361151438
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109250 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P11576229577361151438

namespace A188037

/-- `char[record[A109250(n+1)]]` -/
def P11576229577361151438.Spec : Prop :=
  ∀ n, (P11576229577361151438.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P15387397855986354038

`Δ[fp[A080754(n+1)]]`
-/

namespace A188037.P15387397855986354038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188037.P15387397855986354038

namespace A188037

/-- `Δ[fp[A080754(n+1)]]` -/
def P15387397855986354038.Spec : Prop :=
  ∀ n, P15387397855986354038.a n = A188037 (n + 1)

end A188037

/-! ## A188037.P8270411485130094232

`char[A286666(n+1)+1]`
-/

namespace A188037.P8270411485130094232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286666 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P8270411485130094232

namespace A188037

/-- `char[A286666(n+1)+1]` -/
def P8270411485130094232.Spec : Prop :=
  ∀ n, (P8270411485130094232.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P13119046097331987318

`char[A285078(n+1)-2]`
-/

namespace A188037.P13119046097331987318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P13119046097331987318

namespace A188037

/-- `char[A285078(n+1)-2]` -/
def P13119046097331987318.Spec : Prop :=
  ∀ n, (P13119046097331987318.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P13397321161971839889

`char[A187968(2*(n+1))]`
-/

namespace A188037.P13397321161971839889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P13397321161971839889

namespace A188037

/-- `char[A187968(2*(n+1))]` -/
def P13397321161971839889.Spec : Prop :=
  ∀ n, (P13397321161971839889.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P14108256879554074288

`char[A285075(n+2)-2]`
-/

namespace A188037.P14108256879554074288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285075 (n + 2) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P14108256879554074288

namespace A188037

/-- `char[A285075(n+2)-2]` -/
def P14108256879554074288.Spec : Prop :=
  ∀ n, (P14108256879554074288.a n : ℤ) = A188037 (n + 1)

end A188037

/-! ## A188037.P2687331893651425036

`char[A087057(n+1)+n]`
-/

namespace A188037.P2687331893651425036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087057 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188037.P2687331893651425036

namespace A188037

/-- `char[A087057(n+1)+n]` -/
def P2687331893651425036.Spec : Prop :=
  ∀ n, (P2687331893651425036.a n : ℤ) = A188037 (n + 1)

end A188037

/-!
# A188038: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(2), k=2, [ ]=floor.

The programs for A188038, the canonical program `A188038.P9406731732138092868` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188038 has offset 1).

The definition of A188038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188038.P13735149408511202739

`Δ[runs[ceil((n-1)/sqrt(2))]]²`
-/

namespace A188038.P13735149408511202739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - 1 : ℝ) / Real.sqrt (2 : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A188038.P13735149408511202739

namespace A188038

/-- `Δ[runs[ceil((n-1)/sqrt(2))]]²` -/
def P13735149408511202739.Spec : Prop :=
  ∀ n, P13735149408511202739.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P15912927489873685916

`char[ceil(∑[sqrt(1+n%2)])-1]`
-/

namespace A188038.P15912927489873685916
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((1 + n % 2 : ℕ) : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f2 j⌉ - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188038.P15912927489873685916

namespace A188038

/-- `char[ceil(∑[sqrt(1+n%2)])-1]` -/
def P15912927489873685916.Spec : Prop :=
  ∀ n, (P15912927489873685916.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P15262875298067640055

`floor((n+1)*sqrt(2))-floor((n-1)*sqrt(2))-2`
-/

namespace A188038.P15262875298067640055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋ - ⌊((n : ℤ) - 1 : ℝ) * Real.sqrt (2 : ℝ)⌋ - 2

end

end A188038.P15262875298067640055

namespace A188038

/-- `floor((n+1)*sqrt(2))-floor((n-1)*sqrt(2))-2` -/
def P15262875298067640055.Spec : Prop :=
  ∀ n, P15262875298067640055.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P17889263700017985184

`char[n+A327177(n)]`
-/

namespace A188038.P17889263700017985184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A327177 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188038.P17889263700017985184

namespace A188038

/-- `char[n+A327177(n)]` -/
def P17889263700017985184.Spec : Prop :=
  ∀ n, (P17889263700017985184.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P18205726537479634655

`char[comp[A276879(n+1)]]`
-/

namespace A188038.P18205726537479634655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276879 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188038.P18205726537479634655

namespace A188038

/-- `char[comp[A276879(n+1)]]` -/
def P18205726537479634655.Spec : Prop :=
  ∀ n, (P18205726537479634655.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P13966978685785565528

`Δ[fp[A188040(n+1)]]`
-/

namespace A188038.P13966978685785565528
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188040 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188038.P13966978685785565528

namespace A188038

/-- `Δ[fp[A188040(n+1)]]` -/
def P13966978685785565528.Spec : Prop :=
  ∀ n, P13966978685785565528.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P9370404304973977758

`char[char[A187968(n+1)]+n]`
-/

namespace A188038.P9370404304973977758
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187968 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188038.P9370404304973977758

namespace A188038

/-- `char[char[A187968(n+1)]+n]` -/
def P9370404304973977758.Spec : Prop :=
  ∀ n, (P9370404304973977758.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P7545525229370945752

`char[char[A327179(n+1)]+n]`
-/

namespace A188038.P7545525229370945752
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327179 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188038.P7545525229370945752

namespace A188038

/-- `char[char[A327179(n+1)]+n]` -/
def P7545525229370945752.Spec : Prop :=
  ∀ n, (P7545525229370945752.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P9406731732138092868

`A187967(n-a(n-1))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188038

/-- `A187967(n-a(n-1))` -/
def P9406731732138092868.Spec : Prop :=
  ∀ n, P9406731732138092868.a n = A188038 (n + 1)

theorem P9406731732138092868.correct : P9406731732138092868.Spec := by
  intro n
  simp only [A188038, Nat.add_sub_cancel]

end A188038

/-! ## A188038.P7914982181898304334

`A188044(a(n-2)+n)` with `a(0)=1, a(1)=0`
-/

namespace A188038.P7914982181898304334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A188044 (a (n - 2) + (n : ℤ)).toNat

end

end A188038.P7914982181898304334

namespace A188038

/-- `A188044(a(n-2)+n)` -/
def P7914982181898304334.Spec : Prop :=
  ∀ n, P7914982181898304334.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P17753042213697708966

`A285076(n*A159684(n)+1)`
-/

namespace A188038.P17753042213697708966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285076 ((n : ℤ) * A159684 n + 1).toNat

end

end A188038.P17753042213697708966

namespace A188038

/-- `A285076(n*A159684(n)+1)` -/
def P17753042213697708966.Spec : Prop :=
  ∀ n, P17753042213697708966.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P14895518869234625815

`xor(A188037(n+1), A285076(n+1))`
-/

namespace A188038.P14895518869234625815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A188037 (n + 1)) (A285076 (n + 1))

end

end A188038.P14895518869234625815

namespace A188038

/-- `xor(A188037(n+1), A285076(n+1))` -/
def P14895518869234625815.Spec : Prop :=
  ∀ n, P14895518869234625815.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P6144328727750440398

`abs(Δ[A285076(n+1)])`
-/

namespace A188038.P6144328727750440398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285076 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A188038.P6144328727750440398

namespace A188038

/-- `abs(Δ[A285076(n+1)])` -/
def P6144328727750440398.Spec : Prop :=
  ∀ n, P6144328727750440398.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P4724990882749220310

`max(A285076(n+1), A285076(n+2))`
-/

namespace A188038.P4724990882749220310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A285076 (n + 1)) (A285076 (n + 2))

end

end A188038.P4724990882749220310

namespace A188038

/-- `max(A285076(n+1), A285076(n+2))` -/
def P4724990882749220310.Spec : Prop :=
  ∀ n, P4724990882749220310.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P2796377331856018496

`char[2*A144611(n)+n]`
-/

namespace A188038.P2796377331856018496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144611 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188038.P2796377331856018496

namespace A188038

/-- `char[2*A144611(n)+n]` -/
def P2796377331856018496.Spec : Prop :=
  ∀ n, (P2796377331856018496.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P11592551185501230907

`char[and(2, A006337(n+1))+n]`
-/

namespace A188038.P11592551185501230907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A006337 (n + 1)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188038.P11592551185501230907

namespace A188038

/-- `char[and(2, A006337(n+1))+n]` -/
def P11592551185501230907.Spec : Prop :=
  ∀ n, (P11592551185501230907.a n : ℤ) = A188038 (n + 1)

end A188038

/-! ## A188038.P7766991583188573049

`A188395(A004279(n+1))`
-/

namespace A188038.P7766991583188573049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188395 (A004279 (n + 1)).toNat

end

end A188038.P7766991583188573049

namespace A188038

/-- `A188395(A004279(n+1))` -/
def P7766991583188573049.Spec : Prop :=
  ∀ n, P7766991583188573049.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P1090035874153705200

`A188318(2*(n+1))`
-/

namespace A188038.P1090035874153705200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188318 (2 * (n + 1))

end

end A188038.P1090035874153705200

namespace A188038

/-- `A188318(2*(n+1))` -/
def P1090035874153705200.Spec : Prop :=
  ∀ n, P1090035874153705200.a n = A188038 (n + 1)

end A188038

/-! ## A188038.P9394691074334014994

`max(A188321(2*(n+1)), A188321(2*n+3))`
-/

namespace A188038.P9394691074334014994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A188321 (2 * (n + 1))) (A188321 (2 * n + 3))

end

end A188038.P9394691074334014994

namespace A188038

/-- `max(A188321(2*(n+1)), A188321(2*n+3))` -/
def P9394691074334014994.Spec : Prop :=
  ∀ n, P9394691074334014994.a n = A188038 (n + 1)

end A188038

/-!
# A188039: Positions of 0 in A188038; complement of A188040.

The programs for A188039, the canonical program `A188039.P6897024611790570224` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188039 has offset 1).

The definition of A188039 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188039.P6897024611790570224

`2*comp[ceil(n*sqrt(2))]-n`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A188039

/-- `2*comp[ceil(n*sqrt(2))]-n` -/
def P6897024611790570224.Spec : Prop :=
  ∀ n, P6897024611790570224.a n = A188039 (n + 1)

theorem P6897024611790570224.correct : P6897024611790570224.Spec := by
  intro n
  simp only [A188039, Nat.add_sub_cancel]

end A188039

/-! ## A188039.P6561727728564399993

`A187971(A001951(n)+1)`
-/

namespace A188039.P6561727728564399993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187971 (A001951 n + 1).toNat

end

end A188039.P6561727728564399993

namespace A188039

/-- `A187971(A001951(n)+1)` -/
def P6561727728564399993.Spec : Prop :=
  ∀ n, P6561727728564399993.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P350663818440484026

`A188045(Δ[n²])`
-/

namespace A188039.P350663818440484026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A188039.P350663818440484026

namespace A188039

/-- `A188045(Δ[n²])` -/
def P350663818440484026.Spec : Prop :=
  ∀ n, P350663818440484026.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P10122943614925049667

`A188319(Δ[n²])/2`
-/

namespace A188039.P10122943614925049667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188319 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A188039.P10122943614925049667

namespace A188039

/-- `A188319(Δ[n²])/2` -/
def P10122943614925049667.Spec : Prop :=
  ∀ n, P10122943614925049667.a n = (A188039 (n + 1) : ℚ)

end A188039

/-! ## A188039.P657157752267122682

`∩[A188045(n+1)-2, A188045(n+1)]`
-/

namespace A188039.P657157752267122682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188045 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188045 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188039.P657157752267122682

namespace A188039

/-- `∩[A188045(n+1)-2, A188045(n+1)]` -/
def P657157752267122682.Spec : Prop :=
  ∀ n, (P657157752267122682.a n : ℤ) = A188039 (n + 1)

end A188039

/-! ## A188039.P15953204937624080611

`A003151(1+n+floor(n*sqrt(2)))`
-/

namespace A188039.P15953204937624080611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 ((1 + n : ℤ) + ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋).toNat

end

end A188039.P15953204937624080611

namespace A188039

/-- `A003151(1+n+floor(n*sqrt(2)))` -/
def P15953204937624080611.Spec : Prop :=
  ∀ n, P15953204937624080611.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P14098104542972747525

`A003153(A001951(n)+1+n)`
-/

namespace A188039.P14098104542972747525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003153 (A001951 n + 1 + (n : ℤ)).toNat

end

end A188039.P14098104542972747525

namespace A188039

/-- `A003153(A001951(n)+1+n)` -/
def P14098104542972747525.Spec : Prop :=
  ∀ n, P14098104542972747525.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P17172222563306155865

`A026252(A001951(n)+1+n)`
-/

namespace A188039.P17172222563306155865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026252 (A001951 n + 1 + (n : ℤ)).toNat

end

end A188039.P17172222563306155865

namespace A188039

/-- `A026252(A001951(n)+1+n)` -/
def P17172222563306155865.Spec : Prop :=
  ∀ n, P17172222563306155865.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P13235703775240335564

`A082845(A001951(n)+1+n)`
-/

namespace A188039.P13235703775240335564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082845 (A001951 n + 1 + (n : ℤ)).toNat

end

end A188039.P13235703775240335564

namespace A188039

/-- `A082845(A001951(n)+1+n)` -/
def P13235703775240335564.Spec : Prop :=
  ∀ n, P13235703775240335564.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P1179789566587349079

`A080652(A097508(n)+2*n+1)`
-/

namespace A188039.P1179789566587349079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080652 (A097508 n + (2 * n + 1 : ℤ)).toNat

end

end A188039.P1179789566587349079

namespace A188039

/-- `A080652(A097508(n)+2*n+1)` -/
def P1179789566587349079.Spec : Prop :=
  ∀ n, P1179789566587349079.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P2511259690913334793

`A187978(A191405(n))`
-/

namespace A188039.P2511259690913334793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187978 (A191405 n).toNat

end

end A188039.P2511259690913334793

namespace A188039

/-- `A187978(A191405(n))` -/
def P2511259690913334793.Spec : Prop :=
  ∀ n, P2511259690913334793.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P7104336650207431510

`A080755(A083051(n))`
-/

namespace A188039.P7104336650207431510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080755 (A083051 n).toNat

end

end A188039.P7104336650207431510

namespace A188039

/-- `A080755(A083051(n))` -/
def P7104336650207431510.Spec : Prop :=
  ∀ n, P7104336650207431510.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P11418053932794504855

`A083088(A083088(2*n))`
-/

namespace A188039.P11418053932794504855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 (A083088 (2 * n)).toNat

end

end A188039.P11418053932794504855

namespace A188039

/-- `A083088(A083088(2*n))` -/
def P11418053932794504855.Spec : Prop :=
  ∀ n, P11418053932794504855.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P15572045948610999169

`A188298(A188298(2*(n+1)))`
-/

namespace A188039.P15572045948610999169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188298 (A188298 (2 * (n + 1))).toNat

end

end A188039.P15572045948610999169

namespace A188039

/-- `A188298(A188298(2*(n+1)))` -/
def P15572045948610999169.Spec : Prop :=
  ∀ n, P15572045948610999169.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P2639738025788562560

`∩[A083088(n), A285077(n+1)]`
-/

namespace A188039.P2639738025788562560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188039.P2639738025788562560

namespace A188039

/-- `∩[A083088(n), A285077(n+1)]` -/
def P2639738025788562560.Spec : Prop :=
  ∀ n, (P2639738025788562560.a n : ℤ) = A188039 (n + 1)

end A188039

/-! ## A188039.P5509140541808554507

`A285077(A285077(2*n+1)-1)`
-/

namespace A188039.P5509140541808554507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (A285077 (2 * n + 1) - 1).toNat

end

end A188039.P5509140541808554507

namespace A188039

/-- `A285077(A285077(2*n+1)-1)` -/
def P5509140541808554507.Spec : Prop :=
  ∀ n, P5509140541808554507.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P187713187342239303

`A081477(A001951(n)+2*n+1)`
-/

namespace A188039.P187713187342239303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081477 (A001951 n + (2 * n + 1 : ℤ)).toNat

end

end A188039.P187713187342239303

namespace A188039

/-- `A081477(A001951(n)+2*n+1)` -/
def P187713187342239303.Spec : Prop :=
  ∀ n, P187713187342239303.a n = A188039 (n + 1)

end A188039

/-! ## A188039.P10423142575622391509

`∩[A003151(n+1), A285077(n+1)]`
-/

namespace A188039.P10423142575622391509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188039.P10423142575622391509

namespace A188039

/-- `∩[A003151(n+1), A285077(n+1)]` -/
def P10423142575622391509.Spec : Prop :=
  ∀ n, (P10423142575622391509.a n : ℤ) = A188039 (n + 1)

end A188039

/-! ## A188039.P778673387703472766

`∩[A059649(n+1), A285077(n+1)]`
-/

namespace A188039.P778673387703472766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188039.P778673387703472766

namespace A188039

/-- `∩[A059649(n+1), A285077(n+1)]` -/
def P778673387703472766.Spec : Prop :=
  ∀ n, (P778673387703472766.a n : ℤ) = A188039 (n + 1)

end A188039

/-!
# A188040: Positions of 1 in A188038; complement of A188039.

The programs for A188040, the canonical program `A188040.P2755953208103886192` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188040 has offset 1).

The definition of A188040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188040.P15554066495654254934

`ceil(∑[sqrt(1+n%2)])`
-/

namespace A188040.P15554066495654254934
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((1 + n % 2 : ℕ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P15554066495654254934

namespace A188040

/-- `ceil(∑[sqrt(1+n%2)])` -/
def P15554066495654254934.Spec : Prop :=
  ∀ n, P15554066495654254934.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P6221469560539295986

`ceil(∑[sqrt(gcd(2, 1+n))])`
-/

namespace A188040.P6221469560539295986
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.gcd 2 (1 + n) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P6221469560539295986

namespace A188040

/-- `ceil(∑[sqrt(gcd(2, 1+n))])` -/
def P6221469560539295986.Spec : Prop :=
  ∀ n, P6221469560539295986.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P4372910350040607190

`ceil(∑[sqrt(and(1, n)+1)])`
-/

namespace A188040.P4372910350040607190
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.land 1 n + 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P4372910350040607190

namespace A188040

/-- `ceil(∑[sqrt(and(1, n)+1)])` -/
def P4372910350040607190.Spec : Prop :=
  ∀ n, P4372910350040607190.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P17586298416692071427

`ceil(∑[root(2, 2)^and(1, n)])`
-/

namespace A188040.P17586298416692071427
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 : ℝ) ^ (1 / (2 : ℝ))) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P17586298416692071427

namespace A188040

/-- `ceil(∑[root(2, 2)^and(1, n)])` -/
def P17586298416692071427.Spec : Prop :=
  ∀ n, P17586298416692071427.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P9639677645101358428

`ceil(∑[sqrt(2)/a(n-1)])` with `a(0)=1`
-/

namespace A188040.P9639677645101358428
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.sqrt (2 : ℝ) / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P9639677645101358428

namespace A188040

/-- `ceil(∑[sqrt(2)/a(n-1)])` -/
def P9639677645101358428.Spec : Prop :=
  ∀ n, P9639677645101358428.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P9129661878635413550

`ceil(∑[sqrt(or(1, n+1)-n)])`
-/

namespace A188040.P9129661878635413550
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((Nat.lor 1 (n + 1) : ℤ) - (n : ℤ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P9129661878635413550

namespace A188040

/-- `ceil(∑[sqrt(or(1, n+1)-n)])` -/
def P9129661878635413550.Spec : Prop :=
  ∀ n, P9129661878635413550.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P2849232648596962640

`ceil(∑[sqrt(char[2*n+1]+1)])`
-/

namespace A188040.P2849232648596962640
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (((if ∃ j, f2 j = n then 1 else 0) + 1 : ℕ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A188040.P2849232648596962640

namespace A188040

/-- `ceil(∑[sqrt(char[2*n+1]+1)])` -/
def P2849232648596962640.Spec : Prop :=
  ∀ n, P2849232648596962640.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P11941604121816921544

`comp[A276879(n+1)]+1`
-/

namespace A188040.P11941604121816921544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188040.P11941604121816921544

namespace A188040

/-- `comp[A276879(n+1)]+1` -/
def P11941604121816921544.Spec : Prop :=
  ∀ n, (P11941604121816921544.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P8915416718009393302

`comp[A188039(n+1)-1]+1`
-/

namespace A188040.P8915416718009393302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188040.P8915416718009393302

namespace A188040

/-- `comp[A188039(n+1)-1]+1` -/
def P8915416718009393302.Spec : Prop :=
  ∀ n, (P8915416718009393302.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P489540867272399182

`∪[A003152(n+1), A285078(n+1)]`
-/

namespace A188040.P489540867272399182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P489540867272399182

namespace A188040

/-- `∪[A003152(n+1), A285078(n+1)]` -/
def P489540867272399182.Spec : Prop :=
  ∀ n, (P489540867272399182.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P2679892968479546457

`∪[A080754(n+1), A285078(n+1)]`
-/

namespace A188040.P2679892968479546457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P2679892968479546457

namespace A188040

/-- `∪[A080754(n+1), A285078(n+1)]` -/
def P2679892968479546457.Spec : Prop :=
  ∀ n, (P2679892968479546457.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P10600068134945830582

`∪[A187970(n+1), A285078(n+1)]`
-/

namespace A188040.P10600068134945830582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P10600068134945830582

namespace A188040

/-- `∪[A187970(n+1), A285078(n+1)]` -/
def P10600068134945830582.Spec : Prop :=
  ∀ n, (P10600068134945830582.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P1453131709336851372

`∪[A187977(n+1), A285078(n+1)]`
-/

namespace A188040.P1453131709336851372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P1453131709336851372

namespace A188040

/-- `∪[A187977(n+1), A285078(n+1)]` -/
def P1453131709336851372.Spec : Prop :=
  ∀ n, (P1453131709336851372.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P17932079916827865667

`∪[A188046(n+1), A285078(n+1)]`
-/

namespace A188040.P17932079916827865667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P17932079916827865667

namespace A188040

/-- `∪[A188046(n+1), A285078(n+1)]` -/
def P17932079916827865667.Spec : Prop :=
  ∀ n, (P17932079916827865667.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P14299574501282640531

`∪[A188046(n+2)-2, A188046(n+2)]`
-/

namespace A188040.P14299574501282640531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188046 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188046 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188040.P14299574501282640531

namespace A188040

/-- `∪[A188046(n+2)-2, A188046(n+2)]` -/
def P14299574501282640531.Spec : Prop :=
  ∀ n, (P14299574501282640531.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P2755953208103886192

`A003152(n+1)-A049472(A049472(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A188040

/-- `A003152(n+1)-A049472(A049472(n+1))` -/
def P2755953208103886192.Spec : Prop :=
  ∀ n, P2755953208103886192.a n = A188040 (n + 1)

theorem P2755953208103886192.correct : P2755953208103886192.Spec := by
  intro n
  simp only [A188040, Nat.add_sub_cancel]

end A188040

/-! ## A188040.P9955103021095716958

`A336109(A065475(n+1))`
-/

namespace A188040.P9955103021095716958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336109 (A065475 (n + 1)).toNat

end

end A188040.P9955103021095716958

namespace A188040

/-- `A336109(A065475(n+1))` -/
def P9955103021095716958.Spec : Prop :=
  ∀ n, P9955103021095716958.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P10091012359442117846

`A181440(A336109(n+2))`
-/

namespace A188040.P10091012359442117846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A336109 (n + 2)).toNat

end

end A188040.P10091012359442117846

namespace A188040

/-- `A181440(A336109(n+2))` -/
def P10091012359442117846.Spec : Prop :=
  ∀ n, P10091012359442117846.a n = A188040 (n + 1)

end A188040

/-! ## A188040.P2548483017826896932

`∑[runs[A352340(n+2)]]`
-/

namespace A188040.P2548483017826896932
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352340 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188040.P2548483017826896932

namespace A188040

/-- `∑[runs[A352340(n+2)]]` -/
def P2548483017826896932.Spec : Prop :=
  ∀ n, (P2548483017826896932.a n : ℤ) = A188040 (n + 1)

end A188040

/-! ## A188040.P13101771911070132129

`A049474(A285074(n+1))`
-/

namespace A188040.P13101771911070132129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049474 (A285074 (n + 1)).toNat

end

end A188040.P13101771911070132129

namespace A188040

/-- `A049474(A285074(n+1))` -/
def P13101771911070132129.Spec : Prop :=
  ∀ n, P13101771911070132129.a n = A188040 (n + 1)

end A188040

/-!
# A188041: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(2), k=3, [ ]=floor.

The programs for A188041, the canonical program `A188041.P15409242099086241299` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188041 has offset 1).

The definition of A188041 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188041.P1133136957539340344

`Δ[fp[A188043(n+1)]]`
-/

namespace A188041.P1133136957539340344
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188043 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188041.P1133136957539340344

namespace A188041

/-- `Δ[fp[A188043(n+1)]]` -/
def P1133136957539340344.Spec : Prop :=
  ∀ n, P1133136957539340344.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P13085786892395473705

`A187969(abs(4-n)+2)`
-/

namespace A188041.P13085786892395473705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187969 (|4 - (n : ℤ)| + 2).toNat

end

end A188041.P13085786892395473705

namespace A188041

/-- `A187969(abs(4-n)+2)` -/
def P13085786892395473705.Spec : Prop :=
  ∀ n, P13085786892395473705.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P18434545608501448390

`char[A187971(1+n)+2]`
-/

namespace A188041.P18434545608501448390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187971 (1 + n) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P18434545608501448390

namespace A188041

/-- `char[A187971(1+n)+2]` -/
def P18434545608501448390.Spec : Prop :=
  ∀ n, (P18434545608501448390.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P16020133860445312222

`char[A188043(1+n)-1]`
-/

namespace A188041.P16020133860445312222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188043 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P16020133860445312222

namespace A188041

/-- `char[A188043(1+n)-1]` -/
def P16020133860445312222.Spec : Prop :=
  ∀ n, (P16020133860445312222.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P14419637612725365110

`and(floor((n-2)*sqrt(8)), A327205(n))`
-/

namespace A188041.P14419637612725365110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊((n : ℤ) - 2 : ℝ) * Real.sqrt (8 : ℝ)⌋ (A327205 n)

end

end A188041.P14419637612725365110

namespace A188041

/-- `and(floor((n-2)*sqrt(8)), A327205(n))` -/
def P14419637612725365110.Spec : Prop :=
  ∀ n, P14419637612725365110.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P13707900643859447479

`ceil(Δ[A327222(floor((n-1)²/(n+1)))/2])`
-/

namespace A188041.P13707900643859447479
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327222 ⌊(((n : ℤ) - 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A188041.P13707900643859447479

namespace A188041

/-- `ceil(Δ[A327222(floor((n-1)²/(n+1)))/2])` -/
def P13707900643859447479.Spec : Prop :=
  ∀ n, P13707900643859447479.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P12762499984418543617

`char[A003152(n+1)+2*floor((n+1)/2*sqrt(2))+n+3]`
-/

namespace A188041.P12762499984418543617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1) + (2 * ⌊((n + 1 : ℚ) / 2 : ℝ) * Real.sqrt (2 : ℝ)⌋ + (n + 3 : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P12762499984418543617

namespace A188041

/-- `char[A003152(n+1)+2*floor((n+1)/2*sqrt(2))+n+3]` -/
def P12762499984418543617.Spec : Prop :=
  ∀ n, (P12762499984418543617.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P17497393962507137201

`char[A003151(A080755(n+1))]`
-/

namespace A188041.P17497393962507137201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (A080755 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P17497393962507137201

namespace A188041

/-- `char[A003151(A080755(n+1))]` -/
def P17497393962507137201.Spec : Prop :=
  ∀ n, (P17497393962507137201.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P17114616062337794355

`char[A003151(A003152(n+1)+1)]`
-/

namespace A188041.P17114616062337794355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (A003152 (n + 1) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P17114616062337794355

namespace A188041

/-- `char[A003151(A003152(n+1)+1)]` -/
def P17114616062337794355.Spec : Prop :=
  ∀ n, (P17114616062337794355.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P1335712104554507120

`char[A285078(A097509(n+1)+n)]`
-/

namespace A188041.P1335712104554507120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (A097509 (n + 1) + (n : ℤ)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188041.P1335712104554507120

namespace A188041

/-- `char[A285078(A097509(n+1)+n)]` -/
def P1335712104554507120.Spec : Prop :=
  ∀ n, (P1335712104554507120.a n : ℤ) = A188041 (n + 1)

end A188041

/-! ## A188041.P568909764837472899

`char[A285078(n+1)]*A188037(n+1)`
-/

namespace A188041.P568909764837472899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A188037 (n + 1)

end

end A188041.P568909764837472899

namespace A188041

/-- `char[A285078(n+1)]*A188037(n+1)` -/
def P568909764837472899.Spec : Prop :=
  ∀ n, P568909764837472899.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P13480451617801225882

`char[A285078(n+1)]*A188038(n+1)`
-/

namespace A188041.P13480451617801225882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A188038 (n + 1)

end

end A188041.P13480451617801225882

namespace A188041

/-- `char[A285078(n+1)]*A188038(n+1)` -/
def P13480451617801225882.Spec : Prop :=
  ∀ n, P13480451617801225882.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P10224582026226628037

`(1-A159684(n))*char[A285078(n+1)]`
-/

namespace A188041.P10224582026226628037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A159684 n) * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A188041.P10224582026226628037

namespace A188041

/-- `(1-A159684(n))*char[A285078(n+1)]` -/
def P10224582026226628037.Spec : Prop :=
  ∀ n, P10224582026226628037.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P120343487699478035

`and(char[A285078(n+1)], A006337(n+1))`
-/

namespace A188041.P120343487699478035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A006337 (n + 1))

end

end A188041.P120343487699478035

namespace A188041

/-- `and(char[A285078(n+1)], A006337(n+1))` -/
def P120343487699478035.Spec : Prop :=
  ∀ n, P120343487699478035.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P15409242099086241299

`A188037(n+1-2*A188037(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A188041

/-- `A188037(n+1-2*A188037(n+1))` -/
def P15409242099086241299.Spec : Prop :=
  ∀ n, P15409242099086241299.a n = A188041 (n + 1)

theorem P15409242099086241299.correct : P15409242099086241299.Spec := by
  intro n
  simp only [A188041, Nat.add_sub_cancel]

end A188041

/-! ## A188041.P14358125533063826094

`A188037(n+1)*A285076(A285076(n+1)+n)`
-/

namespace A188041.P14358125533063826094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188037 (n + 1) * A285076 (A285076 (n + 1) + (n : ℤ)).toNat

end

end A188041.P14358125533063826094

namespace A188041

/-- `A188037(n+1)*A285076(A285076(n+1)+n)` -/
def P14358125533063826094.Spec : Prop :=
  ∀ n, P14358125533063826094.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P11505318199233119166

`A144611(n+1)*A188044(n+2)`
-/

namespace A188041.P11505318199233119166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144611 (n + 1) * A188044 (n + 2)

end

end A188041.P11505318199233119166

namespace A188041

/-- `A144611(n+1)*A188044(n+2)` -/
def P11505318199233119166.Spec : Prop :=
  ∀ n, P11505318199233119166.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P2813075909662396601

`A188044(n+2)-A187972(n+1)*A188044(n+2)`
-/

namespace A188041.P2813075909662396601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188044 (n + 2) - A187972 (n + 1) * A188044 (n + 2)

end

end A188041.P2813075909662396601

namespace A188041

/-- `A188044(n+2)-A187972(n+1)*A188044(n+2)` -/
def P2813075909662396601.Spec : Prop :=
  ∀ n, P2813075909662396601.a n = A188041 (n + 1)

end A188041

/-! ## A188041.P17811543719736781034

`A187972(n+2)*A188044(n+1)*A188044(n+2)`
-/

namespace A188041.P17811543719736781034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187972 (n + 2) * A188044 (n + 1) * A188044 (n + 2)

end

end A188041.P17811543719736781034

namespace A188041

/-- `A187972(n+2)*A188044(n+1)*A188044(n+2)` -/
def P17811543719736781034.Spec : Prop :=
  ∀ n, P17811543719736781034.a n = A188041 (n + 1)

end A188041

/-!
# A188042: Positions of 0 in A188041; complement of A188043.

The programs for A188042, the canonical program `A188042.P11174273254364033033` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188042 has offset 1).

The definition of A188042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188042.P11174273254364033033

`comp[A187971(1+n)+2]+1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188042

/-- `comp[A187971(1+n)+2]+1` -/
def P11174273254364033033.Spec : Prop :=
  ∀ n, (P11174273254364033033.a n : ℤ) = A188042 (n + 1)

theorem P11174273254364033033.correct : P11174273254364033033.Spec := by
  intro n
  simp only [A188042, Nat.add_sub_cancel]

end A188042

/-! ## A188042.P8801052021307952988

`comp[A188043(1+n)-1]+1`
-/

namespace A188042.P8801052021307952988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188043 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188042.P8801052021307952988

namespace A188042

/-- `comp[A188043(1+n)-1]+1` -/
def P8801052021307952988.Spec : Prop :=
  ∀ n, (P8801052021307952988.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P9579405880523786957

`∑[char[A188043(n+1)-1-n]]+n+1`
-/

namespace A188042.P9579405880523786957
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188043 (n + 1) - 1 - (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A188042.P9579405880523786957

namespace A188042

/-- `∑[char[A188043(n+1)-1-n]]+n+1` -/
def P9579405880523786957.Spec : Prop :=
  ∀ n, (P9579405880523786957.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P3040321430857634528

`∪[A083088(n)+2, A083088(n)]`
-/

namespace A188042.P3040321430857634528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083088 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188042.P3040321430857634528

namespace A188042

/-- `∪[A083088(n)+2, A083088(n)]` -/
def P3040321430857634528.Spec : Prop :=
  ∀ n, (P3040321430857634528.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P15927070079469423706

`a(n-1)+A188041(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A188042.P15927070079469423706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A188041 (a (n - 1) + 1).toNat + 1)

end

end A188042.P15927070079469423706

namespace A188042

/-- `a(n-1)+A188041(a(n-1)+1)+1` -/
def P15927070079469423706.Spec : Prop :=
  ∀ n, P15927070079469423706.a n = A188042 (n + 1)

end A188042

/-! ## A188042.P1594196215297868778

`eq[1, A188041(n+1)+1]+1`
-/

namespace A188042.P1594196215297868778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188041 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A188042.P1594196215297868778

namespace A188042

/-- `eq[1, A188041(n+1)+1]+1` -/
def P1594196215297868778.Spec : Prop :=
  ∀ n, (P1594196215297868778.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P13234931332160957797

`eq[A188037(n+1), A188044(n+1)]`
-/

namespace A188042.P13234931332160957797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188044 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188042.P13234931332160957797

namespace A188042

/-- `eq[A188037(n+1), A188044(n+1)]` -/
def P13234931332160957797.Spec : Prop :=
  ∀ n, (P13234931332160957797.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P3129763002562281383

`record[n+1-A015833(n+1)*A188041(n+1)]`
-/

namespace A188042.P3129763002562281383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A015833 (n + 1) * A188041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188042.P3129763002562281383

namespace A188042

/-- `record[n+1-A015833(n+1)*A188041(n+1)]` -/
def P3129763002562281383.Spec : Prop :=
  ∀ n, P3129763002562281383.a n = A188042 (n + 1)

end A188042

/-! ## A188042.P13843528650549417573

`comp[(floor(n*(sqrt(2)+2)/2)+2)*A188297(n+1)]`
-/

namespace A188042.P13843528650549417573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℝ) * ((Real.sqrt (2 : ℝ) + 2) / 2)⌋ + 2) * A188297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188042.P13843528650549417573

namespace A188042

/-- `comp[(floor(n*(sqrt(2)+2)/2)+2)*A188297(n+1)]` -/
def P13843528650549417573.Spec : Prop :=
  ∀ n, (P13843528650549417573.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P14249826706751994457

`comp[A188297(n+1)*A285074(n+1)]`
-/

namespace A188042.P14249826706751994457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188297 (n + 1) * A285074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188042.P14249826706751994457

namespace A188042

/-- `comp[A188297(n+1)*A285074(n+1)]` -/
def P14249826706751994457.Spec : Prop :=
  ∀ n, (P14249826706751994457.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P9662738025666406062

`comp[A188297(n+1)*A285077(n+1)]`
-/

namespace A188042.P9662738025666406062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188297 (n + 1) * A285077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188042.P9662738025666406062

namespace A188042

/-- `comp[A188297(n+1)*A285077(n+1)]` -/
def P9662738025666406062.Spec : Prop :=
  ∀ n, (P9662738025666406062.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P4782682719516801804

`comp[(n+1)*A188041(n+1)]`
-/

namespace A188042.P4782682719516801804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188041 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188042.P4782682719516801804

namespace A188042

/-- `comp[(n+1)*A188041(n+1)]` -/
def P4782682719516801804.Spec : Prop :=
  ∀ n, (P4782682719516801804.a n : ℤ) = A188042 (n + 1)

end A188042

/-! ## A188042.P4900135684506633120

`record[floor(n/2)-A188321(n+1)]+1`
-/

namespace A188042.P4900135684506633120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - A188321 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A188042.P4900135684506633120

namespace A188042

/-- `record[floor(n/2)-A188321(n+1)]+1` -/
def P4900135684506633120.Spec : Prop :=
  ∀ n, P4900135684506633120.a n = A188042 (n + 1)

end A188042

/-!
# A188043: Positions of 1 in A188041; complement of A188042.

The programs for A188043, the canonical program `A188043.P3652689777073238464` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188043 has offset 1).

The definition of A188043 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188043.P3652689777073238464

`ceil((n+1)/(2-sqrt(2)))+2*floor((n+1)/2*sqrt(2))+n+3`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188043

/-- `ceil((n+1)/(2-sqrt(2)))+2*floor((n+1)/2*sqrt(2))+n+3` -/
def P3652689777073238464.Spec : Prop :=
  ∀ n, P3652689777073238464.a n = A188043 (n + 1)

theorem P3652689777073238464.correct : P3652689777073238464.Spec := by
  intro n
  simp only [A188043, Nat.add_sub_cancel]

end A188043

/-! ## A188043.P9411753213458654970

`∑[6/(char[A001952(n+1)]+1)-1]`
-/

namespace A188043.P9411753213458654970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 / (((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℚ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188043.P9411753213458654970

namespace A188043

/-- `∑[6/(char[A001952(n+1)]+1)-1]` -/
def P9411753213458654970.Spec : Prop :=
  ∀ n, P9411753213458654970.a n = (A188043 (n + 1) : ℚ)

end A188043

/-! ## A188043.P17228855415088327368

`∑[Δ[A285074(1+n)]²+1]`
-/

namespace A188043.P17228855415088327368
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285074 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188043.P17228855415088327368

namespace A188043

/-- `∑[Δ[A285074(1+n)]²+1]` -/
def P17228855415088327368.Spec : Prop :=
  ∀ n, P17228855415088327368.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P13974433662034023195

`A026253(A080755(n+1))`
-/

namespace A188043.P13974433662034023195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026253 (A080755 (n + 1)).toNat

end

end A188043.P13974433662034023195

namespace A188043

/-- `A026253(A080755(n+1))` -/
def P13974433662034023195.Spec : Prop :=
  ∀ n, P13974433662034023195.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P13765518586569481337

`A080754(A003152(n+1)+1)`
-/

namespace A188043.P13765518586569481337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (A003152 (n + 1) + 1).toNat

end

end A188043.P13765518586569481337

namespace A188043

/-- `A080754(A003152(n+1)+1)` -/
def P13765518586569481337.Spec : Prop :=
  ∀ n, P13765518586569481337.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P430306409390607845

`∩[A080754(n+1)+2, A080754(n+1)]`
-/

namespace A188043.P430306409390607845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188043.P430306409390607845

namespace A188043

/-- `∩[A080754(n+1)+2, A080754(n+1)]` -/
def P430306409390607845.Spec : Prop :=
  ∀ n, (P430306409390607845.a n : ℤ) = A188043 (n + 1)

end A188043

/-! ## A188043.P17122974922203781308

`∩[A285078(n+1)+1, A327257(n+1)]`
-/

namespace A188043.P17122974922203781308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327257 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188043.P17122974922203781308

namespace A188043

/-- `∩[A285078(n+1)+1, A327257(n+1)]` -/
def P17122974922203781308.Spec : Prop :=
  ∀ n, (P17122974922203781308.a n : ℤ) = A188043 (n + 1)

end A188043

/-! ## A188043.P1799137015700855334

`A003152(A188299(n+1))`
-/

namespace A188043.P1799137015700855334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (A188299 (n + 1)).toNat

end

end A188043.P1799137015700855334

namespace A188043

/-- `A003152(A188299(n+1))` -/
def P1799137015700855334.Spec : Prop :=
  ∀ n, P1799137015700855334.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P14838996960379670467

`A285077(A188376(n+1)+2)`
-/

namespace A188043.P14838996960379670467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285077 (A188376 (n + 1) + 2).toNat

end

end A188043.P14838996960379670467

namespace A188043

/-- `A285077(A188376(n+1)+2)` -/
def P14838996960379670467.Spec : Prop :=
  ∀ n, P14838996960379670467.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P4225534112166429991

`A285074(A285074(n+2)+A049472(n+1))`
-/

namespace A188043.P4225534112166429991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285074 (A285074 (n + 2) + A049472 (n + 1)).toNat

end

end A188043.P4225534112166429991

namespace A188043

/-- `A285074(A285074(n+2)+A049472(n+1))` -/
def P4225534112166429991.Spec : Prop :=
  ∀ n, P4225534112166429991.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P15302102070417472278

`A009005(A187971(n+1))`
-/

namespace A188043.P15302102070417472278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009005 (A187971 (n + 1)).toNat

end

end A188043.P15302102070417472278

namespace A188043

/-- `A009005(A187971(n+1))` -/
def P15302102070417472278.Spec : Prop :=
  ∀ n, P15302102070417472278.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P11917993344663522820

`filter[A103838(n), A188041(#)]`
-/

namespace A188043.P11917993344663522820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103838 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P11917993344663522820

namespace A188043

/-- `filter[A103838(n), A188041(#)]` -/
def P11917993344663522820.Spec : Prop :=
  ∀ n, P11917993344663522820.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P8316188332637749162

`filter[A116966(n), A188041(#)]`
-/

namespace A188043.P8316188332637749162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P8316188332637749162

namespace A188043

/-- `filter[A116966(n), A188041(#)]` -/
def P8316188332637749162.Spec : Prop :=
  ∀ n, P8316188332637749162.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P2002238793923679719

`filter[A344180(n), A188041(#)]`
-/

namespace A188043.P2002238793923679719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P2002238793923679719

namespace A188043

/-- `filter[A344180(n), A188041(#)]` -/
def P2002238793923679719.Spec : Prop :=
  ∀ n, P2002238793923679719.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P12396063809534120944

`filter[A003152(n+1), A188041(#)]`
-/

namespace A188043.P12396063809534120944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P12396063809534120944

namespace A188043

/-- `filter[A003152(n+1), A188041(#)]` -/
def P12396063809534120944.Spec : Prop :=
  ∀ n, P12396063809534120944.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P9852870822123780389

`filter[A003619(n+1), A188041(#)]`
-/

namespace A188043.P9852870822123780389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P9852870822123780389

namespace A188043

/-- `filter[A003619(n+1), A188041(#)]` -/
def P9852870822123780389.Spec : Prop :=
  ∀ n, P9852870822123780389.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P3901330074854163735

`filter[A014681(n+1), A188041(#)]`
-/

namespace A188043.P3901330074854163735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P3901330074854163735

namespace A188043

/-- `filter[A014681(n+1), A188041(#)]` -/
def P3901330074854163735.Spec : Prop :=
  ∀ n, P3901330074854163735.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P6533371339675213735

`filter[A026253(n+1), A188041(#)]`
-/

namespace A188043.P6533371339675213735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P6533371339675213735

namespace A188043

/-- `filter[A026253(n+1), A188041(#)]` -/
def P6533371339675213735.Spec : Prop :=
  ∀ n, P6533371339675213735.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P12024780161056432960

`filter[A054027(n+1), A188041(#)]`
-/

namespace A188043.P12024780161056432960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P12024780161056432960

namespace A188043

/-- `filter[A054027(n+1), A188041(#)]` -/
def P12024780161056432960.Spec : Prop :=
  ∀ n, P12024780161056432960.a n = A188043 (n + 1)

end A188043

/-! ## A188043.P5195350028768621818

`filter[A305980(n+1), A188041(#)]`
-/

namespace A188043.P5195350028768621818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188041 (f1 j).toNat = 1) n)

end

end A188043.P5195350028768621818

namespace A188043

/-- `filter[A305980(n+1), A188041(#)]` -/
def P5195350028768621818.Spec : Prop :=
  ∀ n, P5195350028768621818.a n = A188043 (n + 1)

end A188043

/-!
# A188044: a(n) = [n*r] - [k*r] - [n*r-k*r], where r=sqrt(2), k=4, [ ]=floor.

The programs for A188044, the canonical program `A188044.P4047038708681566993` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188044 has offset 1).

The definition of A188044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188044.P6972719187482156196

`Δ[fp[A188046(n+1)]]`
-/

namespace A188044.P6972719187482156196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188046 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188044.P6972719187482156196

namespace A188044

/-- `Δ[fp[A188046(n+1)]]` -/
def P6972719187482156196.Spec : Prop :=
  ∀ n, P6972719187482156196.a n = A188044 (n + 1)

end A188044

/-! ## A188044.P5521744170290479791

`1-char[A188045(1+n)-1]`
-/

namespace A188044.P5521744170290479791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188045 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A188044.P5521744170290479791

namespace A188044

/-- `1-char[A188045(1+n)-1]` -/
def P5521744170290479791.Spec : Prop :=
  ∀ n, P5521744170290479791.a n = A188044 (n + 1)

end A188044

/-! ## A188044.P4047038708681566993

`and(1, Δ[n-A187969(a(n-1)+1)])` with `a(0)=2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188044

/-- `and(1, Δ[n-A187969(a(n-1)+1)])` -/
def P4047038708681566993.Spec : Prop :=
  ∀ n, P4047038708681566993.a n = A188044 (n + 1)

theorem P4047038708681566993.correct : P4047038708681566993.Spec := by
  intro n
  simp only [A188044, Nat.add_sub_cancel]

end A188044

/-! ## A188044.P13309868793788527988

`char[4*A144611(n)+n]`
-/

namespace A188044.P13309868793788527988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A144611 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188044.P13309868793788527988

namespace A188044

/-- `char[4*A144611(n)+n]` -/
def P13309868793788527988.Spec : Prop :=
  ∀ n, (P13309868793788527988.a n : ℤ) = A188044 (n + 1)

end A188044

/-! ## A188044.P1029325024962022780

`char[4*char[A003152(n+1)]+n]`
-/

namespace A188044.P1029325024962022780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A188044.P1029325024962022780

namespace A188044

/-- `char[4*char[A003152(n+1)]+n]` -/
def P1029325024962022780.Spec : Prop :=
  ∀ n, (P1029325024962022780.a n : ℤ) = A188044 (n + 1)

end A188044

/-! ## A188044.P9705612201035219589

`A286665(A286666(n+1)-10%A000040(n+1)+1)`
-/

namespace A188044.P9705612201035219589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286665 (A286666 (n + 1) - Int.tmod 10 (A000040 (n + 1)) + 1).toNat

end

end A188044.P9705612201035219589

namespace A188044

/-- `A286665(A286666(n+1)-10%A000040(n+1)+1)` -/
def P9705612201035219589.Spec : Prop :=
  ∀ n, P9705612201035219589.a n = A188044 (n + 1)

end A188044

/-! ## A188044.P14510759637534975515

`A008683(Δ[A352339(n)])`
-/

namespace A188044.P14510759637534975515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352339 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (f1 (n + 1) - f1 n).toNat

end

end A188044.P14510759637534975515

namespace A188044

/-- `A008683(Δ[A352339(n)])` -/
def P14510759637534975515.Spec : Prop :=
  ∀ n, P14510759637534975515.a n = A188044 (n + 1)

end A188044

/-! ## A188044.P17073117884542806458

`A285076(A003056((n+3)²)+n+1)`
-/

namespace A188044.P17073117884542806458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285076 (A003056 ((n + 3) ^ 2) + (n : ℤ) + 1).toNat

end

end A188044.P17073117884542806458

namespace A188044

/-- `A285076(A003056((n+3)²)+n+1)` -/
def P17073117884542806458.Spec : Prop :=
  ∀ n, P17073117884542806458.a n = A188044 (n + 1)

end A188044

/-! ## A188044.P5440050382121732521

`A057211(A087058(n+1))`
-/

namespace A188044.P5440050382121732521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057211 (A087058 (n + 1)).toNat

end

end A188044.P5440050382121732521

namespace A188044

/-- `A057211(A087058(n+1))` -/
def P5440050382121732521.Spec : Prop :=
  ∀ n, P5440050382121732521.a n = A188044 (n + 1)

end A188044

/-!
# A188045: Positions of 0 in A188044; complement of A188046.

The programs for A188045, the canonical program `A188045.P18393744390427798970` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188045 has offset 1).

The definition of A188045 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188045.P2173380464772050575

`A336109(n+1)+A188298(n+1)`
-/

namespace A188045.P2173380464772050575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336109 (n + 1) + A188298 (n + 1)

end

end A188045.P2173380464772050575

namespace A188045

/-- `A336109(n+1)+A188298(n+1)` -/
def P2173380464772050575.Spec : Prop :=
  ∀ n, P2173380464772050575.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P6297649706253172010

`A004526(n)+2*A336109(n+1)`
-/

namespace A188045.P6297649706253172010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + 2 * A336109 (n + 1)

end

end A188045.P6297649706253172010

namespace A188045

/-- `A004526(n)+2*A336109(n+1)` -/
def P6297649706253172010.Spec : Prop :=
  ∀ n, P6297649706253172010.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P18393744390427798970

`2*A188298(n+1)-A004526(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188045

/-- `2*A188298(n+1)-A004526(n)` -/
def P18393744390427798970.Spec : Prop :=
  ∀ n, P18393744390427798970.a n = A188045 (n + 1)

theorem P18393744390427798970.correct : P18393744390427798970.Spec := by
  intro n
  simp only [A188045, Nat.add_sub_cancel]

end A188045

/-! ## A188045.P16297000267276729027

`∪[A188039(n+1)+2, A188039(n+1)]`
-/

namespace A188045.P16297000267276729027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188045.P16297000267276729027

namespace A188045

/-- `∪[A188039(n+1)+2, A188039(n+1)]` -/
def P16297000267276729027.Spec : Prop :=
  ∀ n, (P16297000267276729027.a n : ℤ) = A188045 (n + 1)

end A188045

/-! ## A188045.P13815799541350142029

`A008619(n)+A005408(A188298(n+1)-A008619(n))`
-/

namespace A188045.P13815799541350142029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + A005408 (A188298 (n + 1) - A008619 n).toNat

end

end A188045.P13815799541350142029

namespace A188045

/-- `A008619(n)+A005408(A188298(n+1)-A008619(n))` -/
def P13815799541350142029.Spec : Prop :=
  ∀ n, P13815799541350142029.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P10765882537480117599

`A003151(A336109(n+1))`
-/

namespace A188045.P10765882537480117599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (A336109 (n + 1)).toNat

end

end A188045.P10765882537480117599

namespace A188045

/-- `A003151(A336109(n+1))` -/
def P10765882537480117599.Spec : Prop :=
  ∀ n, P10765882537480117599.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P5865485944582825715

`A005843(A188298(n+1)-A004526(n))+A004526(n)`
-/

namespace A188045.P5865485944582825715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A188298 (n + 1) - A004526 n).toNat + A004526 n

end

end A188045.P5865485944582825715

namespace A188045

/-- `A005843(A188298(n+1)-A004526(n))+A004526(n)` -/
def P5865485944582825715.Spec : Prop :=
  ∀ n, P5865485944582825715.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P13120792790031165985

`A080755(A188298(n+1))`
-/

namespace A188045.P13120792790031165985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080755 (A188298 (n + 1)).toNat

end

end A188045.P13120792790031165985

namespace A188045

/-- `A080755(A188298(n+1))` -/
def P13120792790031165985.Spec : Prop :=
  ∀ n, P13120792790031165985.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P3421952146294636000

`A005843(A188298(n+1))-A004526(n)`
-/

namespace A188045.P3421952146294636000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A188298 (n + 1)).toNat - A004526 n

end

end A188045.P3421952146294636000

namespace A188045

/-- `A005843(A188298(n+1))-A004526(n)` -/
def P3421952146294636000.Spec : Prop :=
  ∀ n, P3421952146294636000.a n = A188045 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3421952146294636000.correct : P3421952146294636000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188045] [A188045.P3421952146294636000.a, A188045.P18393744390427798970.a] [A004526, A004526.P10084182425416171735.a, A005843, A005843.P3167286115683555970.a, A188298, A188298.P9941952907407986934.a, A001951, A001951.P3206377842744091648.a, A000196, A000196.P15434771586934192083.a]

end A188045

/-! ## A188045.P2093190052794118071

`A005408(A188298(n+1))-A008619(n)`
-/

namespace A188045.P2093190052794118071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A188298 (n + 1)).toNat - A008619 n

end

end A188045.P2093190052794118071

namespace A188045

/-- `A005408(A188298(n+1))-A008619(n)` -/
def P2093190052794118071.Spec : Prop :=
  ∀ n, P2093190052794118071.a n = A188045 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2093190052794118071.correct : P2093190052794118071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188045] [A188045.P2093190052794118071.a, A188045.P18393744390427798970.a] [A004526, A004526.P10084182425416171735.a, A005408, A005408.P17437947328870227736.a, A008619, A008619.P16053834178911111118.a, A188298, A188298.P9941952907407986934.a, A001951, A001951.P3206377842744091648.a, A000196, A000196.P15434771586934192083.a]

end A188045

/-! ## A188045.P17204887510029335529

`comp[A188046(n+1)-2]+2`
-/

namespace A188045.P17204887510029335529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188046 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A188045.P17204887510029335529

namespace A188045

/-- `comp[A188046(n+1)-2]+2` -/
def P17204887510029335529.Spec : Prop :=
  ∀ n, (P17204887510029335529.a n : ℤ) = A188045 (n + 1)

end A188045

/-! ## A188045.P6809746115401775861

`A188040(2*A336109(n+1))-1`
-/

namespace A188045.P6809746115401775861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188040 (2 * A336109 (n + 1)).toNat - 1

end

end A188045.P6809746115401775861

namespace A188045

/-- `A188040(2*A336109(n+1))-1` -/
def P6809746115401775861.Spec : Prop :=
  ∀ n, P6809746115401775861.a n = A188045 (n + 1)

end A188045

/-! ## A188045.P5117753014866202229

`lt[A188044(n+1), 1]+1`
-/

namespace A188045.P5117753014866202229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188044 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A188045.P5117753014866202229

namespace A188045

/-- `lt[A188044(n+1), 1]+1` -/
def P5117753014866202229.Spec : Prop :=
  ∀ n, (P5117753014866202229.a n : ℤ) = A188045 (n + 1)

end A188045

/-! ## A188045.P5982848048753884770

`eq[2, A188044(n+2)+2]+2`
-/

namespace A188045.P5982848048753884770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188044 (n + 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A188045.P5982848048753884770

namespace A188045

/-- `eq[2, A188044(n+2)+2]+2` -/
def P5982848048753884770.Spec : Prop :=
  ∀ n, (P5982848048753884770.a n : ℤ) = A188045 (n + 1)

end A188045

/-! ## A188045.P15123665506402390574

`comp[4*A144611(n)+n]+1`
-/

namespace A188045.P15123665506402390574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A144611 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188045.P15123665506402390574

namespace A188045

/-- `comp[4*A144611(n)+n]+1` -/
def P15123665506402390574.Spec : Prop :=
  ∀ n, (P15123665506402390574.a n : ℤ) = A188045 (n + 1)

end A188045

/-!
# A188046: Positions of 1 in A188044; complement of A188045.

The programs for A188046, the canonical program `A188046.P2805480995859068982` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188046 has offset 1).

The definition of A188046 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188046.P5570935934725322676

`comp[A188045(n+1)-1]+1`
-/

namespace A188046.P5570935934725322676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188045 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188046.P5570935934725322676

namespace A188046

/-- `comp[A188045(n+1)-1]+1` -/
def P5570935934725322676.Spec : Prop :=
  ∀ n, (P5570935934725322676.a n : ℤ) = A188046 (n + 1)

end A188046

/-! ## A188046.P2805480995859068982

`∪[A003152(n+1), A285078(n+1)+2]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188046

/-- `∪[A003152(n+1), A285078(n+1)+2]` -/
def P2805480995859068982.Spec : Prop :=
  ∀ n, (P2805480995859068982.a n : ℤ) = A188046 (n + 1)

theorem P2805480995859068982.correct : P2805480995859068982.Spec := by
  intro n
  simp only [A188046, Nat.add_sub_cancel]

end A188046

/-! ## A188046.P16676402448491835766

`∪[A187977(n+1), A285078(n+1)+2]`
-/

namespace A188046.P16676402448491835766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285078 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188046.P16676402448491835766

namespace A188046

/-- `∪[A187977(n+1), A285078(n+1)+2]` -/
def P16676402448491835766.Spec : Prop :=
  ∀ n, (P16676402448491835766.a n : ℤ) = A188046 (n + 1)

end A188046

/-! ## A188046.P17541042648256547072

`A188040(round((a(n-1)+n)/2)+1)` with `a(0)=1`
-/

namespace A188046.P17541042648256547072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188040 (SequenceMachineLib.roundAway ((a (n - 1) + (n : ℤ) : ℚ) / 2) + 1).toNat

end

end A188046.P17541042648256547072

namespace A188046

/-- `A188040(round((a(n-1)+n)/2)+1)` -/
def P17541042648256547072.Spec : Prop :=
  ∀ n, P17541042648256547072.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P18444492649742768712

`eq[1, A188044(n+1)]+1`
-/

namespace A188046.P18444492649742768712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188044 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A188046.P18444492649742768712

namespace A188046

/-- `eq[1, A188044(n+1)]+1` -/
def P18444492649742768712.Spec : Prop :=
  ∀ n, (P18444492649742768712.a n : ℤ) = A188046 (n + 1)

end A188046

/-! ## A188046.P13019439656376219071

`a(n-1)+2-A188044(a(n-1)+1)` with `a(0)=1`
-/

namespace A188046.P13019439656376219071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 - A188044 (a (n - 1) + 1).toNat

end

end A188046.P13019439656376219071

namespace A188046

/-- `a(n-1)+2-A188044(a(n-1)+1)` -/
def P13019439656376219071.Spec : Prop :=
  ∀ n, P13019439656376219071.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P2499326669889819317

`filter[A187970(n+1), A188044(#)]`
-/

namespace A188046.P2499326669889819317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187970 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188044 (f1 j).toNat = 1) n)

end

end A188046.P2499326669889819317

namespace A188046

/-- `filter[A187970(n+1), A188044(#)]` -/
def P2499326669889819317.Spec : Prop :=
  ∀ n, P2499326669889819317.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P7343034265261295562

`filter[A188040(n+1), A188044(#)]`
-/

namespace A188046.P7343034265261295562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188044 (f1 j).toNat = 1) n)

end

end A188046.P7343034265261295562

namespace A188046

/-- `filter[A188040(n+1), A188044(#)]` -/
def P7343034265261295562.Spec : Prop :=
  ∀ n, P7343034265261295562.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P5814346605472921095

`filter[A188320(n+1), A188044(#)]`
-/

namespace A188046.P5814346605472921095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188044 (f1 j).toNat = 1) n)

end

end A188046.P5814346605472921095

namespace A188046

/-- `filter[A188320(n+1), A188044(#)]` -/
def P5814346605472921095.Spec : Prop :=
  ∀ n, P5814346605472921095.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P13660449772175986925

`record[A038722(A038722(n+1))*A188044(n+1)]`
-/

namespace A188046.P13660449772175986925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A038722 (n + 1)).toNat * A188044 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188046.P13660449772175986925

namespace A188046

/-- `record[A038722(A038722(n+1))*A188044(n+1)]` -/
def P13660449772175986925.Spec : Prop :=
  ∀ n, P13660449772175986925.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P1743588671455177828

`record[A008619(n)*A188044(A008619(n))]`
-/

namespace A188046.P1743588671455177828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n * A188044 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188046.P1743588671455177828

namespace A188046

/-- `record[A008619(n)*A188044(A008619(n))]` -/
def P1743588671455177828.Spec : Prop :=
  ∀ n, P1743588671455177828.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P17863351113867194647

`record[A121828(n+1)*A188044(A121828(n+1))]`
-/

namespace A188046.P17863351113867194647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121828 (n + 1) * A188044 (A121828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188046.P17863351113867194647

namespace A188046

/-- `record[A121828(n+1)*A188044(A121828(n+1))]` -/
def P17863351113867194647.Spec : Prop :=
  ∀ n, P17863351113867194647.a n = A188046 (n + 1)

end A188046

/-! ## A188046.P14868381024830800369

`filter[A026252(n+1), A188044(#)]`
-/

namespace A188046.P14868381024830800369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188044 (f1 j).toNat = 1) n)

end

end A188046.P14868381024830800369

namespace A188046

/-- `filter[A026252(n+1), A188044(#)]` -/
def P14868381024830800369.Spec : Prop :=
  ∀ n, P14868381024830800369.a n = A188046 (n + 1)

end A188046

/-!
# A188047: Numbers k such that k^k-1 and k^k+1 are squarefree.

The programs for A188047, there is no canonical definition to state claims against.
-/

/-! ## A188047.P14903272512250982031

`∩[A184966(n+1), A184967(n+1)]`
-/

namespace A188047.P14903272512250982031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188047.P14903272512250982031

/-! ## A188047.P5509303300070076634

`∑[A054541(A324934(n+2)+A080039(n))]`
-/

namespace A188047.P5509303300070076634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (A324934 (n + 2) + A080039 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188047.P5509303300070076634

/-! ## A188047.P9735330888510459497

`A008996(n+2)-A034947(A000081(n+2))`
-/

namespace A188047.P9735330888510459497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008996 (n + 2) - A034947 (A000081 (n + 2)).toNat

end

end A188047.P9735330888510459497

/-! ## A188047.P8724311728876438257

`∑[A000005(A108492(n)+4)]`
-/

namespace A188047.P8724311728876438257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A108492 n + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188047.P8724311728876438257

/-! ## A188047.P8546116140260012911

`∑[A000005(∑[A062860(2*(n+1))])]`
-/

namespace A188047.P8546116140260012911
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062860 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188047.P8546116140260012911

/-!
# A188048: Expansion of (1 - x^2)/(1 - 3*x^2 - x^3).

The programs for A188048, the canonical program `A188048.P15387653882527825682` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188048 has offset 0).

The definition of A188048 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-3x^2-x^3))` (program `A188048.P15387653882527825682`, by `A188048.P15387653882527825682.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A188048.P15387653882527825682

`ogf((1-x^2)/(1-3x^2-x^3))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188048

/-- `ogf((1-x^2)/(1-3x^2-x^3))` -/
def P15387653882527825682.Spec : Prop :=
  ∀ n, P15387653882527825682.a n = A188048 n

theorem P15387653882527825682.correct : P15387653882527825682.Spec := by
  intro n
  simp only [A188048]

end A188048

/-! ## A188048.P1634462083625497707

`3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A188048.P1634462083625497707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  3 * a (n - 2) + a (n - 3)

end

end A188048.P1634462083625497707

namespace A188048

/-- `3*a(n-2)+a(n-3)` -/
def P1634462083625497707.Spec : Prop :=
  ∀ n, (P1634462083625497707.a n : ℤ) = A188048 n

/-- Found by the tactic `generating_function`. -/
theorem P1634462083625497707.correct : P1634462083625497707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P1634462083625497707.a, A188048.P15387653882527825682.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188048

/-! ## A188048.P15563908439700615548

`A187497(3*n+1)`
-/

namespace A188048.P15563908439700615548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187497 (3 * n + 1)

end

end A188048.P15563908439700615548

namespace A188048

/-- `A187497(3*n+1)` -/
def P15563908439700615548.Spec : Prop :=
  ∀ n, P15563908439700615548.a n = A188048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15563908439700615548.correct : P15563908439700615548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188048] [A188048.P15563908439700615548.a, A188048.P15387653882527825682.a] [A187497, A187497.P5167370357762348075.a]

end A188048

/-! ## A188048.P5322114304091647957

`4*a(n-2)-(a(n-2)-a(n-3))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A188048.P5322114304091647957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  4 * a (n - 2) - (a (n - 2) - a (n - 3))

end

end A188048.P5322114304091647957

namespace A188048

/-- `4*a(n-2)-(a(n-2)-a(n-3))` -/
def P5322114304091647957.Spec : Prop :=
  ∀ n, P5322114304091647957.a n = A188048 n

/-- Found by the tactic `generating_function`. -/
theorem P5322114304091647957.correct : P5322114304091647957.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P5322114304091647957.a, A188048.P15387653882527825682.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188048

/-! ## A188048.P5171814382557561422

`a(n-2)+a(n-2)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A188048.P5171814382557561422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + a (n - 3)))

end

end A188048.P5171814382557561422

namespace A188048

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-3)` -/
def P5171814382557561422.Spec : Prop :=
  ∀ n, (P5171814382557561422.a n : ℤ) = A188048 n

/-- Found by the tactic `generating_function`. -/
theorem P5171814382557561422.correct : P5171814382557561422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P5171814382557561422.a, A188048.P15387653882527825682.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188048

/-! ## A188048.P8259147743233936201

`Δ[A188022(n)]`
-/

namespace A188048.P8259147743233936201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188022 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188048.P8259147743233936201

namespace A188048

/-- `Δ[A188022(n)]` -/
def P8259147743233936201.Spec : Prop :=
  ∀ n, P8259147743233936201.a n = A188048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8259147743233936201.correct : P8259147743233936201.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P8259147743233936201.f1, A188048.P8259147743233936201.a, A188048.P15387653882527825682.a, A188022, A188022.P8007241463055667073.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188048

/-! ## A188048.P10960326444980624673

`A188022(n+1)-A188022(n)`
-/

namespace A188048.P10960326444980624673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188022 (n + 1) - A188022 n

end

end A188048.P10960326444980624673

namespace A188048

/-- `A188022(n+1)-A188022(n)` -/
def P10960326444980624673.Spec : Prop :=
  ∀ n, P10960326444980624673.a n = A188048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10960326444980624673.correct : P10960326444980624673.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P10960326444980624673.a, A188048.P15387653882527825682.a, A188022, A188022.P8007241463055667073.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 1] [1, 0, -3, -1] [1] [1, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188048

/-! ## A188048.P9628768295392366725

`Δ[Δ[A061551(n)]]`
-/

namespace A188048.P9628768295392366725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061551 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188048.P9628768295392366725

namespace A188048

/-- `Δ[Δ[A061551(n)]]` -/
def P9628768295392366725.Spec : Prop :=
  ∀ n, P9628768295392366725.a n = A188048 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9628768295392366725.correct : P9628768295392366725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188048, Nat.add_sub_cancel, A188048.P9628768295392366725.f2, A188048.P9628768295392366725.f1, A188048.P9628768295392366725.a, A188048.P15387653882527825682.a, A061551, A061551.P15914493708777200643.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1] [1, 0, -3, -1] [1, -1, -3, 2, 1] [1, -1, -6, 4, 11, -3, -5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188048

/-! ## A188048.P10059210980032330221

`abs(A215664(n)/3)`
-/

namespace A188048.P10059210980032330221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A215664 n : ℚ) / 3|

end

end A188048.P10059210980032330221

namespace A188048

/-- `abs(A215664(n)/3)` -/
def P10059210980032330221.Spec : Prop :=
  ∀ n, P10059210980032330221.a n = (A188048 n : ℚ)

end A188048

/-! ## A188048.P995527704268062381

`floor(A094649(n)/3)`
-/

namespace A188048.P995527704268062381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A094649 n : ℚ) / 3⌋

end

end A188048.P995527704268062381

namespace A188048

/-- `floor(A094649(n)/3)` -/
def P995527704268062381.Spec : Prop :=
  ∀ n, P995527704268062381.a n = A188048 n

end A188048

/-! ## A188048.P6794006908777521142

`A215664(n)/A174971(n)`
-/

namespace A188048.P6794006908777521142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215664 n : ℚ) / (A174971 n : ℚ)

end

end A188048.P6794006908777521142

namespace A188048

/-- `A215664(n)/A174971(n)` -/
def P6794006908777521142.Spec : Prop :=
  ∀ n, P6794006908777521142.a n = (A188048 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6794006908777521142.correct : P6794006908777521142.Spec := by
  sequence_tactic Tactics.window7_closers_references [A188048] [A188048.P6794006908777521142.a, A188048.P15387653882527825682.a] [A174971, A174971.P17313138148612007809.a, A215664, A215664.P3254738772426812652.a]

end A188048

/-! ## A188048.P958137414654290450

`∑{#}[n, (-1)^(n-#)*C(n, #)*A147704(#)]`
-/

namespace A188048.P958137414654290450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A147704 k : ℚ)

end

end A188048.P958137414654290450

namespace A188048

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A147704(#)]` -/
def P958137414654290450.Spec : Prop :=
  ∀ n, P958137414654290450.a n = (A188048 n : ℚ)

end A188048

/-!
# A188050: a(n) = A016755(n) - A001845(n).

The programs for A188050, the canonical program `A188050.P2437867071037647755` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188050 has offset 0).

The definition of A188050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188050.P14056674870894654317

`ogf((20x+20x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A188050.P14056674870894654317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 20, 20] [1, -4, 6, -4, 1] n

end

end A188050.P14056674870894654317

namespace A188050

/-- `ogf((20x+20x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P14056674870894654317.Spec : Prop :=
  ∀ n, P14056674870894654317.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14056674870894654317.correct : P14056674870894654317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P14056674870894654317.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a]

end A188050

/-! ## A188050.P9905047676319896381

`10/3*n*(n+1)*(2*n+1)`
-/

namespace A188050.P9905047676319896381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) / 3 * (n : ℚ) * (n + 1 : ℚ) * (2 * n + 1 : ℚ)

end

end A188050.P9905047676319896381

namespace A188050

/-- `10/3*n*(n+1)*(2*n+1)` -/
def P9905047676319896381.Spec : Prop :=
  ∀ n, P9905047676319896381.a n = (A188050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9905047676319896381.correct : P9905047676319896381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P9905047676319896381.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a]

end A188050

/-! ## A188050.P2437867071037647755

`A016755(n)-A001845(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188050

/-- `A016755(n)-A001845(n)` -/
def P2437867071037647755.Spec : Prop :=
  ∀ n, P2437867071037647755.a n = A188050 n

theorem P2437867071037647755.correct : P2437867071037647755.Spec := by
  intro n
  simp only [A188050]

end A188050

/-! ## A188050.P18378059381322437802

`∑[lcm(2, 20*n²)]`
-/

namespace A188050.P18378059381322437802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (20 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P18378059381322437802

namespace A188050

/-- `∑[lcm(2, 20*n²)]` -/
def P18378059381322437802.Spec : Prop :=
  ∀ n, (P18378059381322437802.a n : ℤ) = A188050 n

end A188050

/-! ## A188050.P14112569890568820662

`5*C(2*(n+1), 3)`
-/

namespace A188050.P14112569890568820662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose (2 * (n + 1)) 3

end

end A188050.P14112569890568820662

namespace A188050

/-- `5*C(2*(n+1), 3)` -/
def P14112569890568820662.Spec : Prop :=
  ∀ n, (P14112569890568820662.a n : ℤ) = A188050 n

end A188050

/-! ## A188050.P1487188306987071363

`a(n-1)+20*n²` with `a(0)=0`
-/

namespace A188050.P1487188306987071363
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 20 * n ^ 2

end

end A188050.P1487188306987071363

namespace A188050

/-- `a(n-1)+20*n²` -/
def P1487188306987071363.Spec : Prop :=
  ∀ n, (P1487188306987071363.a n : ℤ) = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1487188306987071363.correct : P1487188306987071363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P1487188306987071363.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a]

end A188050

/-! ## A188050.P2744353009887281125

`5*∑[∑[a(n-1)+8]]` with `a(0)=0, a(1)=4`
-/

namespace A188050.P2744353009887281125
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A188050.P2744353009887281125

namespace A188050

/-- `5*∑[∑[a(n-1)+8]]` -/
def P2744353009887281125.Spec : Prop :=
  ∀ n, (P2744353009887281125.a n : ℤ) = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2744353009887281125.correct : P2744353009887281125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P2744353009887281125.f2, A188050.P2744353009887281125.f1, A188050.P2744353009887281125.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a]

end A188050

/-! ## A188050.P7713613444976751218

`∑[10*n*xor(1, 2*n+1)]`
-/

namespace A188050.P7713613444976751218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n * Nat.xor 1 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P7713613444976751218

namespace A188050

/-- `∑[10*n*xor(1, 2*n+1)]` -/
def P7713613444976751218.Spec : Prop :=
  ∀ n, (P7713613444976751218.a n : ℤ) = A188050 n

end A188050

/-! ## A188050.P17384277881420195680

`∑[10*n*and(2*n+1, 2*n)]`
-/

namespace A188050.P17384277881420195680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n * Nat.land (2 * n + 1) (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P17384277881420195680

namespace A188050

/-- `∑[10*n*and(2*n+1, 2*n)]` -/
def P17384277881420195680.Spec : Prop :=
  ∀ n, (P17384277881420195680.a n : ℤ) = A188050 n

end A188050

/-! ## A188050.P5803312389115409657

`∑[A195322(n)]`
-/

namespace A188050.P5803312389115409657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195322 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P5803312389115409657

namespace A188050

/-- `∑[A195322(n)]` -/
def P5803312389115409657.Spec : Prop :=
  ∀ n, P5803312389115409657.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5803312389115409657.correct : P5803312389115409657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P5803312389115409657.f1, A188050.P5803312389115409657.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A195322, A195322.P14642345599838426870.a]

end A188050

/-! ## A188050.P2881925421029737369

`A063497(n)/3`
-/

namespace A188050.P2881925421029737369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063497 n : ℚ) / 3

end

end A188050.P2881925421029737369

namespace A188050

/-- `A063497(n)/3` -/
def P2881925421029737369.Spec : Prop :=
  ∀ n, P2881925421029737369.a n = (A188050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2881925421029737369.correct : P2881925421029737369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P2881925421029737369.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A063497, A063497.P14189921204005272401.a]

end A188050

/-! ## A188050.P5730381320368177612

`∑[A158493(n)-1]`
-/

namespace A188050.P5730381320368177612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158493 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P5730381320368177612

namespace A188050

/-- `∑[A158493(n)-1]` -/
def P5730381320368177612.Spec : Prop :=
  ∀ n, P5730381320368177612.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5730381320368177612.correct : P5730381320368177612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P5730381320368177612.f1, A188050.P5730381320368177612.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A158493, A158493.P15053320901918141336.a]

end A188050

/-! ## A188050.P1216048315957429455

`∑[A017270(n)/5]`
-/

namespace A188050.P1216048315957429455
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017270 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P1216048315957429455

namespace A188050

/-- `∑[A017270(n)/5]` -/
def P1216048315957429455.Spec : Prop :=
  ∀ n, P1216048315957429455.a n = (A188050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1216048315957429455.correct : P1216048315957429455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P1216048315957429455.f1, A188050.P1216048315957429455.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A017270, A017270.P17011890906423583366.a]

end A188050

/-! ## A188050.P3629102292734535218

`∑[n*A008602(n)]`
-/

namespace A188050.P3629102292734535218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A008602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P3629102292734535218

namespace A188050

/-- `∑[n*A008602(n)]` -/
def P3629102292734535218.Spec : Prop :=
  ∀ n, P3629102292734535218.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3629102292734535218.correct : P3629102292734535218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P3629102292734535218.f1, A188050.P3629102292734535218.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A008602, A008602.P10803716924039054280.a, A016755, A016755.P5941101717872313811.a]

end A188050

/-! ## A188050.P5404492249666151147

`5*A300758(n)/3`
-/

namespace A188050.P5404492249666151147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * A300758 n : ℚ) / 3

end

end A188050.P5404492249666151147

namespace A188050

/-- `5*A300758(n)/3` -/
def P5404492249666151147.Spec : Prop :=
  ∀ n, P5404492249666151147.a n = (A188050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5404492249666151147.correct : P5404492249666151147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P5404492249666151147.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A300758, A300758.P12177003143173864216.a]

end A188050

/-! ## A188050.P3638739958245841172

`∑[A244631(n)+n²]`
-/

namespace A188050.P3638739958245841172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244631 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P3638739958245841172

namespace A188050

/-- `∑[A244631(n)+n²]` -/
def P3638739958245841172.Spec : Prop :=
  ∀ n, P3638739958245841172.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3638739958245841172.correct : P3638739958245841172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P3638739958245841172.f1, A188050.P3638739958245841172.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A244631, A244631.P16156651558373966406.a]

end A188050

/-! ## A188050.P12608398171479398521

`∑[A064762(n)-n²]`
-/

namespace A188050.P12608398171479398521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064762 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188050.P12608398171479398521

namespace A188050

/-- `∑[A064762(n)-n²]` -/
def P12608398171479398521.Spec : Prop :=
  ∀ n, P12608398171479398521.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12608398171479398521.correct : P12608398171479398521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P12608398171479398521.f1, A188050.P12608398171479398521.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A064762, A064762.P18116716922960969571.a]

end A188050

/-! ## A188050.P6831057320686026025

`A095265(n+1)-(n+1)`
-/

namespace A188050.P6831057320686026025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095265 (n + 1) - (n + 1 : ℤ)

end

end A188050.P6831057320686026025

namespace A188050

/-- `A095265(n+1)-(n+1)` -/
def P6831057320686026025.Spec : Prop :=
  ∀ n, P6831057320686026025.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6831057320686026025.correct : P6831057320686026025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P6831057320686026025.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A095265, A095265.P4213372364129457285.a]

end A188050

/-! ## A188050.P11669734789972283608

`A371532(n)+A056220(n)`
-/

namespace A188050.P11669734789972283608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371532 n + A056220 n

end

end A188050.P11669734789972283608

namespace A188050

/-- `A371532(n)+A056220(n)` -/
def P11669734789972283608.Spec : Prop :=
  ∀ n, P11669734789972283608.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11669734789972283608.correct : P11669734789972283608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P11669734789972283608.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a, A056220, A056220.P5045014962229294692.a, A371532, A371532.P1408315877249718398.a]

end A188050

/-! ## A188050.P7758373603180058664

`A005904(n)-A005902(n)`
-/

namespace A188050.P7758373603180058664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005904 n - A005902 n

end

end A188050.P7758373603180058664

namespace A188050

/-- `A005904(n)-A005902(n)` -/
def P7758373603180058664.Spec : Prop :=
  ∀ n, P7758373603180058664.a n = A188050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7758373603180058664.correct : P7758373603180058664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188050] [A188050.P7758373603180058664.a, A188050.P2437867071037647755.a] [A001845, A001845.P9018449198624787926.a, A005902, A005902.P17180095149968854473.a, A005904, A005904.P6150330656000877991.a, A016755, A016755.P5941101717872313811.a, A000290, A000290.P12206242496348924484.a, A100174, A100174.P14392812240721064556.a]

end A188050

/-!
# A188053: Stanley Sequence S(0,1,4).

The programs for A188053, the canonical program `A188053.P997518175731916097` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188053 has offset 1).

The definition of A188053 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188053.P997518175731916097

`floor((A053644(n)+A005823(n+1))/2)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188053

/-- `floor((A053644(n)+A005823(n+1))/2)` -/
def P997518175731916097.Spec : Prop :=
  ∀ n, P997518175731916097.a n = A188053 (n + 1)

theorem P997518175731916097.correct : P997518175731916097.Spec := by
  intro n
  simp only [A188053, Nat.add_sub_cancel]

end A188053

/-! ## A188053.P17424913889889137242

`A053644(floor(n/2))+A005836(n+1)`
-/

namespace A188053.P17424913889889137242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 ⌊(n : ℚ) / 2⌋.toNat + A005836 (n + 1)

end

end A188053.P17424913889889137242

namespace A188053

/-- `A053644(floor(n/2))+A005836(n+1)` -/
def P17424913889889137242.Spec : Prop :=
  ∀ n, P17424913889889137242.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P4674777551413684705

`A005836(n+1)+A053644(A004526(n))`
-/

namespace A188053.P4674777551413684705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1) + A053644 (A004526 n).toNat

end

end A188053.P4674777551413684705

namespace A188053

/-- `A005836(n+1)+A053644(A004526(n))` -/
def P4674777551413684705.Spec : Prop :=
  ∀ n, P4674777551413684705.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P16180327222290463425

`A034008(A070939(n))+A005836(n+1)`
-/

namespace A188053.P16180327222290463425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (A070939 n).toNat + A005836 (n + 1)

end

end A188053.P16180327222290463425

namespace A188053

/-- `A034008(A070939(n))+A005836(n+1)` -/
def P16180327222290463425.Spec : Prop :=
  ∀ n, P16180327222290463425.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P7152918434254318265

`A072376(A052928(n))+A005836(n+1)`
-/

namespace A188053.P7152918434254318265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072376 (A052928 n).toNat + A005836 (n + 1)

end

end A188053.P7152918434254318265

namespace A188053

/-- `A072376(A052928(n))+A005836(n+1)` -/
def P7152918434254318265.Spec : Prop :=
  ∀ n, P7152918434254318265.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P9890348807649875735

`A005836(n+1)+A000463(A053644(n)+1)-1`
-/

namespace A188053.P9890348807649875735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1) + (A000463 (A053644 n + 1).toNat - 1)

end

end A188053.P9890348807649875735

namespace A188053

/-- `A005836(n+1)+A000463(A053644(n)+1)-1` -/
def P9890348807649875735.Spec : Prop :=
  ∀ n, P9890348807649875735.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P9807337754058376297

`A005836(n+1)+A002265(A062383(n))`
-/

namespace A188053.P9807337754058376297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (n + 1) + A002265 (A062383 n).toNat

end

end A188053.P9807337754058376297

namespace A188053

/-- `A005836(n+1)+A002265(A062383(n))` -/
def P9807337754058376297.Spec : Prop :=
  ∀ n, P9807337754058376297.a n = A188053 (n + 1)

end A188053

/-! ## A188053.P6660753273652921723

`A004525(A053644(n)+A005823(n+1))`
-/

namespace A188053.P6660753273652921723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A053644 n + A005823 (n + 1)).toNat

end

end A188053.P6660753273652921723

namespace A188053

/-- `A004525(A053644(n)+A005823(n+1))` -/
def P6660753273652921723.Spec : Prop :=
  ∀ n, P6660753273652921723.a n = A188053 (n + 1)

end A188053

/-!
# A188055: Stanley Sequence S(0,6).

The programs for A188055, there is no canonical definition to state claims against.
-/

/-! ## A188055.P945822588182766738

`A093678(1+n)-1`
-/

namespace A188055.P945822588182766738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093678 (1 + n) - 1

end

end A188055.P945822588182766738

/-! ## A188055.P15646909955628459920

`A004483(A093678(n+1))`
-/

namespace A188055.P15646909955628459920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A093678 (n + 1)).toNat

end

end A188055.P15646909955628459920

/-!
# A188056: Stanley Sequence S(0,8).

The programs for A188056, there is no canonical definition to state claims against.
-/

/-! ## A188056.P5601305434182905563

`eq[A057505(A132292(n+1)), A161091(n+2)]`
-/

namespace A188056.P5601305434182905563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 (A132292 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161091 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188056.P5601305434182905563

/-! ## A188056.P1022288641616048995

`eq[A037888(A141214(n)), A196564(n)]`
-/

namespace A188056.P1022288641616048995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037888 (A141214 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188056.P1022288641616048995

/-!
# A188057: Stanley Sequence S(0,9).

The programs for A188057, there is no canonical definition to state claims against.
-/

/-! ## A188057.P18339870310880707260

`A093679(1+n)-1`
-/

namespace A188057.P18339870310880707260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093679 (1 + n) - 1

end

end A188057.P18339870310880707260

/-! ## A188057.P1522101070839494077

`A004483(A093679(1+n))`
-/

namespace A188057.P1522101070839494077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A093679 (1 + n)).toNat

end

end A188057.P1522101070839494077

/-! ## A188057.P5942095662624914552

`A199969(A093679(n+1))`
-/

namespace A188057.P5942095662624914552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (A093679 (n + 1)).toNat

end

end A188057.P5942095662624914552

/-! ## A188057.P879146120698398

`record[A093679(A286622(n))-1]`
-/

namespace A188057.P879146120698398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093679 (A286622 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188057.P879146120698398

/-!
# A188059: Numbers k with the property that k, k+1 and 2*k+1 are all semiprimes.

The programs for A188059, the canonical program `A188059.P7151805966648174443` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188059 has offset 1).

The definition of A188059 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1309 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188059.P7295168468030504206

`∩[A070552(n+1), A272306(n+1)]`
-/

namespace A188059.P7295168468030504206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P7295168468030504206

namespace A188059

/-- `∩[A070552(n+1), A272306(n+1)]` -/
def P7295168468030504206.Spec : Prop :=
  ∀ n, (P7295168468030504206.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P7876609942954717657

`∩[A070552(n+1), A369670(n+1)]`
-/

namespace A188059.P7876609942954717657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P7876609942954717657

namespace A188059

/-- `∩[A070552(n+1), A369670(n+1)]` -/
def P7876609942954717657.Spec : Prop :=
  ∀ n, (P7876609942954717657.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P7151805966648174443

`∩[A272306(n+1), A369670(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188059

/-- `∩[A272306(n+1), A369670(n+1)]` -/
def P7151805966648174443.Spec : Prop :=
  ∀ n, (P7151805966648174443.a n : ℤ) = A188059 (n + 1)

theorem P7151805966648174443.correct : P7151805966648174443.Spec := by
  intro n
  simp only [A188059, Nat.add_sub_cancel]

end A188059

/-! ## A188059.P7615947619718168459

`∩[A109373(n+1)-1, A272306(n+1)]`
-/

namespace A188059.P7615947619718168459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109373 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P7615947619718168459

namespace A188059

/-- `∩[A109373(n+1)-1, A272306(n+1)]` -/
def P7615947619718168459.Spec : Prop :=
  ∀ n, (P7615947619718168459.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P15226759196788155768

`∩[A108815(n+1), A272306(n+1)]`
-/

namespace A188059.P15226759196788155768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P15226759196788155768

namespace A188059

/-- `∩[A108815(n+1), A272306(n+1)]` -/
def P15226759196788155768.Spec : Prop :=
  ∀ n, (P15226759196788155768.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P1099704829317528900

`∩[A108815(n+1), A369670(n+1)]`
-/

namespace A188059.P1099704829317528900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P1099704829317528900

namespace A188059

/-- `∩[A108815(n+1), A369670(n+1)]` -/
def P1099704829317528900.Spec : Prop :=
  ∀ n, (P1099704829317528900.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P10438137690518554288

`∩[A070552(n+1), A111153(n+1)]`
-/

namespace A188059.P10438137690518554288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P10438137690518554288

namespace A188059

/-- `∩[A070552(n+1), A111153(n+1)]` -/
def P10438137690518554288.Spec : Prop :=
  ∀ n, (P10438137690518554288.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P14259228217799127670

`∩[A108815(n+1), A111153(n+1)]`
-/

namespace A188059.P14259228217799127670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P14259228217799127670

namespace A188059

/-- `∩[A108815(n+1), A111153(n+1)]` -/
def P14259228217799127670.Spec : Prop :=
  ∀ n, (P14259228217799127670.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P4824989528100582085

`∩[A111153(n+1), A369670(n+1)]`
-/

namespace A188059.P4824989528100582085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P4824989528100582085

namespace A188059

/-- `∩[A111153(n+1), A369670(n+1)]` -/
def P4824989528100582085.Spec : Prop :=
  ∀ n, (P4824989528100582085.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P9771953032232447308

`∩[A111153(n+1), A111168(n+1)-1]`
-/

namespace A188059.P9771953032232447308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111168 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P9771953032232447308

namespace A188059

/-- `∩[A111153(n+1), A111168(n+1)-1]` -/
def P9771953032232447308.Spec : Prop :=
  ∀ n, (P9771953032232447308.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P15393195820348638193

`∩[A111153(n+1), A242466(n+1)]`
-/

namespace A188059.P15393195820348638193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242466 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P15393195820348638193

namespace A188059

/-- `∩[A111153(n+1), A242466(n+1)]` -/
def P15393195820348638193.Spec : Prop :=
  ∀ n, (P15393195820348638193.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P16780202058729772887

`∩[A242466(n+1), A272306(n+1)]`
-/

namespace A188059.P16780202058729772887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P16780202058729772887

namespace A188059

/-- `∩[A242466(n+1), A272306(n+1)]` -/
def P16780202058729772887.Spec : Prop :=
  ∀ n, (P16780202058729772887.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P16134302828880560644

`∩[A001358(n+1), A369670(n+1)]`
-/

namespace A188059.P16134302828880560644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P16134302828880560644

namespace A188059

/-- `∩[A001358(n+1), A369670(n+1)]` -/
def P16134302828880560644.Spec : Prop :=
  ∀ n, (P16134302828880560644.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P3865324173134335894

`∩[A045920(n+1), A111153(n+1)]`
-/

namespace A188059.P3865324173134335894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P3865324173134335894

namespace A188059

/-- `∩[A045920(n+1), A111153(n+1)]` -/
def P3865324173134335894.Spec : Prop :=
  ∀ n, (P3865324173134335894.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P1382097842456796425

`∩[A045920(n+1), A272306(n+1)]`
-/

namespace A188059.P1382097842456796425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P1382097842456796425

namespace A188059

/-- `∩[A045920(n+1), A272306(n+1)]` -/
def P1382097842456796425.Spec : Prop :=
  ∀ n, (P1382097842456796425.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P16304541615925151388

`filter[A369670(n+1), A064911(#)]`
-/

namespace A188059.P16304541615925151388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A188059.P16304541615925151388

namespace A188059

/-- `filter[A369670(n+1), A064911(#)]` -/
def P16304541615925151388.Spec : Prop :=
  ∀ n, P16304541615925151388.a n = A188059 (n + 1)

end A188059

/-! ## A188059.P13007164466400328655

`filter[A369670(n+2), A101040(#)]`
-/

namespace A188059.P13007164466400328655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369670 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A188059.P13007164466400328655

namespace A188059

/-- `filter[A369670(n+2), A101040(#)]` -/
def P13007164466400328655.Spec : Prop :=
  ∀ n, P13007164466400328655.a n = A188059 (n + 1)

end A188059

/-! ## A188059.P4607076820995799769

`filter[A111168(n+1)-1, A064911(#)]`
-/

namespace A188059.P4607076820995799769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111168 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A188059.P4607076820995799769

namespace A188059

/-- `filter[A111168(n+1)-1, A064911(#)]` -/
def P4607076820995799769.Spec : Prop :=
  ∀ n, P4607076820995799769.a n = A188059 (n + 1)

end A188059

/-! ## A188059.P11421274466099010616

`∩[A111153(n+1), A114455(n+1)-1]`
-/

namespace A188059.P11421274466099010616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114455 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P11421274466099010616

namespace A188059

/-- `∩[A111153(n+1), A114455(n+1)-1]` -/
def P11421274466099010616.Spec : Prop :=
  ∀ n, (P11421274466099010616.a n : ℤ) = A188059 (n + 1)

end A188059

/-! ## A188059.P4300469423140603967

`∩[A070552(n+1), A117360(n+1)]`
-/

namespace A188059.P4300469423140603967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070552 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188059.P4300469423140603967

namespace A188059

/-- `∩[A070552(n+1), A117360(n+1)]` -/
def P4300469423140603967.Spec : Prop :=
  ∀ n, (P4300469423140603967.a n : ℤ) = A188059 (n + 1)

end A188059

/-!
# A188060: Numerator of 8^(2n-1) |B(2n)| / (2n)!, where B() are the Bernoulli numbers.

The programs for A188060, there is no canonical definition to state claims against.
-/

/-! ## A188060.P15027601178980265957

`A000079(n+1)²*A295232(n+1)`
-/

namespace A188060.P15027601178980265957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) ^ 2 * A295232 (n + 1)

end

end A188060.P15027601178980265957

/-! ## A188060.P13828391509617380937

`A000079(2*(n+1))*A295232(n+1)`
-/

namespace A188060.P13828391509617380937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * (n + 1)) * A295232 (n + 1)

end

end A188060.P13828391509617380937

/-!
# A188061: Numbers k such that (product of divisors of k) == 1 (mod sum of divisors of k).

The programs for A188061, the canonical program `A188061.P1879040397149035997` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188061 has offset 1).

The definition of A188061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188061.P1879040397149035997

`filter[A346956(1+n), A325964(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188061

/-- `filter[A346956(1+n), A325964(#)]` -/
def P1879040397149035997.Spec : Prop :=
  ∀ n, P1879040397149035997.a n = A188061 (n + 1)

theorem P1879040397149035997.correct : P1879040397149035997.Spec := by
  intro n
  simp only [A188061, Nat.add_sub_cancel]

end A188061

/-! ## A188061.P8643083028989469126

`∩[A003624(n+1), A346956(n+1)]`
-/

namespace A188061.P8643083028989469126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346956 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188061.P8643083028989469126

namespace A188061

/-- `∩[A003624(n+1), A346956(n+1)]` -/
def P8643083028989469126.Spec : Prop :=
  ∀ n, (P8643083028989469126.a n : ℤ) = A188061 (n + 1)

end A188061

/-! ## A188061.P12412117956917918567

`∩[A014567(n+1), A346956(n+1)]`
-/

namespace A188061.P12412117956917918567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346956 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188061.P12412117956917918567

namespace A188061

/-- `∩[A014567(n+1), A346956(n+1)]` -/
def P12412117956917918567.Spec : Prop :=
  ∀ n, (P12412117956917918567.a n : ℤ) = A188061 (n + 1)

end A188061

/-! ## A188061.P7717741230839605193

`eq[1, A187680(n+1)]+1`
-/

namespace A188061.P7717741230839605193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187680 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A188061.P7717741230839605193

namespace A188061

/-- `eq[1, A187680(n+1)]+1` -/
def P7717741230839605193.Spec : Prop :=
  ∀ n, (P7717741230839605193.a n : ℤ) = A188061 (n + 1)

end A188061

/-! ## A188061.P278910427331206328

`eq[1, A187680(A028310(n))]`
-/

namespace A188061.P278910427331206328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187680 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188061.P278910427331206328

namespace A188061

/-- `eq[1, A187680(A028310(n))]` -/
def P278910427331206328.Spec : Prop :=
  ∀ n, (P278910427331206328.a n : ℤ) = A188061 (n + 1)

end A188061

/-! ## A188061.P1339270986184883559

`A020725(eq[1, A187680(n+1)])`
-/

namespace A188061.P1339270986184883559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187680 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188061.P1339270986184883559

namespace A188061

/-- `A020725(eq[1, A187680(n+1)])` -/
def P1339270986184883559.Spec : Prop :=
  ∀ n, P1339270986184883559.a n = A188061 (n + 1)

end A188061

/-! ## A188061.P3893027117900391594

`eq[1, A187680(A000007(n)+n)]`
-/

namespace A188061.P3893027117900391594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187680 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188061.P3893027117900391594

namespace A188061

/-- `eq[1, A187680(A000007(n)+n)]` -/
def P3893027117900391594.Spec : Prop :=
  ∀ n, (P3893027117900391594.a n : ℤ) = A188061 (n + 1)

end A188061

/-! ## A188061.P2510194148102642209

`eq[1, A187680(A008486(n)-2*n)]`
-/

namespace A188061.P2510194148102642209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187680 (A008486 n - (2 * n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188061.P2510194148102642209

namespace A188061

/-- `eq[1, A187680(A008486(n)-2*n)]` -/
def P2510194148102642209.Spec : Prop :=
  ∀ n, (P2510194148102642209.a n : ℤ) = A188061 (n + 1)

end A188061

/-!
# A188062: Triangle of the value of Bell polynomials of the second kind B(n,m)(6,30,120,360,720,720) in row n, column m.

The programs for A188062, there is no canonical definition to state claims against.
-/

/-! ## A188062.P1494720206459443444

`6^A002260(n+1)*A049411(n+1)`
-/

namespace A188062.P1494720206459443444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A002260 (n + 1) : ℤ) * (A049411 (n + 1) : ℚ)

end

end A188062.P1494720206459443444

/-!
# A188064: Partial sums of wt(n)! where wt(n) is the Hamming weight of n (A000120).

The programs for A188064, the canonical program `A188064.P3650779280844900221` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188064 has offset 0).

The definition of A188064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188064.P17154638316723074928

`∑[∑[∑{e}[xor(n, -n), 2-#]]!]`
-/

namespace A188064.P17154638316723074928
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, (2 - (Nat.factorization (f3 n).natAbs p : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P17154638316723074928

namespace A188064

/-- `∑[∑[∑{e}[xor(n, -n), 2-#]]!]` -/
def P17154638316723074928.Spec : Prop :=
  ∀ n, (P17154638316723074928.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P16276924596073303266

`∑[∑{e}[2*a(and(n, n-1)), #]!]` with `a(0)=1`
-/

namespace A188064.P16276924596073303266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P16276924596073303266

namespace A188064

/-- `∑[∑{e}[2*a(and(n, n-1)), #]!]` -/
def P16276924596073303266.Spec : Prop :=
  ∀ n, (P16276924596073303266.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P4835100493681110368

`∑[(∑[1-∑{e}[or(n, -n), #]]-1)!]`
-/

namespace A188064.P4835100493681110368
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p : ℕ) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ j ∈ Finset.range (n + 1), f2 j - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P4835100493681110368

namespace A188064

/-- `∑[(∑[1-∑{e}[or(n, -n), #]]-1)!]` -/
def P4835100493681110368.Spec : Prop :=
  ∀ n, (P4835100493681110368.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P3650779280844900221

`∑[(val(n+1, 2)+n-∑[val(n+1, 2)])!]`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188064

/-- `∑[(val(n+1, 2)+n-∑[val(n+1, 2)])!]` -/
def P3650779280844900221.Spec : Prop :=
  ∀ n, (P3650779280844900221.a n : ℤ) = A188064 n

theorem P3650779280844900221.correct : P3650779280844900221.Spec := by
  intro n
  simp only [A188064]

end A188064

/-! ## A188064.P15308844393807960626

`∑[A093659(n)]`
-/

namespace A188064.P15308844393807960626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093659 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P15308844393807960626

namespace A188064

/-- `∑[A093659(n)]` -/
def P15308844393807960626.Spec : Prop :=
  ∀ n, P15308844393807960626.a n = A188064 n

end A188064

/-! ## A188064.P4611230134348627185

`∑[A000120(n)!]`
-/

namespace A188064.P4611230134348627185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000120 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P4611230134348627185

namespace A188064

/-- `∑[A000120(n)!]` -/
def P4611230134348627185.Spec : Prop :=
  ∀ n, (P4611230134348627185.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P6390977422354420437

`∑[log2(A001316(n))!]`
-/

namespace A188064.P6390977422354420437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A001316 n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P6390977422354420437

namespace A188064

/-- `∑[log2(A001316(n))!]` -/
def P6390977422354420437.Spec : Prop :=
  ∀ n, (P6390977422354420437.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P1539262883322988559

`∑[∑[A088705(n)]!]`
-/

namespace A188064.P1539262883322988559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P1539262883322988559

namespace A188064

/-- `∑[∑[A088705(n)]!]` -/
def P1539262883322988559.Spec : Prop :=
  ∀ n, (P1539262883322988559.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P5395999830953828271

`∑[val(A102377(n), 2)!]`
-/

namespace A188064.P5395999830953828271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A102377 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P5395999830953828271

namespace A188064

/-- `∑[val(A102377(n), 2)!]` -/
def P5395999830953828271.Spec : Prop :=
  ∀ n, (P5395999830953828271.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P17102462647917205649

`∑[val(A160713(n), 2)!]`
-/

namespace A188064.P17102462647917205649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation (A160713 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P17102462647917205649

namespace A188064

/-- `∑[val(A160713(n), 2)!]` -/
def P17102462647917205649.Spec : Prop :=
  ∀ n, (P17102462647917205649.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P11799874011804521322

`∑[A112624(A001316(n))]`
-/

namespace A188064.P11799874011804521322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112624 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P11799874011804521322

namespace A188064

/-- `∑[A112624(A001316(n))]` -/
def P11799874011804521322.Spec : Prop :=
  ∀ n, P11799874011804521322.a n = A188064 n

end A188064

/-! ## A188064.P14717842848758244683

`∑[A124774(A038573(n))]`
-/

namespace A188064.P14717842848758244683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124774 (A038573 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P14717842848758244683

namespace A188064

/-- `∑[A124774(A038573(n))]` -/
def P14717842848758244683.Spec : Prop :=
  ∀ n, P14717842848758244683.a n = A188064 n

end A188064

/-! ## A188064.P5049666760873353195

`∑[A284001(A073137(n))]`
-/

namespace A188064.P5049666760873353195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284001 (A073137 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P5049666760873353195

namespace A188064

/-- `∑[A284001(A073137(n))]` -/
def P5049666760873353195.Spec : Prop :=
  ∀ n, P5049666760873353195.a n = A188064 n

end A188064

/-! ## A188064.P11899847243088285536

`∑[A246660(A073138(n))]`
-/

namespace A188064.P11899847243088285536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246660 (A073138 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P11899847243088285536

namespace A188064

/-- `∑[A246660(A073138(n))]` -/
def P11899847243088285536.Spec : Prop :=
  ∀ n, P11899847243088285536.a n = A188064 n

end A188064

/-! ## A188064.P1849350342447182776

`∑[A005811(A006068(n))!]`
-/

namespace A188064.P1849350342447182776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A005811 (A006068 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P1849350342447182776

namespace A188064

/-- `∑[A005811(A006068(n))!]` -/
def P1849350342447182776.Spec : Prop :=
  ∀ n, (P1849350342447182776.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P17009425314452130994

`∑[A005811(A341916(n))!]`
-/

namespace A188064.P17009425314452130994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A005811 (A341916 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P17009425314452130994

namespace A188064

/-- `∑[A005811(A341916(n))!]` -/
def P17009425314452130994.Spec : Prop :=
  ∀ n, (P17009425314452130994.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P6906692549653317142

`∑[A130675(A071044(n))]`
-/

namespace A188064.P6906692549653317142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130675 (A071044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P6906692549653317142

namespace A188064

/-- `∑[A130675(A071044(n))]` -/
def P6906692549653317142.Spec : Prop :=
  ∀ n, P6906692549653317142.a n = A188064 n

end A188064

/-! ## A188064.P5397573879469640766

`∑[A001222(A278222(n))!]`
-/

namespace A188064.P5397573879469640766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A001222 (A278222 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P5397573879469640766

namespace A188064

/-- `∑[A001222(A278222(n))!]` -/
def P5397573879469640766.Spec : Prop :=
  ∀ n, (P5397573879469640766.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P4800009289260653473

`∑[A048881(2*n)!]`
-/

namespace A188064.P4800009289260653473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A048881 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P4800009289260653473

namespace A188064

/-- `∑[A048881(2*n)!]` -/
def P4800009289260653473.Spec : Prop :=
  ∀ n, (P4800009289260653473.a n : ℤ) = A188064 n

end A188064

/-! ## A188064.P1675442509400439555

`∑[A274009(2*n+1)!]`
-/

namespace A188064.P1675442509400439555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A274009 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188064.P1675442509400439555

namespace A188064

/-- `∑[A274009(2*n+1)!]` -/
def P1675442509400439555.Spec : Prop :=
  ∀ n, (P1675442509400439555.a n : ℤ) = A188064 n

end A188064

/-!
# A188065: Numbers k such that k^3 contains the same digits as some other cube.

The programs for A188065, there is no canonical definition to state claims against.
-/

/-! ## A188065.P927627479445560946

`root(A034290(1+n), 3)`
-/

namespace A188065.P927627479445560946
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A034290 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

end

end A188065.P927627479445560946

/-! ## A188065.P701286075793984410

`A034290(n+1)^(1/3)`
-/

namespace A188065.P701286075793984410
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A034290 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A188065.P701286075793984410

/-! ## A188065.P9926761493524914368

`A054846(floor(sqrt(A034290(n+1))))`
-/

namespace A188065.P9926761493524914368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (Int.sqrt (A034290 (n + 1))).toNat

end

end A188065.P9926761493524914368

/-!
# A188067: Expansion of x^2*(x^3+2*x^2+x+1)/((x-1)*(x+1))^4.

The programs for A188067, the canonical program `A188067.P6013502910511196533` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188067 has offset 0).

The definition of A188067 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^2+x^3+2x^4+x^5)/(1-4x^2+6x^4-4x^6+x^8))` (program `A188067.P6013502910511196533`, by `A188067.P6013502910511196533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A188067.P6013502910511196533

`ogf((x^2+x^3+2x^4+x^5)/(1-4x^2+6x^4-4x^6+x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188067

/-- `ogf((x^2+x^3+2x^4+x^5)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P6013502910511196533.Spec : Prop :=
  ∀ n, P6013502910511196533.a n = A188067 n

theorem P6013502910511196533.correct : P6013502910511196533.Spec := by
  intro n
  simp only [A188067]

end A188067

/-! ## A188067.P10632490900425092839

`n*(n*(5*n+6)+(n²+6*n+2)*(-1)^n-2)/96`
-/

namespace A188067.P10632490900425092839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n * (5 * n + 6) : ℤ) + (n ^ 2 + 6 * n + 2 : ℤ) * (-1) ^ n - 2) : ℚ) / 96

end

end A188067.P10632490900425092839

namespace A188067

/-- `n*(n*(5*n+6)+(n²+6*n+2)*(-1)^n-2)/96` -/
def P10632490900425092839.Spec : Prop :=
  ∀ n, P10632490900425092839.a n = (A188067 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10632490900425092839.correct : P10632490900425092839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188067, Nat.add_sub_cancel, A188067.P10632490900425092839.a, A188067.P6013502910511196533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188067

/-! ## A188067.P12016140295390891973

`4*a(n-2)-6*a(n-4)+4*a(n-6)-a(n-8)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=6, a(5)=5, a(6)=18, a(7)=14`
-/

namespace A188067.P12016140295390891973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 1, 6, 5, 18, 14] fun n a =>
  4 * a (n - 2) - 6 * a (n - 4) + 4 * a (n - 6) - a (n - 8)

end

end A188067.P12016140295390891973

namespace A188067

/-- `4*a(n-2)-6*a(n-4)+4*a(n-6)-a(n-8)` -/
def P12016140295390891973.Spec : Prop :=
  ∀ n, P12016140295390891973.a n = A188067 n

/-- Found by the tactic `generating_function`. -/
theorem P12016140295390891973.correct : P12016140295390891973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188067, Nat.add_sub_cancel, A188067.P12016140295390891973.a, A188067.P6013502910511196533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188067

/-! ## A188067.P4565823592756763530

`A006918(n)+A000292(A142150(n))-A002620(n+1)`
-/

namespace A188067.P4565823592756763530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 n + A000292 (A142150 n).toNat - A002620 (n + 1)

end

end A188067.P4565823592756763530

namespace A188067

/-- `A006918(n)+A000292(A142150(n))-A002620(n+1)` -/
def P4565823592756763530.Spec : Prop :=
  ∀ n, P4565823592756763530.a n = A188067 n

end A188067

/-!
# A188068: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(3), k=1, [ ]=floor.

The programs for A188068, the canonical program `A188068.P12204074435986584008` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188068 has offset 1).

The definition of A188068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188068.P12204074435986584008

`A007538(n+1)-2`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188068

/-- `A007538(n+1)-2` -/
def P12204074435986584008.Spec : Prop :=
  ∀ n, P12204074435986584008.a n = A188068 (n + 1)

theorem P12204074435986584008.correct : P12204074435986584008.Spec := by
  intro n
  simp only [A188068, Nat.add_sub_cancel]

end A188068

/-! ## A188068.P10932947161776991702

`log2(Δ[floor(sqrt(3)*n)])`
-/

namespace A188068.P10932947161776991702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A188068.P10932947161776991702

namespace A188068

/-- `log2(Δ[floor(sqrt(3)*n)])` -/
def P10932947161776991702.Spec : Prop :=
  ∀ n, P10932947161776991702.a n = (A188068 (n + 1) : ℝ)

end A188068

/-! ## A188068.P11550517094225683013

`col(Δ[floor(n*sqrt(3))])`
-/

namespace A188068.P11550517094225683013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (f1 (n + 1) - f1 n).toNat

end

end A188068.P11550517094225683013

namespace A188068

/-- `col(Δ[floor(n*sqrt(3))])` -/
def P11550517094225683013.Spec : Prop :=
  ∀ n, (P11550517094225683013.a n : ℤ) = A188068 (n + 1)

end A188068

/-! ## A188068.P16288037023390271581

`3%Δ[floor(sqrt(3)*n)]`
-/

namespace A188068.P16288037023390271581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n)

end

end A188068.P16288037023390271581

namespace A188068

/-- `3%Δ[floor(sqrt(3)*n)]` -/
def P16288037023390271581.Spec : Prop :=
  ∀ n, P16288037023390271581.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P7687074737187126026

`val(Δ[floor(sqrt(3)*n)], 2)`
-/

namespace A188068.P7687074737187126026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A188068.P7687074737187126026

namespace A188068

/-- `val(Δ[floor(sqrt(3)*n)], 2)` -/
def P7687074737187126026.Spec : Prop :=
  ∀ n, (P7687074737187126026.a n : ℤ) = A188068 (n + 1)

end A188068

/-! ## A188068.P17643810523504294648

`C(Δ[floor(sqrt(3)*n)], 2)`
-/

namespace A188068.P17643810523504294648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A188068.P17643810523504294648

namespace A188068

/-- `C(Δ[floor(sqrt(3)*n)], 2)` -/
def P17643810523504294648.Spec : Prop :=
  ∀ n, (P17643810523504294648.a n : ℤ) = A188068 (n + 1)

end A188068

/-! ## A188068.P6240981990416176537

`∑{e}[Δ[floor(n*sqrt(3))], #]`
-/

namespace A188068.P6240981990416176537
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A188068.P6240981990416176537

namespace A188068

/-- `∑{e}[Δ[floor(n*sqrt(3))], #]` -/
def P6240981990416176537.Spec : Prop :=
  ∀ n, (P6240981990416176537.a n : ℤ) = A188068 (n + 1)

end A188068

/-! ## A188068.P15656041614006231224

`and(1, Δ[floor(n*sqrt(3))]+1)`
-/

namespace A188068.P15656041614006231224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n + 1)

end

end A188068.P15656041614006231224

namespace A188068

/-- `and(1, Δ[floor(n*sqrt(3))]+1)` -/
def P15656041614006231224.Spec : Prop :=
  ∀ n, P15656041614006231224.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P12459291273983362286

`xor(2, Δ[floor(n*sqrt(3))]+1)`
-/

namespace A188068.P12459291273983362286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (f1 (n + 1) - f1 n + 1)

end

end A188068.P12459291273983362286

namespace A188068

/-- `xor(2, Δ[floor(n*sqrt(3))]+1)` -/
def P12459291273983362286.Spec : Prop :=
  ∀ n, P12459291273983362286.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P11930301900892817438

`A080757(n)-1`
-/

namespace A188068.P11930301900892817438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080757 n - 1

end

end A188068.P11930301900892817438

namespace A188068

/-- `A080757(n)-1` -/
def P11930301900892817438.Spec : Prop :=
  ∀ n, P11930301900892817438.a n = A188068 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11930301900892817438.correct : P11930301900892817438.Spec := by
  intro n
  simp only [A188068, Nat.add_sub_cancel, A188068.P11930301900892817438.a, A188068.P12204074435986584008.a, A007538, A007538.P444732654204593279.a, A080757, A080757.P8773996114739454746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A188068

/-! ## A188068.P9140241362677994064

`1-Δ[A195120(n)]`
-/

namespace A188068.P9140241362677994064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A188068.P9140241362677994064

namespace A188068

/-- `1-Δ[A195120(n)]` -/
def P9140241362677994064.Spec : Prop :=
  ∀ n, P9140241362677994064.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P3811210690639215641

`char[A003511(n+1)]`
-/

namespace A188068.P3811210690639215641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188068.P3811210690639215641

namespace A188068

/-- `char[A003511(n+1)]` -/
def P3811210690639215641.Spec : Prop :=
  ∀ n, (P3811210690639215641.a n : ℤ) = A188068 (n + 1)

end A188068

/-! ## A188068.P16254607009271849264

`A276865(n+1)-3`
-/

namespace A188068.P16254607009271849264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276865 (n + 1) - 3

end

end A188068.P16254607009271849264

namespace A188068

/-- `A276865(n+1)-3` -/
def P16254607009271849264.Spec : Prop :=
  ∀ n, P16254607009271849264.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P17923642848980018599

`Δ[fp[A188070(n+1)]]`
-/

namespace A188068.P17923642848980018599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188068.P17923642848980018599

namespace A188068

/-- `Δ[fp[A188070(n+1)]]` -/
def P17923642848980018599.Spec : Prop :=
  ∀ n, P17923642848980018599.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P1742661625960265466

`Δ[comp[A054406(n+1)]]-1`
-/

namespace A188068.P1742661625960265466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054406 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A188068.P1742661625960265466

namespace A188068

/-- `Δ[comp[A054406(n+1)]]-1` -/
def P1742661625960265466.Spec : Prop :=
  ∀ n, P1742661625960265466.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P5384819311159904100

`A267272(Δ[A195120(n)])`
-/

namespace A188068.P5384819311159904100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267272 (f1 (n + 1) - f1 n).toNat

end

end A188068.P5384819311159904100

namespace A188068

/-- `A267272(Δ[A195120(n)])` -/
def P5384819311159904100.Spec : Prop :=
  ∀ n, P5384819311159904100.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P12213428518637073798

`A057427(n)-A275855(n+1)`
-/

namespace A188068.P12213428518637073798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n - A275855 (n + 1)

end

end A188068.P12213428518637073798

namespace A188068

/-- `A057427(n)-A275855(n+1)` -/
def P12213428518637073798.Spec : Prop :=
  ∀ n, P12213428518637073798.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P2791217895778634251

`Δ[A188069(n+1)]-3`
-/

namespace A188068.P2791217895778634251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 3

end

end A188068.P2791217895778634251

namespace A188068

/-- `Δ[A188069(n+1)]-3` -/
def P2791217895778634251.Spec : Prop :=
  ∀ n, P2791217895778634251.a n = A188068 (n + 1)

end A188068

/-! ## A188068.P1505254144550596376

`A188071(A188082(n+1)+n+1)`
-/

namespace A188068.P1505254144550596376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188071 (A188082 (n + 1) + (n + 1 : ℤ)).toNat

end

end A188068.P1505254144550596376

namespace A188068

/-- `A188071(A188082(n+1)+n+1)` -/
def P1505254144550596376.Spec : Prop :=
  ∀ n, P1505254144550596376.a n = A188068 (n + 1)

end A188068

/-!
# A188069: Positions of 0 in A188068; complement of A188070.

The programs for A188069, the canonical program `A188069.P9280577057709919834` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188069 has offset 1).

The definition of A188069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188069.P13219821405173147320

`comp[ceil(n/(sqrt(3)-1))]`
-/

namespace A188069.P13219821405173147320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (Real.sqrt (3 : ℝ) - 1)⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188069.P13219821405173147320

namespace A188069

/-- `comp[ceil(n/(sqrt(3)-1))]` -/
def P13219821405173147320.Spec : Prop :=
  ∀ n, (P13219821405173147320.a n : ℤ) = A188069 (n + 1)

end A188069

/-! ## A188069.P10828491579931439728

`fp[2*n-n*sqrt(3)]`
-/

namespace A188069.P10828491579931439728
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * n : ℝ) - (n : ℝ) * Real.sqrt (3 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A188069.P10828491579931439728

namespace A188069

/-- `fp[2*n-n*sqrt(3)]` -/
def P10828491579931439728.Spec : Prop :=
  ∀ n, (P10828491579931439728.a n : ℤ) = A188069 (n + 1)

end A188069

/-! ## A188069.P16293381655250361348

`record[xor(1, n)]+floor(n*sqrt(3))`
-/

namespace A188069.P16293381655250361348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) + ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

end

end A188069.P16293381655250361348

namespace A188069

/-- `record[xor(1, n)]+floor(n*sqrt(3))` -/
def P16293381655250361348.Spec : Prop :=
  ∀ n, P16293381655250361348.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P9086262414876469584

`floor(or(1, 2*n)+n*sqrt(3))`
-/

namespace A188069.P9086262414876469584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 (2 * n) : ℝ) + (n : ℝ) * Real.sqrt (3 : ℝ)⌋

end

end A188069.P9086262414876469584

namespace A188069

/-- `floor(or(1, 2*n)+n*sqrt(3))` -/
def P9086262414876469584.Spec : Prop :=
  ∀ n, P9086262414876469584.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P14917489182333773660

`floor(xor(1, 2*n)+n*sqrt(3))`
-/

namespace A188069.P14917489182333773660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (2 * n) : ℝ) + (n : ℝ) * Real.sqrt (3 : ℝ)⌋

end

end A188069.P14917489182333773660

namespace A188069

/-- `floor(xor(1, 2*n)+n*sqrt(3))` -/
def P14917489182333773660.Spec : Prop :=
  ∀ n, P14917489182333773660.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P16230048004215611663

`floor(n*root(3, 2))+xor(1, 2*n)`
-/

namespace A188069.P16230048004215611663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (3 : ℝ) ^ (1 / (2 : ℝ))⌋ + (Nat.xor 1 (2 * n) : ℤ)

end

end A188069.P16230048004215611663

namespace A188069

/-- `floor(n*root(3, 2))+xor(1, 2*n)` -/
def P16230048004215611663.Spec : Prop :=
  ∀ n, P16230048004215611663.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P852883456317503382

`(A188075(n+1)+n)/4`
-/

namespace A188069.P852883456317503382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188075 (n + 1) + (n : ℤ) : ℚ) / 4

end

end A188069.P852883456317503382

namespace A188069

/-- `(A188075(n+1)+n)/4` -/
def P852883456317503382.Spec : Prop :=
  ∀ n, P852883456317503382.a n = (A188069 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P852883456317503382.correct : P852883456317503382.Spec := by
  intro n
  simp only [A188069, Nat.add_sub_cancel, A188069.P852883456317503382.a, A188069.P9280577057709919834.a, A004277, A004277.P16884561295845951342.a, A188075, A188075.P9684796969811370760.a, A198081, A198081.P4251584572868697765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A188069

/-! ## A188069.P6584151423406321815

`A276865(n)+a(n-1)` with `a(0)=1`
-/

namespace A188069.P6584151423406321815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A276865 n + a (n - 1)

end

end A188069.P6584151423406321815

namespace A188069

/-- `A276865(n)+a(n-1)` -/
def P6584151423406321815.Spec : Prop :=
  ∀ n, P6584151423406321815.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P8522172725377668153

`ceil(A004277(n)+n*sqrt(3))`
-/

namespace A188069.P8522172725377668153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004277 n : ℝ) + (n : ℝ) * Real.sqrt (3 : ℝ)⌉

end

end A188069.P8522172725377668153

namespace A188069

/-- `ceil(A004277(n)+n*sqrt(3))` -/
def P8522172725377668153.Spec : Prop :=
  ∀ n, P8522172725377668153.a n = A188069 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8522172725377668153.correct : P8522172725377668153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188069] [A188069.P8522172725377668153.a, A188069.P9280577057709919834.a] [A004277, A004277.P16884561295845951342.a, A198081, A198081.P4251584572868697765.a]

end A188069

/-! ## A188069.P8603160562345871910

`comp[A054406(n+1)]+Δ[n²]`
-/

namespace A188069.P8603160562345871910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054406 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A188069.P8603160562345871910

namespace A188069

/-- `comp[A054406(n+1)]+Δ[n²]` -/
def P8603160562345871910.Spec : Prop :=
  ∀ n, P8603160562345871910.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P14734222421796167533

`abs(A007538(n+1)-(ceil((sqrt(3)+2)*(n+1))-1))`
-/

namespace A188069.P14734222421796167533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A007538 (n + 1) - (⌈(Real.sqrt (3 : ℝ) + 2) * (n + 1 : ℝ)⌉ - 1)|

end

end A188069.P14734222421796167533

namespace A188069

/-- `abs(A007538(n+1)-(ceil((sqrt(3)+2)*(n+1))-1))` -/
def P14734222421796167533.Spec : Prop :=
  ∀ n, P14734222421796167533.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P9280577057709919834

`A198081(n)+A004277(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188069

/-- `A198081(n)+A004277(n)` -/
def P9280577057709919834.Spec : Prop :=
  ∀ n, P9280577057709919834.a n = A188069 (n + 1)

theorem P9280577057709919834.correct : P9280577057709919834.Spec := by
  intro n
  simp only [A188069, Nat.add_sub_cancel]

end A188069

/-! ## A188069.P18445583076250266088

`A215781(n)+A008486(n)`
-/

namespace A188069.P18445583076250266088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215781 n + A008486 n

end

end A188069.P18445583076250266088

namespace A188069

/-- `A215781(n)+A008486(n)` -/
def P18445583076250266088.Spec : Prop :=
  ∀ n, P18445583076250266088.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P14217669690187808674

`A016813(n)-A195120(n)`
-/

namespace A188069.P14217669690187808674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n - A195120 n

end

end A188069.P14217669690187808674

namespace A188069

/-- `A016813(n)-A195120(n)` -/
def P14217669690187808674.Spec : Prop :=
  ∀ n, P14217669690187808674.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P9929498282675524781

`A080590(n+1)+A057428(n)`
-/

namespace A188069.P9929498282675524781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080590 (n + 1) + A057428 n

end

end A188069.P9929498282675524781

namespace A188069

/-- `A080590(n+1)+A057428(n)` -/
def P9929498282675524781.Spec : Prop :=
  ∀ n, P9929498282675524781.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P3021564040112803144

`A004273(n)+A198081(n)+1`
-/

namespace A188069.P3021564040112803144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n + (A198081 n + 1)

end

end A188069.P3021564040112803144

namespace A188069

/-- `A004273(n)+A198081(n)+1` -/
def P3021564040112803144.Spec : Prop :=
  ∀ n, P3021564040112803144.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P16753718611712797937

`A080590(n+1)-A057427(n)`
-/

namespace A188069.P16753718611712797937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080590 (n + 1) - A057427 n

end

end A188069.P16753718611712797937

namespace A188069

/-- `A080590(n+1)-A057427(n)` -/
def P16753718611712797937.Spec : Prop :=
  ∀ n, P16753718611712797937.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P5314605096141351879

`A016825(n)-(A195120(n)+1)`
-/

namespace A188069.P5314605096141351879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n - (A195120 n + 1)

end

end A188069.P5314605096141351879

namespace A188069

/-- `A016825(n)-(A195120(n)+1)` -/
def P5314605096141351879.Spec : Prop :=
  ∀ n, P5314605096141351879.a n = A188069 (n + 1)

end A188069

/-! ## A188069.P14318961546225328613

`A180123(n+1)-A080757(n)`
-/

namespace A188069.P14318961546225328613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1) - A080757 n

end

end A188069.P14318961546225328613

namespace A188069

/-- `A180123(n+1)-A080757(n)` -/
def P14318961546225328613.Spec : Prop :=
  ∀ n, P14318961546225328613.a n = A188069 (n + 1)

end A188069

/-!
# A188070: Positions of 1 in A188068; complement of A188069.

The programs for A188070, the canonical program `A188070.P3611189228804414356` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188070 has offset 1).

The definition of A188070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188070.P8892354108772852437

`lt[1, runs[ceil(n/sqrt(3))]]`
-/

namespace A188070.P8892354108772852437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.sqrt (3 : ℝ)⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A188070.P8892354108772852437

namespace A188070

/-- `lt[1, runs[ceil(n/sqrt(3))]]` -/
def P8892354108772852437.Spec : Prop :=
  ∀ n, (P8892354108772852437.a n : ℤ) = A188070 (n + 1)

end A188070

/-! ## A188070.P12886940167773353612

`comp[floor(sqrt(3)*n)]-n`
-/

namespace A188070.P12886940167773353612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A188070.P12886940167773353612

namespace A188070

/-- `comp[floor(sqrt(3)*n)]-n` -/
def P12886940167773353612.Spec : Prop :=
  ∀ n, P12886940167773353612.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P8858210367978828195

`fp[n*sqrt(3)-(n+1)]`
-/

namespace A188070.P8858210367978828195
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) * Real.sqrt (3 : ℝ) - (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A188070.P8858210367978828195

namespace A188070

/-- `fp[n*sqrt(3)-(n+1)]` -/
def P8858210367978828195.Spec : Prop :=
  ∀ n, (P8858210367978828195.a n : ℤ) = A188070 (n + 1)

end A188070

/-! ## A188070.P845908645365690202

`∑[runs[floor(n*sqrt(3))-n]]`
-/

namespace A188070.P845908645365690202
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋ - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188070.P845908645365690202

namespace A188070

/-- `∑[runs[floor(n*sqrt(3))-n]]` -/
def P845908645365690202.Spec : Prop :=
  ∀ n, (P845908645365690202.a n : ℤ) = A188070 (n + 1)

end A188070

/-! ## A188070.P10254070029927470110

`∑[Δ[ceil(n/(sqrt(3)-1))]!]`
-/

namespace A188070.P10254070029927470110
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (Real.sqrt (3 : ℝ) - 1)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188070.P10254070029927470110

namespace A188070

/-- `∑[Δ[ceil(n/(sqrt(3)-1))]!]` -/
def P10254070029927470110.Spec : Prop :=
  ∀ n, (P10254070029927470110.a n : ℤ) = A188070 (n + 1)

end A188070

/-! ## A188070.P12486335595235981653

`ceil(C(1+n, n)/(sqrt(3)-1))`
-/

namespace A188070.P12486335595235981653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (1 + n) n : ℝ) / (Real.sqrt (3 : ℝ) - 1)⌉

end

end A188070.P12486335595235981653

namespace A188070

/-- `ceil(C(1+n, n)/(sqrt(3)-1))` -/
def P12486335595235981653.Spec : Prop :=
  ∀ n, P12486335595235981653.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P3374575784847814522

`∑[Δ[ceil(n/(sqrt(3)-1))]%4]`
-/

namespace A188070.P3374575784847814522
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (Real.sqrt (3 : ℝ) - 1)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188070.P3374575784847814522

namespace A188070

/-- `∑[Δ[ceil(n/(sqrt(3)-1))]%4]` -/
def P3374575784847814522.Spec : Prop :=
  ∀ n, P3374575784847814522.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P7052358147110859742

`∑[A245222(n)]`
-/

namespace A188070.P7052358147110859742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188070.P7052358147110859742

namespace A188070

/-- `∑[A245222(n)]` -/
def P7052358147110859742.Spec : Prop :=
  ∀ n, P7052358147110859742.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P12384945715444516708

`round(sqrt(A194141(n+1)))`
-/

namespace A188070.P12384945715444516708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A194141 (n + 1) : ℝ))

end

end A188070.P12384945715444516708

namespace A188070

/-- `round(sqrt(A194141(n+1)))` -/
def P12384945715444516708.Spec : Prop :=
  ∀ n, P12384945715444516708.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P14181268783594602197

`round(sqrt(∑[A003512(n+1)]))`
-/

namespace A188070.P14181268783594602197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ))

end

end A188070.P14181268783594602197

namespace A188070

/-- `round(sqrt(∑[A003512(n+1)]))` -/
def P14181268783594602197.Spec : Prop :=
  ∀ n, P14181268783594602197.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P14993136121297991417

`∑[2-char[A186539(n+1)]]`
-/

namespace A188070.P14993136121297991417
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186539 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188070.P14993136121297991417

namespace A188070

/-- `∑[2-char[A186539(n+1)]]` -/
def P14993136121297991417.Spec : Prop :=
  ∀ n, P14993136121297991417.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P3611189228804414356

`floor(A182778(n+1)/2-n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188070

/-- `floor(A182778(n+1)/2-n)` -/
def P3611189228804414356.Spec : Prop :=
  ∀ n, P3611189228804414356.a n = A188070 (n + 1)

theorem P3611189228804414356.correct : P3611189228804414356.Spec := by
  intro n
  simp only [A188070, Nat.add_sub_cancel]

end A188070

/-! ## A188070.P576075969353315095

`(A188074(n+1)-(n+1))/3`
-/

namespace A188070.P576075969353315095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188074 (n + 1) - (n + 1 : ℤ) : ℚ) / 3

end

end A188070.P576075969353315095

namespace A188070

/-- `(A188074(n+1)-(n+1))/3` -/
def P576075969353315095.Spec : Prop :=
  ∀ n, P576075969353315095.a n = (A188070 (n + 1) : ℚ)

end A188070

/-! ## A188070.P7159434433065010731

`(A188088(n+1)-(n-2))/3`
-/

namespace A188070.P7159434433065010731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188088 (n + 1) - ((n : ℤ) - 2) : ℚ) / 3

end

end A188070.P7159434433065010731

namespace A188070

/-- `(A188088(n+1)-(n-2))/3` -/
def P7159434433065010731.Spec : Prop :=
  ∀ n, P7159434433065010731.a n = (A188070 (n + 1) : ℚ)

end A188070

/-! ## A188070.P5903926038455794234

`A020725(A003511(n+1))`
-/

namespace A188070.P5903926038455794234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A003511 (n + 1)).toNat

end

end A188070.P5903926038455794234

namespace A188070

/-- `A020725(A003511(n+1))` -/
def P5903926038455794234.Spec : Prop :=
  ∀ n, P5903926038455794234.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P3195858971529016855

`record[(n+1)*log2(Δ[A022838(n+1)])+1]`
-/

namespace A188070.P3195858971529016855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (n + 1)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.logb 2 (f2 (n + 1) - f2 n : ℝ) + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188070.P3195858971529016855

namespace A188070

/-- `record[(n+1)*log2(Δ[A022838(n+1)])+1]` -/
def P3195858971529016855.Spec : Prop :=
  ∀ n, P3195858971529016855.a n = (A188070 (n + 1) : ℝ)

end A188070

/-! ## A188070.P11691380798436811253

`filter[A344180(n), A188068(#)]`
-/

namespace A188070.P11691380798436811253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188068 (f1 j).toNat = 1) n)

end

end A188070.P11691380798436811253

namespace A188070

/-- `filter[A344180(n), A188068(#)]` -/
def P11691380798436811253.Spec : Prop :=
  ∀ n, P11691380798436811253.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P725302693494592147

`filter[A092942(n+1), A188068(#)]`
-/

namespace A188070.P725302693494592147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188068 (f1 j).toNat = 1) n)

end

end A188070.P725302693494592147

namespace A188070

/-- `filter[A092942(n+1), A188068(#)]` -/
def P725302693494592147.Spec : Prop :=
  ∀ n, P725302693494592147.a n = A188070 (n + 1)

end A188070

/-! ## A188070.P69511901877615540

`A194979(A054406(n+1))`
-/

namespace A188070.P69511901877615540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (A054406 (n + 1)).toNat

end

end A188070.P69511901877615540

namespace A188070

/-- `A194979(A054406(n+1))` -/
def P69511901877615540.Spec : Prop :=
  ∀ n, P69511901877615540.a n = A188070 (n + 1)

end A188070

/-!
# A188071: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(3), k=2, [ ]=floor.

The programs for A188071, the canonical program `A188071.P17843349248502599796` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188071 has offset 1).

The definition of A188071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188071.P17843349248502599796

`char[floor((n+1)*sqrt(27))%3+n]`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188071

/-- `char[floor((n+1)*sqrt(27))%3+n]` -/
def P17843349248502599796.Spec : Prop :=
  ∀ n, (P17843349248502599796.a n : ℤ) = A188071 (n + 1)

theorem P17843349248502599796.correct : P17843349248502599796.Spec := by
  intro n
  simp only [A188071, Nat.add_sub_cancel]

end A188071

/-! ## A188071.P9115793915113701051

`Δ[fp[A188073(n+1)]]`
-/

namespace A188071.P9115793915113701051
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188073 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188071.P9115793915113701051

namespace A188071

/-- `Δ[fp[A188073(n+1)]]` -/
def P9115793915113701051.Spec : Prop :=
  ∀ n, P9115793915113701051.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P5827107508049755285

`A188083(abs(n-2)+1)`
-/

namespace A188071.P5827107508049755285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188083 (|(n : ℤ) - 2| + 1).toNat

end

end A188071.P5827107508049755285

namespace A188071

/-- `A188083(abs(n-2)+1)` -/
def P5827107508049755285.Spec : Prop :=
  ∀ n, P5827107508049755285.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P18371876804417532902

`char[A188085(1+n)+1]`
-/

namespace A188071.P18371876804417532902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (1 + n) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188071.P18371876804417532902

namespace A188071

/-- `char[A188085(1+n)+1]` -/
def P18371876804417532902.Spec : Prop :=
  ∀ n, (P18371876804417532902.a n : ℤ) = A188071 (n + 1)

end A188071

/-! ## A188071.P9850619366370738132

`char[A190676(n+1)+n]`
-/

namespace A188071.P9850619366370738132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190676 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188071.P9850619366370738132

namespace A188071

/-- `char[A190676(n+1)+n]` -/
def P9850619366370738132.Spec : Prop :=
  ∀ n, (P9850619366370738132.a n : ℤ) = A188071 (n + 1)

end A188071

/-! ## A188071.P3944796395584050852

`char[n-A049347(A195181(n))]`
-/

namespace A188071.P3944796395584050852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A049347 (A195181 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188071.P3944796395584050852

namespace A188071

/-- `char[n-A049347(A195181(n))]` -/
def P3944796395584050852.Spec : Prop :=
  ∀ n, (P3944796395584050852.a n : ℤ) = A188071 (n + 1)

end A188071

/-! ## A188071.P17500450366018139529

`A188068(2-A080757(n)+n)`
-/

namespace A188071.P17500450366018139529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188068 (2 - A080757 n + (n : ℤ)).toNat

end

end A188071.P17500450366018139529

namespace A188071

/-- `A188068(2-A080757(n)+n)` -/
def P17500450366018139529.Spec : Prop :=
  ∀ n, P17500450366018139529.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P4881129074868170487

`char[A188070(A194979(n+1)+n)]`
-/

namespace A188071.P4881129074868170487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (A194979 (n + 1) + (n : ℤ)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188071.P4881129074868170487

namespace A188071

/-- `char[A188070(A194979(n+1)+n)]` -/
def P4881129074868170487.Spec : Prop :=
  ∀ n, (P4881129074868170487.a n : ℤ) = A188071 (n + 1)

end A188071

/-! ## A188071.P13261118139665294300

`A188079(A180123(n+1))`
-/

namespace A188071.P13261118139665294300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A180123 (n + 1)).toNat

end

end A188071.P13261118139665294300

namespace A188071

/-- `A188079(A180123(n+1))` -/
def P13261118139665294300.Spec : Prop :=
  ∀ n, P13261118139665294300.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P13910890041209324798

`A188076(A188069(n+1)+A188068(n+1))`
-/

namespace A188071.P13910890041209324798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A188069 (n + 1) + A188068 (n + 1)).toNat

end

end A188071.P13910890041209324798

namespace A188071

/-- `A188076(A188069(n+1)+A188068(n+1))` -/
def P13910890041209324798.Spec : Prop :=
  ∀ n, P13910890041209324798.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P10478334126125417828

`A188076(A080590(n+1))*A188076(n+1)`
-/

namespace A188071.P10478334126125417828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A080590 (n + 1)).toNat * A188076 (n + 1)

end

end A188071.P10478334126125417828

namespace A188071

/-- `A188076(A080590(n+1))*A188076(n+1)` -/
def P10478334126125417828.Spec : Prop :=
  ∀ n, P10478334126125417828.a n = A188071 (n + 1)

end A188071

/-! ## A188071.P10581849357214588998

`char[A276883(n+2)]`
-/

namespace A188071.P10581849357214588998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276883 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188071.P10581849357214588998

namespace A188071

/-- `char[A276883(n+2)]` -/
def P10581849357214588998.Spec : Prop :=
  ∀ n, (P10581849357214588998.a n : ℤ) = A188071 (n + 1)

end A188071

/-!
# A188072: Positions of 0 in A188071; complement of A188073.

The programs for A188072, the canonical program `A188072.P9285876619016988220` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188072 has offset 1).

The definition of A188072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188072.P10525983128732634551

`comp[2*ceil(n/sqrt(3))+n]`
-/

namespace A188072.P10525983128732634551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(n : ℝ) / Real.sqrt (3 : ℝ)⌉ + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188072.P10525983128732634551

namespace A188072

/-- `comp[2*ceil(n/sqrt(3))+n]` -/
def P10525983128732634551.Spec : Prop :=
  ∀ n, (P10525983128732634551.a n : ℤ) = A188072 (n + 1)

end A188072

/-! ## A188072.P17161393746574874316

`comp[A188085(1+n)+1]+1`
-/

namespace A188072.P17161393746574874316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (1 + n) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188072.P17161393746574874316

namespace A188072

/-- `comp[A188085(1+n)+1]+1` -/
def P17161393746574874316.Spec : Prop :=
  ∀ n, (P17161393746574874316.a n : ℤ) = A188072 (n + 1)

end A188072

/-! ## A188072.P1733349453145386776

`n+floor(A004526(n)*sqrt(3))+1`
-/

namespace A188072.P1733349453145386776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌊(A004526 n : ℝ) * Real.sqrt (3 : ℝ)⌋ + 1

end

end A188072.P1733349453145386776

namespace A188072

/-- `n+floor(A004526(n)*sqrt(3))+1` -/
def P1733349453145386776.Spec : Prop :=
  ∀ n, P1733349453145386776.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P7189241302142370772

`comp[2*A194979(n+1)+n]+1`
-/

namespace A188072.P7189241302142370772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A194979 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188072.P7189241302142370772

namespace A188072

/-- `comp[2*A194979(n+1)+n]+1` -/
def P7189241302142370772.Spec : Prop :=
  ∀ n, (P7189241302142370772.a n : ℤ) = A188072 (n + 1)

end A188072

/-! ## A188072.P9285876619016988220

`A172475(A052928(n))+1+n`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188072

/-- `A172475(A052928(n))+1+n` -/
def P9285876619016988220.Spec : Prop :=
  ∀ n, P9285876619016988220.a n = A188072 (n + 1)

theorem P9285876619016988220.correct : P9285876619016988220.Spec := by
  intro n
  simp only [A188072, Nat.add_sub_cancel]

end A188072

/-! ## A188072.P14644429517993627396

`∪[A188069(n+1)+1, A188069(n+1)]`
-/

namespace A188072.P14644429517993627396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188072.P14644429517993627396

namespace A188072

/-- `∪[A188069(n+1)+1, A188069(n+1)]` -/
def P14644429517993627396.Spec : Prop :=
  ∀ n, (P14644429517993627396.a n : ℤ) = A188072 (n + 1)

end A188072

/-! ## A188072.P5589294639528098211

`A188069(A008619(n))+A000035(n)`
-/

namespace A188072.P5589294639528098211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (A008619 n).toNat + A000035 n

end

end A188072.P5589294639528098211

namespace A188072

/-- `A188069(A008619(n))+A000035(n)` -/
def P5589294639528098211.Spec : Prop :=
  ∀ n, P5589294639528098211.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P4205712859623140485

`A172475(A005843(A004526(n)))+n+1`
-/

namespace A188072.P4205712859623140485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172475 (A005843 (A004526 n).toNat).toNat + (n + 1 : ℤ)

end

end A188072.P4205712859623140485

namespace A188072

/-- `A172475(A005843(A004526(n)))+n+1` -/
def P4205712859623140485.Spec : Prop :=
  ∀ n, P4205712859623140485.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P15853886159976423939

`A042963(n+1)-A195120(A004526(n))`
-/

namespace A188072.P15853886159976423939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1) - A195120 (A004526 n).toNat

end

end A188072.P15853886159976423939

namespace A188072

/-- `A042963(n+1)-A195120(A004526(n))` -/
def P15853886159976423939.Spec : Prop :=
  ∀ n, P15853886159976423939.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P13213024594397642994

`A188069(A065033(n+1))+A000035(n)`
-/

namespace A188072.P13213024594397642994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (A065033 (n + 1)).toNat + A000035 n

end

end A188072.P13213024594397642994

namespace A188072

/-- `A188069(A065033(n+1))+A000035(n)` -/
def P13213024594397642994.Spec : Prop :=
  ∀ n, P13213024594397642994.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P5380969528584455350

`A194979(A008486(A004526(n)))+n`
-/

namespace A188072.P5380969528584455350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (A008486 (A004526 n).toNat).toNat + (n : ℤ)

end

end A188072.P5380969528584455350

namespace A188072

/-- `A194979(A008486(A004526(n)))+n` -/
def P5380969528584455350.Spec : Prop :=
  ∀ n, P5380969528584455350.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P10840164675274385090

`comp[A190676(n+1)+n]+1`
-/

namespace A188072.P10840164675274385090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190676 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188072.P10840164675274385090

namespace A188072

/-- `comp[A190676(n+1)+n]+1` -/
def P10840164675274385090.Spec : Prop :=
  ∀ n, (P10840164675274385090.a n : ℤ) = A188072 (n + 1)

end A188072

/-! ## A188072.P10228480641459707236

`A188069(A008624(2*n))+A000035(n)`
-/

namespace A188072.P10228480641459707236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (A008624 (2 * n)).toNat + A000035 n

end

end A188072.P10228480641459707236

namespace A188072

/-- `A188069(A008624(2*n))+A000035(n)` -/
def P10228480641459707236.Spec : Prop :=
  ∀ n, P10228480641459707236.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P13658882902721709259

`record[A026254(A198081(n)+2)]`
-/

namespace A188072.P13658882902721709259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026254 (A198081 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188072.P13658882902721709259

namespace A188072

/-- `record[A026254(A198081(n)+2)]` -/
def P13658882902721709259.Spec : Prop :=
  ∀ n, P13658882902721709259.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P5407534506052722149

`A202304(A008794(n))+1+n`
-/

namespace A188072.P5407534506052722149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A008794 n).toNat + 1 + (n : ℤ)

end

end A188072.P5407534506052722149

namespace A188072

/-- `A202304(A008794(n))+1+n` -/
def P5407534506052722149.Spec : Prop :=
  ∀ n, P5407534506052722149.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P17350083778868930140

`A202304(A004526(n)²)+n+1`
-/

namespace A188072.P17350083778868930140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202304 (A004526 n ^ 2).toNat + (n + 1 : ℤ)

end

end A188072.P17350083778868930140

namespace A188072

/-- `A202304(A004526(n)²)+n+1` -/
def P17350083778868930140.Spec : Prop :=
  ∀ n, P17350083778868930140.a n = A188072 (n + 1)

end A188072

/-! ## A188072.P8896489499773483270

`A278814(A004526(n)²)+n`
-/

namespace A188072.P8896489499773483270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278814 (A004526 n ^ 2).toNat + (n : ℤ)

end

end A188072.P8896489499773483270

namespace A188072

/-- `A278814(A004526(n)²)+n` -/
def P8896489499773483270.Spec : Prop :=
  ∀ n, P8896489499773483270.a n = A188072 (n + 1)

end A188072

/-!
# A188073: Positions of 1 in A188071; complement of A188072.

The programs for A188073, the canonical program `A188073.P840110206966327391` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188073 has offset 1).

The definition of A188073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188073.P840110206966327391

`2*(floor(sqrt(round((n+1)²/3)))+2)+n-1`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188073

/-- `2*(floor(sqrt(round((n+1)²/3)))+2)+n-1` -/
def P840110206966327391.Spec : Prop :=
  ∀ n, P840110206966327391.a n = A188073 (n + 1)

theorem P840110206966327391.correct : P840110206966327391.Spec := by
  intro n
  simp only [A188073, Nat.add_sub_cancel]

end A188073

/-! ## A188073.P103192798227320855

`∑[2*char[comp[A054406(n+1)]]+1]`
-/

namespace A188073.P103192798227320855
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054406 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188073.P103192798227320855

namespace A188073

/-- `∑[2*char[comp[A054406(n+1)]]+1]` -/
def P103192798227320855.Spec : Prop :=
  ∀ n, (P103192798227320855.a n : ℤ) = A188073 (n + 1)

end A188073

/-! ## A188073.P285613892732722358

`A188070(comp[floor(n*sqrt(3))+n]+1)`
-/

namespace A188073.P285613892732722358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋ + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A188073.P285613892732722358

namespace A188073

/-- `A188070(comp[floor(n*sqrt(3))+n]+1)` -/
def P285613892732722358.Spec : Prop :=
  ∀ n, P285613892732722358.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P8187991075946923764

`∩[A188070(n+1)+1, A188070(n+1)]`
-/

namespace A188073.P8187991075946923764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188073.P8187991075946923764

namespace A188073

/-- `∩[A188070(n+1)+1, A188070(n+1)]` -/
def P8187991075946923764.Spec : Prop :=
  ∀ n, (P8187991075946923764.a n : ℤ) = A188073 (n + 1)

end A188073

/-! ## A188073.P12295895137713919570

`A009056(A188085(n+1))`
-/

namespace A188073.P12295895137713919570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A188085 (n + 1)).toNat

end

end A188073.P12295895137713919570

namespace A188073

/-- `A009056(A188085(n+1))` -/
def P12295895137713919570.Spec : Prop :=
  ∀ n, P12295895137713919570.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P13803824892559691922

`filter[A344180(n), A188071(#)]`
-/

namespace A188073.P13803824892559691922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P13803824892559691922

namespace A188073

/-- `filter[A344180(n), A188071(#)]` -/
def P13803824892559691922.Spec : Prop :=
  ∀ n, P13803824892559691922.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P547646657258454849

`filter[A092942(n+1), A188071(#)]`
-/

namespace A188073.P547646657258454849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P547646657258454849

namespace A188073

/-- `filter[A092942(n+1), A188071(#)]` -/
def P547646657258454849.Spec : Prop :=
  ∀ n, P547646657258454849.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P9174164246375952328

`A194979(A182778(A194979(n+1))+n)`
-/

namespace A188073.P9174164246375952328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (A182778 (A194979 (n + 1)).toNat + (n : ℤ)).toNat

end

end A188073.P9174164246375952328

namespace A188073

/-- `A194979(A182778(A194979(n+1))+n)` -/
def P9174164246375952328.Spec : Prop :=
  ∀ n, P9174164246375952328.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P6683062781868437517

`filter[A152271(n), A188071(#)]`
-/

namespace A188073.P6683062781868437517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P6683062781868437517

namespace A188073

/-- `filter[A152271(n), A188071(#)]` -/
def P6683062781868437517.Spec : Prop :=
  ∀ n, P6683062781868437517.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P14882721149297790833

`filter[A158416(n), A188071(#)]`
-/

namespace A188073.P14882721149297790833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P14882721149297790833

namespace A188073

/-- `filter[A158416(n), A188071(#)]` -/
def P14882721149297790833.Spec : Prop :=
  ∀ n, P14882721149297790833.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P16969382138027722308

`filter[A133622(n+1), A188071(#)]`
-/

namespace A188073.P16969382138027722308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P16969382138027722308

namespace A188073

/-- `filter[A133622(n+1), A188071(#)]` -/
def P16969382138027722308.Spec : Prop :=
  ∀ n, P16969382138027722308.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P7805342804911743217

`record[A052938(A180122(A052938(n)))]`
-/

namespace A188073.P7805342804911743217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A180122 (A052938 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188073.P7805342804911743217

namespace A188073

/-- `record[A052938(A180122(A052938(n)))]` -/
def P7805342804911743217.Spec : Prop :=
  ∀ n, P7805342804911743217.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P5197681213725459415

`filter[A174571(n+1), A188071(#)]`
-/

namespace A188073.P5197681213725459415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P5197681213725459415

namespace A188073

/-- `filter[A174571(n+1), A188071(#)]` -/
def P5197681213725459415.Spec : Prop :=
  ∀ n, P5197681213725459415.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P17683622886281357480

`filter[A100727(n), A188071(#)]`
-/

namespace A188073.P17683622886281357480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P17683622886281357480

namespace A188073

/-- `filter[A100727(n), A188071(#)]` -/
def P17683622886281357480.Spec : Prop :=
  ∀ n, P17683622886281357480.a n = A188073 (n + 1)

end A188073

/-! ## A188073.P11022682242450130818

`filter[A332864(n+1), A188071(#)]`
-/

namespace A188073.P11022682242450130818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188071 (f1 j).toNat = 1) n)

end

end A188073.P11022682242450130818

namespace A188073

/-- `filter[A332864(n+1), A188071(#)]` -/
def P11022682242450130818.Spec : Prop :=
  ∀ n, P11022682242450130818.a n = A188073 (n + 1)

end A188073

/-!
# A188074: Positions of 1 in the zero-one sequence [n*r]-[3*r]-[n*r-3*r], where r=sqrt(3), n>=1.

The programs for A188074, the canonical program `A188074.P8882654920952825422` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188074 has offset 1).

The definition of A188074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188074.P1374397872631239599

`3*comp[floor(n*sqrt(3))]+1-2*n`
-/

namespace A188074.P1374397872631239599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 : ℤ) - (2 * n : ℤ)

end

end A188074.P1374397872631239599

namespace A188074

/-- `3*comp[floor(n*sqrt(3))]+1-2*n` -/
def P1374397872631239599.Spec : Prop :=
  ∀ n, P1374397872631239599.a n = A188074 (n + 1)

end A188074

/-! ## A188074.P8882654920952825422

`∑[3+A245222(n)²]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188074

/-- `∑[3+A245222(n)²]` -/
def P8882654920952825422.Spec : Prop :=
  ∀ n, P8882654920952825422.a n = A188074 (n + 1)

theorem P8882654920952825422.correct : P8882654920952825422.Spec := by
  intro n
  simp only [A188074, Nat.add_sub_cancel]

end A188074

/-! ## A188074.P15727743682077624342

`A003512(comp[floor(n*sqrt(3))]-n)`
-/

namespace A188074.P15727743682077624342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n - n)

end

end A188074.P15727743682077624342

namespace A188074

/-- `A003512(comp[floor(n*sqrt(3))]-n)` -/
def P15727743682077624342.Spec : Prop :=
  ∀ n, P15727743682077624342.a n = A188074 (n + 1)

end A188074

/-! ## A188074.P1966616975239934273

`A188081(2*(n+1))`
-/

namespace A188074.P1966616975239934273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (2 * (n + 1))

end

end A188074.P1966616975239934273

namespace A188074

/-- `A188081(2*(n+1))` -/
def P1966616975239934273.Spec : Prop :=
  ∀ n, P1966616975239934273.a n = A188074 (n + 1)

end A188074

/-! ## A188074.P9692010566922342995

`A188073(A054406(n+1)+1)`
-/

namespace A188074.P9692010566922342995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188073 (A054406 (n + 1) + 1).toNat

end

end A188074.P9692010566922342995

namespace A188074

/-- `A188073(A054406(n+1)+1)` -/
def P9692010566922342995.Spec : Prop :=
  ∀ n, P9692010566922342995.a n = A188074 (n + 1)

end A188074

/-! ## A188074.P11100728617123729663

`∩[A188073(n+1)+1, A188073(n+1)]`
-/

namespace A188074.P11100728617123729663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188073 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188074.P11100728617123729663

namespace A188074

/-- `∩[A188073(n+1)+1, A188073(n+1)]` -/
def P11100728617123729663.Spec : Prop :=
  ∀ n, (P11100728617123729663.a n : ℤ) = A188074 (n + 1)

end A188074

/-! ## A188074.P2776794548397042062

`A009005(A188088(n+1))`
-/

namespace A188074.P2776794548397042062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009005 (A188088 (n + 1)).toNat

end

end A188074.P2776794548397042062

namespace A188074

/-- `A009005(A188088(n+1))` -/
def P2776794548397042062.Spec : Prop :=
  ∀ n, P2776794548397042062.a n = A188074 (n + 1)

end A188074

/-! ## A188074.P13227730958219428293

`eq[A188076(A054088(n+2)), A188076(n+2)]`
-/

namespace A188074.P13227730958219428293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A054088 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188074.P13227730958219428293

namespace A188074

/-- `eq[A188076(A054088(n+2)), A188076(n+2)]` -/
def P13227730958219428293.Spec : Prop :=
  ∀ n, (P13227730958219428293.a n : ℤ) = A188074 (n + 1)

end A188074

/-!
# A188075: Positions of 0 in the zero-one sequence [n*r]-[4*r]-[n*r-4*r], where r=sqrt(3), n>=1.

The programs for A188075, the canonical program `A188075.P9684796969811370760` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188075 has offset 1).

The definition of A188075 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188075.P9684796969811370760

`4*A188069(n+1)-n`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188075

/-- `4*A188069(n+1)-n` -/
def P9684796969811370760.Spec : Prop :=
  ∀ n, P9684796969811370760.a n = A188075 (n + 1)

theorem P9684796969811370760.correct : P9684796969811370760.Spec := by
  intro n
  simp only [A188075, Nat.add_sub_cancel]

end A188075

/-! ## A188075.P7574231631621558641

`4*(A215781(n)+A008486(n))-n`
-/

namespace A188075.P7574231631621558641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A215781 n + A008486 n) - (n : ℤ)

end

end A188075.P7574231631621558641

namespace A188075

/-- `4*(A215781(n)+A008486(n))-n` -/
def P7574231631621558641.Spec : Prop :=
  ∀ n, P7574231631621558641.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P3280592091869635527

`4*(A180123(n+1)-A080757(n))-n`
-/

namespace A188075.P3280592091869635527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A180123 (n + 1) - A080757 n) - (n : ℤ)

end

end A188075.P3280592091869635527

namespace A188075

/-- `4*(A180123(n+1)-A080757(n))-n` -/
def P3280592091869635527.Spec : Prop :=
  ∀ n, P3280592091869635527.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P16259010276550306912

`A024000(n+1)+4*A188069(n+1)`
-/

namespace A188075.P16259010276550306912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (n + 1) + 4 * A188069 (n + 1)

end

end A188075.P16259010276550306912

namespace A188075

/-- `A024000(n+1)+4*A188069(n+1)` -/
def P16259010276550306912.Spec : Prop :=
  ∀ n, P16259010276550306912.a n = A188075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16259010276550306912.correct : P16259010276550306912.Spec := by
  intro n
  simp only [A188075, Nat.add_sub_cancel, A188075.P16259010276550306912.a, A188075.P9684796969811370760.a, A024000, A024000.P8748414335487061084.a, A188069, A188069.P9280577057709919834.a, A004277, A004277.P16884561295845951342.a, A198081, A198081.P4251584572868697765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A188075

/-! ## A188075.P10485171038691475473

`A016813(3*n-A195120(n))+3*(n+1)`
-/

namespace A188075.P10485171038691475473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 ((3 * n : ℤ) - A195120 n).toNat + (3 * (n + 1) : ℤ)

end

end A188075.P10485171038691475473

namespace A188075

/-- `A016813(3*n-A195120(n))+3*(n+1)` -/
def P10485171038691475473.Spec : Prop :=
  ∀ n, P10485171038691475473.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P16563709130668720609

`A188069(n+1)+A003512(A188069(n+1)-n)`
-/

namespace A188075.P16563709130668720609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (n + 1) + A003512 (A188069 (n + 1) - (n : ℤ)).toNat

end

end A188075.P16563709130668720609

namespace A188075

/-- `A188069(n+1)+A003512(A188069(n+1)-n)` -/
def P16563709130668720609.Spec : Prop :=
  ∀ n, P16563709130668720609.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P2638699484923201380

`A003512(A188069(n+1))+1`
-/

namespace A188075.P2638699484923201380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (A188069 (n + 1)).toNat + 1

end

end A188075.P2638699484923201380

namespace A188075

/-- `A003512(A188069(n+1))+1` -/
def P2638699484923201380.Spec : Prop :=
  ∀ n, P2638699484923201380.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P17386211949389098037

`A081840(A188069(n+1)+1)`
-/

namespace A188075.P17386211949389098037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081840 (A188069 (n + 1) + 1).toNat

end

end A188075.P17386211949389098037

namespace A188075

/-- `A081840(A188069(n+1)+1)` -/
def P17386211949389098037.Spec : Prop :=
  ∀ n, P17386211949389098037.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P1977919257740741041

`A188069(1+A188069(1+n))`
-/

namespace A188075.P1977919257740741041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (1 + A188069 (1 + n)).toNat

end

end A188075.P1977919257740741041

namespace A188075

/-- `A188069(1+A188069(1+n))` -/
def P1977919257740741041.Spec : Prop :=
  ∀ n, P1977919257740741041.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P9973019852216411305

`A180123(A188072(2*n+1))+2`
-/

namespace A188075.P9973019852216411305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (A188072 (2 * n + 1)).toNat + 2

end

end A188075.P9973019852216411305

namespace A188075

/-- `A180123(A188072(2*n+1))+2` -/
def P9973019852216411305.Spec : Prop :=
  ∀ n, P9973019852216411305.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P2071543732799805718

`A008574(A215781(n)+A008486(n))-n`
-/

namespace A188075.P2071543732799805718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A215781 n + A008486 n).toNat - (n : ℤ)

end

end A188075.P2071543732799805718

namespace A188075

/-- `A008574(A215781(n)+A008486(n))-n` -/
def P2071543732799805718.Spec : Prop :=
  ∀ n, P2071543732799805718.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P2767576767467680877

`A180123(A180123(n+1)-A080757(n))+2`
-/

namespace A188075.P2767576767467680877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (A180123 (n + 1) - A080757 n).toNat + 2

end

end A188075.P2767576767467680877

namespace A188075

/-- `A180123(A180123(n+1)-A080757(n))+2` -/
def P2767576767467680877.Spec : Prop :=
  ∀ n, P2767576767467680877.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P17160672675364484874

`A003512(A003512(n+1)-A007538(n+1))+1`
-/

namespace A188075.P17160672675364484874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (A003512 (n + 1) - A007538 (n + 1)).toNat + 1

end

end A188075.P17160672675364484874

namespace A188075

/-- `A003512(A003512(n+1)-A007538(n+1))+1` -/
def P17160672675364484874.Spec : Prop :=
  ∀ n, P17160672675364484874.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P2661616582591726870

`A188077(A188072(2*(n+1))+n)`
-/

namespace A188075.P2661616582591726870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (A188072 (2 * (n + 1)) + (n : ℤ)).toNat

end

end A188075.P2661616582591726870

namespace A188075

/-- `A188077(A188072(2*(n+1))+n)` -/
def P2661616582591726870.Spec : Prop :=
  ∀ n, P2661616582591726870.a n = A188075 (n + 1)

end A188075

/-! ## A188075.P876489732524162238

`∩[A188077(n+1)-1, A188077(n+1)]`
-/

namespace A188075.P876489732524162238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188075.P876489732524162238

namespace A188075

/-- `∩[A188077(n+1)-1, A188077(n+1)]` -/
def P876489732524162238.Spec : Prop :=
  ∀ n, (P876489732524162238.a n : ℤ) = A188075 (n + 1)

end A188075

/-! ## A188075.P5205675671686981159

`∩[A188072(n+1)+2, A188072(n+1)]`
-/

namespace A188075.P5205675671686981159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188075.P5205675671686981159

namespace A188075

/-- `∩[A188072(n+1)+2, A188072(n+1)]` -/
def P5205675671686981159.Spec : Prop :=
  ∀ n, (P5205675671686981159.a n : ℤ) = A188075 (n + 1)

end A188075

/-! ## A188075.P11879964635486866806

`A188072(A188072(2*n+1)+A188072(2*(n+1)))`
-/

namespace A188075.P11879964635486866806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (A188072 (2 * n + 1) + A188072 (2 * (n + 1))).toNat

end

end A188075.P11879964635486866806

namespace A188075

/-- `A188072(A188072(2*n+1)+A188072(2*(n+1)))` -/
def P11879964635486866806.Spec : Prop :=
  ∀ n, P11879964635486866806.a n = A188075 (n + 1)

end A188075

/-!
# A188076: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(3), k=5, [ ]=floor.

The programs for A188076, the canonical program `A188076.P9855669907760331095` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188076 has offset 1).

The definition of A188076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188076.P10256768101811667182

`Δ[fp[A188078(n+1)]]`
-/

namespace A188076.P10256768101811667182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188078 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188076.P10256768101811667182

namespace A188076

/-- `Δ[fp[A188078(n+1)]]` -/
def P10256768101811667182.Spec : Prop :=
  ∀ n, P10256768101811667182.a n = A188076 (n + 1)

end A188076

/-! ## A188076.P10638763557620953776

`char[A188078(1+n)-1]`
-/

namespace A188076.P10638763557620953776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188078 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188076.P10638763557620953776

namespace A188076

/-- `char[A188078(1+n)-1]` -/
def P10638763557620953776.Spec : Prop :=
  ∀ n, (P10638763557620953776.a n : ℤ) = A188076 (n + 1)

end A188076

/-! ## A188076.P9855669907760331095

`A188068(n+1)-char[A188075(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188076

/-- `A188068(n+1)-char[A188075(n+1)]` -/
def P9855669907760331095.Spec : Prop :=
  ∀ n, P9855669907760331095.a n = A188076 (n + 1)

theorem P9855669907760331095.correct : P9855669907760331095.Spec := by
  intro n
  simp only [A188076, Nat.add_sub_cancel]

end A188076

/-! ## A188076.P44798648996278787

`A188079(A188071(2+n)+n+1)`
-/

namespace A188076.P44798648996278787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A188071 (2 + n) + (n + 1 : ℤ)).toNat

end

end A188076.P44798648996278787

namespace A188076

/-- `A188079(A188071(2+n)+n+1)` -/
def P44798648996278787.Spec : Prop :=
  ∀ n, P44798648996278787.a n = A188076 (n + 1)

end A188076

/-! ## A188076.P14070323089933278240

`max(A188079(n+1), A188079(n+2))`
-/

namespace A188076.P14070323089933278240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A188079 (n + 1)) (A188079 (n + 2))

end

end A188076.P14070323089933278240

namespace A188076

/-- `max(A188079(n+1), A188079(n+2))` -/
def P14070323089933278240.Spec : Prop :=
  ∀ n, P14070323089933278240.a n = A188076 (n + 1)

end A188076

/-!
# A188077: Positions of 0 in A188076; complement of A188078.

The programs for A188077, the canonical program `A188077.P8196535750238244012` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188077 has offset 1).

The definition of A188077 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5591 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188077.P8196535750238244012

`∩[A188080(n+1)-1, A188080(n+1)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A188077

/-- `∩[A188080(n+1)-1, A188080(n+1)]` -/
def P8196535750238244012.Spec : Prop :=
  ∀ n, (P8196535750238244012.a n : ℤ) = A188077 (n + 1)

theorem P8196535750238244012.correct : P8196535750238244012.Spec := by
  intro n
  simp only [A188077, Nat.add_sub_cancel]

end A188077

/-! ## A188077.P12747799415940056179

`record[A188080(n+2)/Δ[A188080(n+2)]]`
-/

namespace A188077.P12747799415940056179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 2)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188080 (n + 2) : ℚ) / (f2 (n + 1) - f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188077.P12747799415940056179

namespace A188077

/-- `record[A188080(n+2)/Δ[A188080(n+2)]]` -/
def P12747799415940056179.Spec : Prop :=
  ∀ n, P12747799415940056179.a n = (A188077 (n + 1) : ℚ)

end A188077

/-! ## A188077.P18150902662570028329

`comp[A188078(n+1)-1]+1`
-/

namespace A188077.P18150902662570028329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188078 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188077.P18150902662570028329

namespace A188077

/-- `comp[A188078(n+1)-1]+1` -/
def P18150902662570028329.Spec : Prop :=
  ∀ n, (P18150902662570028329.a n : ℤ) = A188077 (n + 1)

end A188077

/-! ## A188077.P3036076867890389797

`comp[A188076(n+2)*(n+2)]`
-/

namespace A188077.P3036076867890389797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (n + 2) * (n + 2 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188077.P3036076867890389797

namespace A188077

/-- `comp[A188076(n+2)*(n+2)]` -/
def P3036076867890389797.Spec : Prop :=
  ∀ n, (P3036076867890389797.a n : ℤ) = A188077 (n + 1)

end A188077

/-! ## A188077.P10843717139370374816

`eq[A000007(n), A188076(A065033(2*n))]`
-/

namespace A188077.P10843717139370374816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188077.P10843717139370374816

namespace A188077

/-- `eq[A000007(n), A188076(A065033(2*n))]` -/
def P10843717139370374816.Spec : Prop :=
  ∀ n, (P10843717139370374816.a n : ℤ) = A188077 (n + 1)

end A188077

/-! ## A188077.P14406358031592177356

`eq[A000007(n), A188076(A123108(2*n))]`
-/

namespace A188077.P14406358031592177356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188077.P14406358031592177356

namespace A188077

/-- `eq[A000007(n), A188076(A123108(2*n))]` -/
def P14406358031592177356.Spec : Prop :=
  ∀ n, (P14406358031592177356.a n : ℤ) = A188077 (n + 1)

end A188077

/-! ## A188077.P18011896359034318331

`eq[A010051(2*(n+1)), A188076(A065033(2*n))]`
-/

namespace A188077.P18011896359034318331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188077.P18011896359034318331

namespace A188077

/-- `eq[A010051(2*(n+1)), A188076(A065033(2*n))]` -/
def P18011896359034318331.Spec : Prop :=
  ∀ n, (P18011896359034318331.a n : ℤ) = A188077 (n + 1)

end A188077

/-! ## A188077.P787844633664036258

`eq[A010051(2*(n+1)), A188076(A123108(2*n))]`
-/

namespace A188077.P787844633664036258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188077.P787844633664036258

namespace A188077

/-- `eq[A010051(2*(n+1)), A188076(A123108(2*n))]` -/
def P787844633664036258.Spec : Prop :=
  ∀ n, (P787844633664036258.a n : ℤ) = A188077 (n + 1)

end A188077

/-!
# A188078: Positions of 1 in A188076; complement of A188077.

The programs for A188078, the canonical program `A188078.P4611259516988871824` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188078 has offset 1).

The definition of A188078 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188078.P4611259516988871824

`comp[A188077(n+1)-1]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A188078

/-- `comp[A188077(n+1)-1]+1` -/
def P4611259516988871824.Spec : Prop :=
  ∀ n, (P4611259516988871824.a n : ℤ) = A188078 (n + 1)

theorem P4611259516988871824.correct : P4611259516988871824.Spec := by
  intro n
  simp only [A188078, Nat.add_sub_cancel]

end A188078

/-! ## A188078.P5467207174167039300

`∪[A188081(n+1)-1, A188081(n+1)]`
-/

namespace A188078.P5467207174167039300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188078.P5467207174167039300

namespace A188078

/-- `∪[A188081(n+1)-1, A188081(n+1)]` -/
def P5467207174167039300.Spec : Prop :=
  ∀ n, (P5467207174167039300.a n : ℤ) = A188078 (n + 1)

end A188078

/-! ## A188078.P16977353528670711212

`record[2*A188076(2+n)+n]`
-/

namespace A188078.P16977353528670711212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188076 (2 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188078.P16977353528670711212

namespace A188078

/-- `record[2*A188076(2+n)+n]` -/
def P16977353528670711212.Spec : Prop :=
  ∀ n, P16977353528670711212.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P13356463792867797977

`filter[A344180(n), A188076(#)]`
-/

namespace A188078.P13356463792867797977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P13356463792867797977

namespace A188078

/-- `filter[A344180(n), A188076(#)]` -/
def P13356463792867797977.Spec : Prop :=
  ∀ n, P13356463792867797977.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P12129529792869097809

`filter[A188070(n+1), A188076(#)]`
-/

namespace A188078.P12129529792869097809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P12129529792869097809

namespace A188078

/-- `filter[A188070(n+1), A188076(#)]` -/
def P12129529792869097809.Spec : Prop :=
  ∀ n, P12129529792869097809.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P14816650514116055907

`filter[A188087(n+1), A188076(#)]`
-/

namespace A188078.P14816650514116055907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P14816650514116055907

namespace A188078

/-- `filter[A188087(n+1), A188076(#)]` -/
def P14816650514116055907.Spec : Prop :=
  ∀ n, P14816650514116055907.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P4846056097312415510

`filter[A092942(n+1), A188076(#)]`
-/

namespace A188078.P4846056097312415510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P4846056097312415510

namespace A188078

/-- `filter[A092942(n+1), A188076(#)]` -/
def P4846056097312415510.Spec : Prop :=
  ∀ n, P4846056097312415510.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P6058961821012637033

`filter[A152271(n), A188076(#)]`
-/

namespace A188078.P6058961821012637033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P6058961821012637033

namespace A188078

/-- `filter[A152271(n), A188076(#)]` -/
def P6058961821012637033.Spec : Prop :=
  ∀ n, P6058961821012637033.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P13514188401208663420

`filter[A158416(n), A188076(#)]`
-/

namespace A188078.P13514188401208663420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P13514188401208663420

namespace A188078

/-- `filter[A158416(n), A188076(#)]` -/
def P13514188401208663420.Spec : Prop :=
  ∀ n, P13514188401208663420.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P5815205842795220681

`filter[A133622(n+1), A188076(#)]`
-/

namespace A188078.P5815205842795220681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P5815205842795220681

namespace A188078

/-- `filter[A133622(n+1), A188076(#)]` -/
def P5815205842795220681.Spec : Prop :=
  ∀ n, P5815205842795220681.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P9540009484073406584

`lt[0, A188076(A065033(2*n))]`
-/

namespace A188078.P9540009484073406584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A188078.P9540009484073406584

namespace A188078

/-- `lt[0, A188076(A065033(2*n))]` -/
def P9540009484073406584.Spec : Prop :=
  ∀ n, (P9540009484073406584.a n : ℤ) = A188078 (n + 1)

end A188078

/-! ## A188078.P1661833718635358784

`eq[1, A188076(A123108(2*n))]`
-/

namespace A188078.P1661833718635358784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188078.P1661833718635358784

namespace A188078

/-- `eq[1, A188076(A123108(2*n))]` -/
def P1661833718635358784.Spec : Prop :=
  ∀ n, (P1661833718635358784.a n : ℤ) = A188078 (n + 1)

end A188078

/-! ## A188078.P8948464116067445994

`eq[A188079(n+1), A188082(A123108(2*n))]`
-/

namespace A188078.P8948464116067445994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188082 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188078.P8948464116067445994

namespace A188078

/-- `eq[A188079(n+1), A188082(A123108(2*n))]` -/
def P8948464116067445994.Spec : Prop :=
  ∀ n, (P8948464116067445994.a n : ℤ) = A188078 (n + 1)

end A188078

/-! ## A188078.P3809213124280595308

`filter[A174571(n+1), A188076(#)]`
-/

namespace A188078.P3809213124280595308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P3809213124280595308

namespace A188078

/-- `filter[A174571(n+1), A188076(#)]` -/
def P3809213124280595308.Spec : Prop :=
  ∀ n, P3809213124280595308.a n = A188078 (n + 1)

end A188078

/-! ## A188078.P6546048576315013478

`eq[1, A188079(A233583(n+1)+A188079(n+1))]`
-/

namespace A188078.P6546048576315013478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A233583 (n + 1) + A188079 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188078.P6546048576315013478

namespace A188078

/-- `eq[1, A188079(A233583(n+1)+A188079(n+1))]` -/
def P6546048576315013478.Spec : Prop :=
  ∀ n, (P6546048576315013478.a n : ℤ) = A188078 (n + 1)

end A188078

/-! ## A188078.P7779104811037259739

`filter[A056926(n+1), A188076(#)]`
-/

namespace A188078.P7779104811037259739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188076 (f1 j).toNat = 1) n)

end

end A188078.P7779104811037259739

namespace A188078

/-- `filter[A056926(n+1), A188076(#)]` -/
def P7779104811037259739.Spec : Prop :=
  ∀ n, P7779104811037259739.a n = A188078 (n + 1)

end A188078

/-!
# A188079: a(n) = [n*r]-[k*r]-[n*r-k*r], where r=sqrt(3), k=6, [ ]=floor.

The programs for A188079, the canonical program `A188079.P8949217459454897257` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188079 has offset 1).

The definition of A188079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188079.P4658924066718295281

`Δ[fp[A188081(n+1)]]`
-/

namespace A188079.P4658924066718295281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188079.P4658924066718295281

namespace A188079

/-- `Δ[fp[A188081(n+1)]]` -/
def P4658924066718295281.Spec : Prop :=
  ∀ n, P4658924066718295281.a n = A188079 (n + 1)

end A188079

/-! ## A188079.P14829319397423846359

`char[A188081(1+n)-1]`
-/

namespace A188079.P14829319397423846359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188079.P14829319397423846359

namespace A188079

/-- `char[A188081(1+n)-1]` -/
def P14829319397423846359.Spec : Prop :=
  ∀ n, (P14829319397423846359.a n : ℤ) = A188079 (n + 1)

end A188079

/-! ## A188079.P8949217459454897257

`A188076(n+1-A188068(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A188079

/-- `A188076(n+1-A188068(n+1))` -/
def P8949217459454897257.Spec : Prop :=
  ∀ n, P8949217459454897257.a n = A188079 (n + 1)

theorem P8949217459454897257.correct : P8949217459454897257.Spec := by
  intro n
  simp only [A188079, Nat.add_sub_cancel]

end A188079

/-! ## A188079.P7148710947854928739

`A188076(n+1)*A188076(A028310(n))`
-/

namespace A188079.P7148710947854928739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (n + 1) * A188076 (A028310 n).toNat

end

end A188079.P7148710947854928739

namespace A188079

/-- `A188076(n+1)*A188076(A028310(n))` -/
def P7148710947854928739.Spec : Prop :=
  ∀ n, P7148710947854928739.a n = A188079 (n + 1)

end A188079

/-!
# A188080: Positions of 0 in A188079; complement of A188081.

The programs for A188080, the canonical program `A188080.P17840173988894253734` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188080 has offset 1).

The definition of A188080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6078 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188080.P10366257575672024853

`comp[A188081(1+n)-1]+1`
-/

namespace A188080.P10366257575672024853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188080.P10366257575672024853

namespace A188080

/-- `comp[A188081(1+n)-1]+1` -/
def P10366257575672024853.Spec : Prop :=
  ∀ n, (P10366257575672024853.a n : ℤ) = A188080 (n + 1)

end A188080

/-! ## A188080.P10016227023183199501

`∪[A188077(n+1)+1, A188077(n+1)]`
-/

namespace A188080.P10016227023183199501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188080.P10016227023183199501

namespace A188080

/-- `∪[A188077(n+1)+1, A188077(n+1)]` -/
def P10016227023183199501.Spec : Prop :=
  ∀ n, (P10016227023183199501.a n : ℤ) = A188080 (n + 1)

end A188080

/-! ## A188080.P2414995388625986243

`record[cos(A188079(n+1))*(n+1)]`
-/

namespace A188080.P2414995388625986243
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (A188079 (n + 1) : ℝ) * (n + 1 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P2414995388625986243

namespace A188080

/-- `record[cos(A188079(n+1))*(n+1)]` -/
def P2414995388625986243.Spec : Prop :=
  ∀ n, P2414995388625986243.a n = (A188080 (n + 1) : ℝ)

end A188080

/-! ## A188080.P9059406399340233661

`record[n+1-A004158(n*A188079(n+1))]`
-/

namespace A188080.P9059406399340233661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A004158 ((n : ℤ) * A188079 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P9059406399340233661

namespace A188080

/-- `record[n+1-A004158(n*A188079(n+1))]` -/
def P9059406399340233661.Spec : Prop :=
  ∀ n, P9059406399340233661.a n = A188080 (n + 1)

end A188080

/-! ## A188080.P17840173988894253734

`record[(n+1)*A000007(n*A188079(n+1))]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A188080

/-- `record[(n+1)*A000007(n*A188079(n+1))]` -/
def P17840173988894253734.Spec : Prop :=
  ∀ n, P17840173988894253734.a n = A188080 (n + 1)

theorem P17840173988894253734.correct : P17840173988894253734.Spec := by
  intro n
  simp only [A188080, Nat.add_sub_cancel]

end A188080

/-! ## A188080.P12733490004406111081

`record[n+1-A006530(n+1)*A188079(n+1)]`
-/

namespace A188080.P12733490004406111081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A006530 (n + 1) * A188079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P12733490004406111081

namespace A188080

/-- `record[n+1-A006530(n+1)*A188079(n+1)]` -/
def P12733490004406111081.Spec : Prop :=
  ∀ n, P12733490004406111081.a n = A188080 (n + 1)

end A188080

/-! ## A188080.P14569585430537377505

`record[(n+1)/A006530(n*A188079(n+1)+1)]`
-/

namespace A188080.P14569585430537377505
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 ((n : ℤ) * A188079 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P14569585430537377505

namespace A188080

/-- `record[(n+1)/A006530(n*A188079(n+1)+1)]` -/
def P14569585430537377505.Spec : Prop :=
  ∀ n, P14569585430537377505.a n = (A188080 (n + 1) : ℚ)

end A188080

/-! ## A188080.P4639788723316665687

`comp[(n+1)*A188079(n+1)]`
-/

namespace A188080.P4639788723316665687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188079 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188080.P4639788723316665687

namespace A188080

/-- `comp[(n+1)*A188079(n+1)]` -/
def P4639788723316665687.Spec : Prop :=
  ∀ n, (P4639788723316665687.a n : ℤ) = A188080 (n + 1)

end A188080

/-! ## A188080.P11582633363898433594

`record[A080513(n)/(A188079(A080513(n))+1)]`
-/

namespace A188080.P11582633363898433594
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080513 n : ℚ) / (A188079 (A080513 n).toNat + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P11582633363898433594

namespace A188080

/-- `record[A080513(n)/(A188079(A080513(n))+1)]` -/
def P11582633363898433594.Spec : Prop :=
  ∀ n, P11582633363898433594.a n = (A188080 (n + 1) : ℚ)

end A188080

/-! ## A188080.P6360590284772325226

`record[A028242(2*n)-n*A188079(n+1)]`
-/

namespace A188080.P6360590284772325226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * n) - (n : ℤ) * A188079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P6360590284772325226

namespace A188080

/-- `record[A028242(2*n)-n*A188079(n+1)]` -/
def P6360590284772325226.Spec : Prop :=
  ∀ n, P6360590284772325226.a n = A188080 (n + 1)

end A188080

/-! ## A188080.P2744356006955773972

`record[A008611(A016789(n))-n*A188079(n+1)]`
-/

namespace A188080.P2744356006955773972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A016789 n).toNat - (n : ℤ) * A188079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188080.P2744356006955773972

namespace A188080

/-- `record[A008611(A016789(n))-n*A188079(n+1)]` -/
def P2744356006955773972.Spec : Prop :=
  ∀ n, P2744356006955773972.a n = A188080 (n + 1)

end A188080

/-!
# A188081: Positions of 1 in A188079; complement of A188080.

The programs for A188081, the canonical program `A188081.P10757998736830450152` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188081 has offset 1).

The definition of A188081 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5941 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188081.P11715455666135278315

`comp[A188080(n+1)-1]+1`
-/

namespace A188081.P11715455666135278315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188081.P11715455666135278315

namespace A188081

/-- `comp[A188080(n+1)-1]+1` -/
def P11715455666135278315.Spec : Prop :=
  ∀ n, (P11715455666135278315.a n : ℤ) = A188081 (n + 1)

end A188081

/-! ## A188081.P10757998736830450152

`∩[A188078(n+1)+1, A188078(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188081

/-- `∩[A188078(n+1)+1, A188078(n+1)]` -/
def P10757998736830450152.Spec : Prop :=
  ∀ n, (P10757998736830450152.a n : ℤ) = A188081 (n + 1)

theorem P10757998736830450152.correct : P10757998736830450152.Spec := by
  intro n
  simp only [A188081, Nat.add_sub_cancel]

end A188081

/-! ## A188081.P3141321613152926210

`record[(3+n)*A188079(n+3)]`
-/

namespace A188081.P3141321613152926210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 + n : ℤ) * A188079 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188081.P3141321613152926210

namespace A188081

/-- `record[(3+n)*A188079(n+3)]` -/
def P3141321613152926210.Spec : Prop :=
  ∀ n, P3141321613152926210.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P3605266169957705041

`lt[0, n*A188079(n+1)]+1`
-/

namespace A188081.P3605266169957705041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A188079 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A188081.P3605266169957705041

namespace A188081

/-- `lt[0, n*A188079(n+1)]+1` -/
def P3605266169957705041.Spec : Prop :=
  ∀ n, (P3605266169957705041.a n : ℤ) = A188081 (n + 1)

end A188081

/-! ## A188081.P2760477599455381752

`filter[A344180(n), A188079(#)]`
-/

namespace A188081.P2760477599455381752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P2760477599455381752

namespace A188081

/-- `filter[A344180(n), A188079(#)]` -/
def P2760477599455381752.Spec : Prop :=
  ∀ n, P2760477599455381752.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P14477367599128160793

`filter[A092942(n+1), A188079(#)]`
-/

namespace A188081.P14477367599128160793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P14477367599128160793

namespace A188081

/-- `filter[A092942(n+1), A188079(#)]` -/
def P14477367599128160793.Spec : Prop :=
  ∀ n, P14477367599128160793.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P4396158835742003912

`filter[A152271(n), A188079(#)]`
-/

namespace A188081.P4396158835742003912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P4396158835742003912

namespace A188081

/-- `filter[A152271(n), A188079(#)]` -/
def P4396158835742003912.Spec : Prop :=
  ∀ n, P4396158835742003912.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P5247510011123787003

`filter[A158416(n), A188079(#)]`
-/

namespace A188081.P5247510011123787003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P5247510011123787003

namespace A188081

/-- `filter[A158416(n), A188079(#)]` -/
def P5247510011123787003.Spec : Prop :=
  ∀ n, P5247510011123787003.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P13547680754734923544

`eq[1, A188079(A065033(2*n))]`
-/

namespace A188081.P13547680754734923544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188081.P13547680754734923544

namespace A188081

/-- `eq[1, A188079(A065033(2*n))]` -/
def P13547680754734923544.Spec : Prop :=
  ∀ n, (P13547680754734923544.a n : ℤ) = A188081 (n + 1)

end A188081

/-! ## A188081.P4201194272313974398

`eq[1, A188079(A123108(2*n))]`
-/

namespace A188081.P4201194272313974398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188081.P4201194272313974398

namespace A188081

/-- `eq[1, A188079(A123108(2*n))]` -/
def P4201194272313974398.Spec : Prop :=
  ∀ n, (P4201194272313974398.a n : ℤ) = A188081 (n + 1)

end A188081

/-! ## A188081.P4521113334845913616

`filter[A174571(n+1), A188079(#)]`
-/

namespace A188081.P4521113334845913616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P4521113334845913616

namespace A188081

/-- `filter[A174571(n+1), A188079(#)]` -/
def P4521113334845913616.Spec : Prop :=
  ∀ n, P4521113334845913616.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P14625511524342363797

`filter[A100727(n), A188079(#)]`
-/

namespace A188081.P14625511524342363797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P14625511524342363797

namespace A188081

/-- `filter[A100727(n), A188079(#)]` -/
def P14625511524342363797.Spec : Prop :=
  ∀ n, P14625511524342363797.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P8559501839570744834

`filter[A332864(n+1), A188079(#)]`
-/

namespace A188081.P8559501839570744834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P8559501839570744834

namespace A188081

/-- `filter[A332864(n+1), A188079(#)]` -/
def P8559501839570744834.Spec : Prop :=
  ∀ n, P8559501839570744834.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P6559994927255665779

`filter[A115510(n+1), A188079(#)]`
-/

namespace A188081.P6559994927255665779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188079 (f1 j).toNat = 1) n)

end

end A188081.P6559994927255665779

namespace A188081

/-- `filter[A115510(n+1), A188079(#)]` -/
def P6559994927255665779.Spec : Prop :=
  ∀ n, P6559994927255665779.a n = A188081 (n + 1)

end A188081

/-! ## A188081.P8406008673358789310

`eq[1, A188079(A233583(n+1))]`
-/

namespace A188081.P8406008673358789310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188081.P8406008673358789310

namespace A188081

/-- `eq[1, A188079(A233583(n+1))]` -/
def P8406008673358789310.Spec : Prop :=
  ∀ n, (P8406008673358789310.a n : ℤ) = A188081 (n + 1)

end A188081

/-!
# A188082: [nr+kr]-[nr]-[kr], where r=sqrt(3), k=1, [ ]=floor.

The programs for A188082, the canonical program `A188082.P12794095922554801028` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188082 has offset 1).

The definition of A188082 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188082.P672281834224081340

`log2(Δ[floor((1+n)*sqrt(3))])`
-/

namespace A188082.P672281834224081340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A188082.P672281834224081340

namespace A188082

/-- `log2(Δ[floor((1+n)*sqrt(3))])` -/
def P672281834224081340.Spec : Prop :=
  ∀ n, P672281834224081340.a n = (A188082 (n + 1) : ℝ)

end A188082

/-! ## A188082.P16358256896059996239

`col(Δ[floor((n+1)*sqrt(3))])`
-/

namespace A188082.P16358256896059996239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (f1 (n + 1) - f1 n).toNat

end

end A188082.P16358256896059996239

namespace A188082

/-- `col(Δ[floor((n+1)*sqrt(3))])` -/
def P16358256896059996239.Spec : Prop :=
  ∀ n, (P16358256896059996239.a n : ℤ) = A188082 (n + 1)

end A188082

/-! ## A188082.P7117550913774471363

`3%Δ[floor((n+1)*sqrt(3))]`
-/

namespace A188082.P7117550913774471363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n)

end

end A188082.P7117550913774471363

namespace A188082

/-- `3%Δ[floor((n+1)*sqrt(3))]` -/
def P7117550913774471363.Spec : Prop :=
  ∀ n, P7117550913774471363.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P10816625961582322657

`val(Δ[floor((n+1)*sqrt(3))], 2)`
-/

namespace A188082.P10816625961582322657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A188082.P10816625961582322657

namespace A188082

/-- `val(Δ[floor((n+1)*sqrt(3))], 2)` -/
def P10816625961582322657.Spec : Prop :=
  ∀ n, (P10816625961582322657.a n : ℤ) = A188082 (n + 1)

end A188082

/-! ## A188082.P14535747845407753880

`C(Δ[floor((1+n)*sqrt(3))], 2)`
-/

namespace A188082.P14535747845407753880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A188082.P14535747845407753880

namespace A188082

/-- `C(Δ[floor((1+n)*sqrt(3))], 2)` -/
def P14535747845407753880.Spec : Prop :=
  ∀ n, (P14535747845407753880.a n : ℤ) = A188082 (n + 1)

end A188082

/-! ## A188082.P16260395720335900188

`runs[floor((n+2)/sqrt(3))]-1`
-/

namespace A188082.P16260395720335900188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℝ) / Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A188082.P16260395720335900188

namespace A188082

/-- `runs[floor((n+2)/sqrt(3))]-1` -/
def P16260395720335900188.Spec : Prop :=
  ∀ n, P16260395720335900188.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P2624740657498114312

`∑{e}[Δ[floor((n+1)*sqrt(3))], #]`
-/

namespace A188082.P2624740657498114312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A188082.P2624740657498114312

namespace A188082

/-- `∑{e}[Δ[floor((n+1)*sqrt(3))], #]` -/
def P2624740657498114312.Spec : Prop :=
  ∀ n, (P2624740657498114312.a n : ℤ) = A188082 (n + 1)

end A188082

/-! ## A188082.P7249277628725163281

`and(1, Δ[floor((n+1)*(1+sqrt(3)))])`
-/

namespace A188082.P7249277628725163281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * (1 + Real.sqrt (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n)

end

end A188082.P7249277628725163281

namespace A188082

/-- `and(1, Δ[floor((n+1)*(1+sqrt(3)))])` -/
def P7249277628725163281.Spec : Prop :=
  ∀ n, P7249277628725163281.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P12794095922554801028

`Δ[fp[A003511(n+1)]]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188082

/-- `Δ[fp[A003511(n+1)]]` -/
def P12794095922554801028.Spec : Prop :=
  ∀ n, P12794095922554801028.a n = A188082 (n + 1)

theorem P12794095922554801028.correct : P12794095922554801028.Spec := by
  intro n
  simp only [A188082, Nat.add_sub_cancel]

end A188082

/-! ## A188082.P321845088717246876

`1-char[A180123(n+1)]`
-/

namespace A188082.P321845088717246876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A188082.P321845088717246876

namespace A188082

/-- `1-char[A180123(n+1)]` -/
def P321845088717246876.Spec : Prop :=
  ∀ n, P321845088717246876.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P664672696654130915

`char[A188070(n+1)-2]`
-/

namespace A188082.P664672696654130915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188070 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188082.P664672696654130915

namespace A188082

/-- `char[A188070(n+1)-2]` -/
def P664672696654130915.Spec : Prop :=
  ∀ n, (P664672696654130915.a n : ℤ) = A188082 (n + 1)

end A188082

/-! ## A188082.P16423013159539989061

`A188083(n^a(n-1))` with `a(0)=1`
-/

namespace A188082.P16423013159539989061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188083 (SequenceMachineLib.roundAway ((n : ℚ) ^ (a (n - 1) : ℤ))).toNat

end

end A188082.P16423013159539989061

namespace A188082

/-- `A188083(n^a(n-1))` -/
def P16423013159539989061.Spec : Prop :=
  ∀ n, P16423013159539989061.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P12406935629253413048

`A188068(n+2)`
-/

namespace A188082.P12406935629253413048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188068 (n + 2)

end

end A188082.P12406935629253413048

namespace A188082

/-- `A188068(n+2)` -/
def P12406935629253413048.Spec : Prop :=
  ∀ n, P12406935629253413048.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P13043192074813246222

`1-A275855(n+2)`
-/

namespace A188082.P13043192074813246222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A275855 (n + 2)

end

end A188082.P13043192074813246222

namespace A188082

/-- `1-A275855(n+2)` -/
def P13043192074813246222.Spec : Prop :=
  ∀ n, P13043192074813246222.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P6090735238008037620

`A007538(n+2)-2`
-/

namespace A188082.P6090735238008037620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007538 (n + 2) - 2

end

end A188082.P6090735238008037620

namespace A188082

/-- `A007538(n+2)-2` -/
def P6090735238008037620.Spec : Prop :=
  ∀ n, P6090735238008037620.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P3939832254319656999

`A276865(n+2)-3`
-/

namespace A188082.P3939832254319656999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276865 (n + 2) - 3

end

end A188082.P3939832254319656999

namespace A188082

/-- `A276865(n+2)-3` -/
def P3939832254319656999.Spec : Prop :=
  ∀ n, P3939832254319656999.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P1491305453142864103

`floor(ratio[A007538(n+1)])`
-/

namespace A188082.P1491305453142864103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A188082.P1491305453142864103

namespace A188082

/-- `floor(ratio[A007538(n+1)])` -/
def P1491305453142864103.Spec : Prop :=
  ∀ n, P1491305453142864103.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P5677592991733205965

`floor(ratio[A276865(n+1)])`
-/

namespace A188082.P5677592991733205965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A188082.P5677592991733205965

namespace A188082

/-- `floor(ratio[A276865(n+1)])` -/
def P5677592991733205965.Spec : Prop :=
  ∀ n, P5677592991733205965.a n = A188082 (n + 1)

end A188082

/-! ## A188082.P9562739484392611792

`Δ[A022838(n+1)]-1`
-/

namespace A188082.P9562739484392611792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A188082.P9562739484392611792

namespace A188082

/-- `Δ[A022838(n+1)]-1` -/
def P9562739484392611792.Spec : Prop :=
  ∀ n, P9562739484392611792.a n = A188082 (n + 1)

end A188082

/-!
# A188083: [nr+kr]-[nr]-[kr], where r=sqrt(3), k=2, [ ]=floor.

The programs for A188083, the canonical program `A188083.P8593130762785517257` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188083 has offset 1).

The definition of A188083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188083.P8807044664349106151

`Δ[fp[A188085(n+1)]]`
-/

namespace A188083.P8807044664349106151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188083.P8807044664349106151

namespace A188083

/-- `Δ[fp[A188085(n+1)]]` -/
def P8807044664349106151.Spec : Prop :=
  ∀ n, P8807044664349106151.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P15154959967248808766

`char[A188085(1+n)-1]`
-/

namespace A188083.P15154959967248808766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188083.P15154959967248808766

namespace A188083

/-- `char[A188085(1+n)-1]` -/
def P15154959967248808766.Spec : Prop :=
  ∀ n, (P15154959967248808766.a n : ℤ) = A188083 (n + 1)

end A188083

/-! ## A188083.P8593130762785517257

`A144612(A138466(n+1))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188083

/-- `A144612(A138466(n+1))` -/
def P8593130762785517257.Spec : Prop :=
  ∀ n, P8593130762785517257.a n = A188083 (n + 1)

theorem P8593130762785517257.correct : P8593130762785517257.Spec := by
  intro n
  simp only [A188083, Nat.add_sub_cancel]

end A188083

/-! ## A188083.P5127626911793689021

`val(Δ[A044453(n+1)], 16)`
-/

namespace A188083.P5127626911793689021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044453 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 16

end

end A188083.P5127626911793689021

namespace A188083

/-- `val(Δ[A044453(n+1)], 16)` -/
def P5127626911793689021.Spec : Prop :=
  ∀ n, (P5127626911793689021.a n : ℤ) = A188083 (n + 1)

end A188083

/-! ## A188083.P16956386305758668769

`char[A190676(n+1)-2+n]`
-/

namespace A188083.P16956386305758668769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190676 (n + 1) - 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188083.P16956386305758668769

namespace A188083

/-- `char[A190676(n+1)-2+n]` -/
def P16956386305758668769.Spec : Prop :=
  ∀ n, (P16956386305758668769.a n : ℤ) = A188083 (n + 1)

end A188083

/-! ## A188083.P14753139661031535524

`A188082(a(n-1)+n+1)` with `a(0)=1`
-/

namespace A188083.P14753139661031535524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188082 (a (n - 1) + (n + 1 : ℤ)).toNat

end

end A188083.P14753139661031535524

namespace A188083

/-- `A188082(a(n-1)+n+1)` -/
def P14753139661031535524.Spec : Prop :=
  ∀ n, P14753139661031535524.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P2835126300337688378

`A188068(a(n-1)+n+2)` with `a(0)=1`
-/

namespace A188083.P2835126300337688378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188068 (a (n - 1) + (n : ℤ) + 2).toNat

end

end A188083.P2835126300337688378

namespace A188083

/-- `A188068(a(n-1)+n+2)` -/
def P2835126300337688378.Spec : Prop :=
  ∀ n, P2835126300337688378.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P14476550581713264951

`min(A188082(n+1), A188082(n+2))`
-/

namespace A188083.P14476550581713264951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A188082 (n + 1)) (A188082 (n + 2))

end

end A188083.P14476550581713264951

namespace A188083

/-- `min(A188082(n+1), A188082(n+2))` -/
def P14476550581713264951.Spec : Prop :=
  ∀ n, P14476550581713264951.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P6543324824410060995

`A188071(n+3)`
-/

namespace A188083.P6543324824410060995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188071 (n + 3)

end

end A188083.P6543324824410060995

namespace A188083

/-- `A188071(n+3)` -/
def P6543324824410060995.Spec : Prop :=
  ∀ n, P6543324824410060995.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P13892402685924958878

`Δ[Δ[A054088(n+1)]%2+n]%2`
-/

namespace A188083.P13892402685924958878
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054088 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A188083.P13892402685924958878

namespace A188083

/-- `Δ[Δ[A054088(n+1)]%2+n]%2` -/
def P13892402685924958878.Spec : Prop :=
  ∀ n, P13892402685924958878.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P17572255567540747040

`A188068(n+2)-A275855(n+3)`
-/

namespace A188083.P17572255567540747040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188068 (n + 2) - A275855 (n + 3)

end

end A188083.P17572255567540747040

namespace A188083

/-- `A188068(n+2)-A275855(n+3)` -/
def P17572255567540747040.Spec : Prop :=
  ∀ n, P17572255567540747040.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P11449441093910858027

`A188068(n+2)*A188068(n+3)`
-/

namespace A188083.P11449441093910858027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188068 (n + 2) * A188068 (n + 3)

end

end A188083.P11449441093910858027

namespace A188083

/-- `A188068(n+2)*A188068(n+3)` -/
def P11449441093910858027.Spec : Prop :=
  ∀ n, P11449441093910858027.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P15324690081471062718

`A188093(A080590(n+2))`
-/

namespace A188083.P15324690081471062718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188093 (A080590 (n + 2)).toNat

end

end A188083.P15324690081471062718

namespace A188083

/-- `A188093(A080590(n+2))` -/
def P15324690081471062718.Spec : Prop :=
  ∀ n, P15324690081471062718.a n = A188083 (n + 1)

end A188083

/-! ## A188083.P3392027350685070752

`A194667(∑[n]+2)`
-/

namespace A188083.P3392027350685070752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194667 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A188083.P3392027350685070752

namespace A188083

/-- `A194667(∑[n]+2)` -/
def P3392027350685070752.Spec : Prop :=
  ∀ n, P3392027350685070752.a n = A188083 (n + 1)

end A188083

/-!
# A188084: Positions of 0 in A188083; complement of A188084.

The programs for A188084, the canonical program `A188084.P3866804258431948867` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188084 has offset 1).

The definition of A188084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188084.P2051714186100318388

`ceil((floor(n/2)+1)*sqrt(3)+n)`
-/

namespace A188084.P2051714186100318388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌊(n : ℚ) / 2⌋ + 1 : ℝ) * Real.sqrt (3 : ℝ) + (n : ℝ)⌉

end

end A188084.P2051714186100318388

namespace A188084

/-- `ceil((floor(n/2)+1)*sqrt(3)+n)` -/
def P2051714186100318388.Spec : Prop :=
  ∀ n, P2051714186100318388.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P7990788275929230704

`comp[A188085(1+n)-1]+1`
-/

namespace A188084.P7990788275929230704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188084.P7990788275929230704

namespace A188084

/-- `comp[A188085(1+n)-1]+1` -/
def P7990788275929230704.Spec : Prop :=
  ∀ n, (P7990788275929230704.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P3866804258431948867

`A198081(∑[(n+1)%2])+n`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188084

/-- `A198081(∑[(n+1)%2])+n` -/
def P3866804258431948867.Spec : Prop :=
  ∀ n, P3866804258431948867.a n = A188084 (n + 1)

theorem P3866804258431948867.correct : P3866804258431948867.Spec := by
  intro n
  simp only [A188084, Nat.add_sub_cancel]

end A188084

/-! ## A188084.P14555659944883679387

`floor(∑[sqrt(3*A059841(n))+1])`
-/

namespace A188084.P14555659944883679387
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 * A059841 n : ℝ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A188084.P14555659944883679387

namespace A188084

/-- `floor(∑[sqrt(3*A059841(n))+1])` -/
def P14555659944883679387.Spec : Prop :=
  ∀ n, P14555659944883679387.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P2973391812552283121

`A022838(∑[char[2*n]])+1+n`
-/

namespace A188084.P2973391812552283121
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (∑ j ∈ Finset.range (n + 1), f1 j) + 1 + (n : ℤ)

end

end A188084.P2973391812552283121

namespace A188084

/-- `A022838(∑[char[2*n]])+1+n` -/
def P2973391812552283121.Spec : Prop :=
  ∀ n, P2973391812552283121.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P5953750721047997416

`A198081(A008619(n))+n`
-/

namespace A188084.P5953750721047997416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (A008619 n).toNat + (n : ℤ)

end

end A188084.P5953750721047997416

namespace A188084

/-- `A198081(A008619(n))+n` -/
def P5953750721047997416.Spec : Prop :=
  ∀ n, P5953750721047997416.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P13245297294558300814

`A198081(∑[A059841(n)])+n`
-/

namespace A188084.P13245297294558300814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (n : ℤ)

end

end A188084.P13245297294558300814

namespace A188084

/-- `A198081(∑[A059841(n)])+n` -/
def P13245297294558300814.Spec : Prop :=
  ∀ n, P13245297294558300814.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P16062680153887520626

`A198081(A004526(n)+1)+n`
-/

namespace A188084.P16062680153887520626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (A004526 n + 1).toNat + (n : ℤ)

end

end A188084.P16062680153887520626

namespace A188084

/-- `A198081(A004526(n)+1)+n` -/
def P16062680153887520626.Spec : Prop :=
  ∀ n, P16062680153887520626.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P5722395131532141696

`A022838(A004526(n)+1)+n+1`
-/

namespace A188084.P5722395131532141696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (A004526 n + 1).toNat + (n + 1 : ℤ)

end

end A188084.P5722395131532141696

namespace A188084

/-- `A022838(A004526(n)+1)+n+1` -/
def P5722395131532141696.Spec : Prop :=
  ∀ n, P5722395131532141696.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P4133458959456387870

`n+1+A022838(A110654(n+1))`
-/

namespace A188084.P4133458959456387870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A022838 (A110654 (n + 1)).toNat

end

end A188084.P4133458959456387870

namespace A188084

/-- `n+1+A022838(A110654(n+1))` -/
def P4133458959456387870.Spec : Prop :=
  ∀ n, P4133458959456387870.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P2742840515303010789

`∪[A003512(n+1), A180123(n+1)]`
-/

namespace A188084.P2742840515303010789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P2742840515303010789

namespace A188084

/-- `∪[A003512(n+1), A180123(n+1)]` -/
def P2742840515303010789.Spec : Prop :=
  ∀ n, (P2742840515303010789.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P2191811166101077572

`∪[A180123(n+1), A188073(n+1)]`
-/

namespace A188084.P2191811166101077572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P2191811166101077572

namespace A188084

/-- `∪[A180123(n+1), A188073(n+1)]` -/
def P2191811166101077572.Spec : Prop :=
  ∀ n, (P2191811166101077572.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P6869124779114406492

`∪[A180123(n+1), A188081(n+1)]`
-/

namespace A188084.P6869124779114406492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P6869124779114406492

namespace A188084

/-- `∪[A180123(n+1), A188081(n+1)]` -/
def P6869124779114406492.Spec : Prop :=
  ∀ n, (P6869124779114406492.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P18348361210559077732

`∪[A180123(n+1), A188091(n+1)]`
-/

namespace A188084.P18348361210559077732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P18348361210559077732

namespace A188084

/-- `∪[A180123(n+1), A188091(n+1)]` -/
def P18348361210559077732.Spec : Prop :=
  ∀ n, (P18348361210559077732.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P7798453355573435318

`∪[A180123(n+1), A190670(n+1)]`
-/

namespace A188084.P7798453355573435318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P7798453355573435318

namespace A188084

/-- `∪[A180123(n+1), A190670(n+1)]` -/
def P7798453355573435318.Spec : Prop :=
  ∀ n, (P7798453355573435318.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P16440916633001536055

`∪[A180123(n+1), A190677(n+1)]`
-/

namespace A188084.P16440916633001536055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190677 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188084.P16440916633001536055

namespace A188084

/-- `∪[A180123(n+1), A190677(n+1)]` -/
def P16440916633001536055.Spec : Prop :=
  ∀ n, (P16440916633001536055.a n : ℤ) = A188084 (n + 1)

end A188084

/-! ## A188084.P9069010020725665583

`A180122(A008619(n))+A008619(n+1)`
-/

namespace A188084.P9069010020725665583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180122 (A008619 n).toNat + A008619 (n + 1)

end

end A188084.P9069010020725665583

namespace A188084

/-- `A180122(A008619(n))+A008619(n+1)` -/
def P9069010020725665583.Spec : Prop :=
  ∀ n, P9069010020725665583.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P14339057966044608593

`A198081(A065033(n+1))+n`
-/

namespace A188084.P14339057966044608593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198081 (A065033 (n + 1)).toNat + (n : ℤ)

end

end A188084.P14339057966044608593

namespace A188084

/-- `A198081(A065033(n+1))+n` -/
def P14339057966044608593.Spec : Prop :=
  ∀ n, P14339057966044608593.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P144533849049803188

`A188072(n+3)-2`
-/

namespace A188084.P144533849049803188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (n + 3) - 2

end

end A188084.P144533849049803188

namespace A188084

/-- `A188072(n+3)-2` -/
def P144533849049803188.Spec : Prop :=
  ∀ n, P144533849049803188.a n = A188084 (n + 1)

end A188084

/-! ## A188084.P12241094785699701997

`A172475(and(n+2, -2))+n+1`
-/

namespace A188084.P12241094785699701997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172475 (Int.land (n + 2 : ℤ) (-2)).toNat + (n + 1 : ℤ)

end

end A188084.P12241094785699701997

namespace A188084

/-- `A172475(and(n+2, -2))+n+1` -/
def P12241094785699701997.Spec : Prop :=
  ∀ n, P12241094785699701997.a n = A188084 (n + 1)

end A188084

/-!
# A188085: Positions of 1 in A188083; complement of A188084.

The programs for A188085, the canonical program `A188085.P9626362073996813523` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188085 has offset 1).

The definition of A188085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188085.P1476720151368435194

`2*floor((n+1)/sqrt(3))+n+1`
-/

namespace A188085.P1476720151368435194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(n + 1 : ℝ) / Real.sqrt (3 : ℝ)⌋ + (n + 1 : ℤ)

end

end A188085.P1476720151368435194

namespace A188085

/-- `2*floor((n+1)/sqrt(3))+n+1` -/
def P1476720151368435194.Spec : Prop :=
  ∀ n, P1476720151368435194.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P9626362073996813523

`∑[floor(3/Δ[A195129(n)])]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188085

/-- `∑[floor(3/Δ[A195129(n)])]` -/
def P9626362073996813523.Spec : Prop :=
  ∀ n, P9626362073996813523.a n = A188085 (n + 1)

theorem P9626362073996813523.correct : P9626362073996813523.Spec := by
  intro n
  simp only [A188085, Nat.add_sub_cancel]

end A188085

/-! ## A188085.P3354516505451256856

`∑[2*char[A022838(n+1)]+1]`
-/

namespace A188085.P3354516505451256856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022838 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188085.P3354516505451256856

namespace A188085

/-- `∑[2*char[A022838(n+1)]+1]` -/
def P3354516505451256856.Spec : Prop :=
  ∀ n, (P3354516505451256856.a n : ℤ) = A188085 (n + 1)

end A188085

/-! ## A188085.P17936227195801084730

`∑[A052938(2-Δ[A195129(n)])]`
-/

namespace A188085.P17936227195801084730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195129 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 - (f2 (n + 1) - f2 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188085.P17936227195801084730

namespace A188085

/-- `∑[A052938(2-Δ[A195129(n)])]` -/
def P17936227195801084730.Spec : Prop :=
  ∀ n, P17936227195801084730.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P7528864874646427423

`A003511(A186539(n+1))`
-/

namespace A188085.P7528864874646427423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (A186539 (n + 1)).toNat

end

end A188085.P7528864874646427423

namespace A188085

/-- `A003511(A186539(n+1))` -/
def P7528864874646427423.Spec : Prop :=
  ∀ n, P7528864874646427423.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P13442348335038595632

`∩[A003511(n+1)-1, A003511(n+1)]`
-/

namespace A188085.P13442348335038595632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188085.P13442348335038595632

namespace A188085

/-- `∩[A003511(n+1)-1, A003511(n+1)]` -/
def P13442348335038595632.Spec : Prop :=
  ∀ n, (P13442348335038595632.a n : ℤ) = A188085 (n + 1)

end A188085

/-! ## A188085.P3666354533937126677

`record[(n+1)*A188083(n+1)]`
-/

namespace A188085.P3666354533937126677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188083 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188085.P3666354533937126677

namespace A188085

/-- `record[(n+1)*A188083(n+1)]` -/
def P3666354533937126677.Spec : Prop :=
  ∀ n, P3666354533937126677.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P8842828387720499281

`filter[A003511(n+1), A188083(#)]`
-/

namespace A188085.P8842828387720499281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P8842828387720499281

namespace A188085

/-- `filter[A003511(n+1), A188083(#)]` -/
def P8842828387720499281.Spec : Prop :=
  ∀ n, P8842828387720499281.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P2590037419451830874

`filter[A132999(n+1), A188083(#)]`
-/

namespace A188085.P2590037419451830874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P2590037419451830874

namespace A188085

/-- `filter[A132999(n+1), A188083(#)]` -/
def P2590037419451830874.Spec : Prop :=
  ∀ n, P2590037419451830874.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P9047783551632642734

`filter[A188072(n+1), A188083(#)]`
-/

namespace A188085.P9047783551632642734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P9047783551632642734

namespace A188085

/-- `filter[A188072(n+1), A188083(#)]` -/
def P9047783551632642734.Spec : Prop :=
  ∀ n, P9047783551632642734.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P14835806354960775864

`filter[A188080(n+1), A188083(#)]`
-/

namespace A188085.P14835806354960775864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P14835806354960775864

namespace A188085

/-- `filter[A188080(n+1), A188083(#)]` -/
def P14835806354960775864.Spec : Prop :=
  ∀ n, P14835806354960775864.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P6966501630528046028

`filter[A188092(n+1), A188083(#)]`
-/

namespace A188085.P6966501630528046028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P6966501630528046028

namespace A188085

/-- `filter[A188092(n+1), A188083(#)]` -/
def P6966501630528046028.Spec : Prop :=
  ∀ n, P6966501630528046028.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P437849658656430289

`filter[A190671(n+1), A188083(#)]`
-/

namespace A188085.P437849658656430289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P437849658656430289

namespace A188085

/-- `filter[A190671(n+1), A188083(#)]` -/
def P437849658656430289.Spec : Prop :=
  ∀ n, P437849658656430289.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P1481152410095176689

`eq[A190669(n+1), A327208(n)]`
-/

namespace A188085.P1481152410095176689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190669 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327208 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188085.P1481152410095176689

namespace A188085

/-- `eq[A190669(n+1), A327208(n)]` -/
def P1481152410095176689.Spec : Prop :=
  ∀ n, (P1481152410095176689.a n : ℤ) = A188085 (n + 1)

end A188085

/-! ## A188085.P14532797005175747980

`fp[∑[A188071(n+2)]]`
-/

namespace A188085.P14532797005175747980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188071 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A188085.P14532797005175747980

namespace A188085

/-- `fp[∑[A188071(n+2)]]` -/
def P14532797005175747980.Spec : Prop :=
  ∀ n, (P14532797005175747980.a n : ℤ) = A188085 (n + 1)

end A188085

/-! ## A188085.P4744064101063138960

`A023444(A188073(n+1))`
-/

namespace A188085.P4744064101063138960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A188073 (n + 1)).toNat

end

end A188085.P4744064101063138960

namespace A188085

/-- `A023444(A188073(n+1))` -/
def P4744064101063138960.Spec : Prop :=
  ∀ n, P4744064101063138960.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P17948071194118479630

`filter[A054086(n+1), A188083(#)]`
-/

namespace A188085.P17948071194118479630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P17948071194118479630

namespace A188085

/-- `filter[A054086(n+1), A188083(#)]` -/
def P17948071194118479630.Spec : Prop :=
  ∀ n, P17948071194118479630.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P4457014890172297965

`filter[A038459(n+1), A188083(#)]`
-/

namespace A188085.P4457014890172297965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P4457014890172297965

namespace A188085

/-- `filter[A038459(n+1), A188083(#)]` -/
def P4457014890172297965.Spec : Prop :=
  ∀ n, P4457014890172297965.a n = A188085 (n + 1)

end A188085

/-! ## A188085.P9239256156922330443

`filter[A072442(n), A188083(#)]`
-/

namespace A188085.P9239256156922330443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188083 (f1 j).toNat = 1) n)

end

end A188085.P9239256156922330443

namespace A188085

/-- `filter[A072442(n), A188083(#)]` -/
def P9239256156922330443.Spec : Prop :=
  ∀ n, P9239256156922330443.a n = A188085 (n + 1)

end A188085

/-!
# A188086: [nr+kr]-[nr]-[kr], where r=sqrt(3), k=3, [ ]=floor.

The programs for A188086, the canonical program `A188086.P10127461063612971264` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188086 has offset 1).

The definition of A188086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188086.P4661001154606776392

`char[3*comp[floor(n*sqrt(3))]-2*(n+1)-1]`
-/

namespace A188086.P4661001154606776392
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (2 * (n + 1) : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188086.P4661001154606776392

namespace A188086

/-- `char[3*comp[floor(n*sqrt(3))]-2*(n+1)-1]` -/
def P4661001154606776392.Spec : Prop :=
  ∀ n, (P4661001154606776392.a n : ℤ) = A188086 (n + 1)

end A188086

/-! ## A188086.P14791825291594614581

`Δ[fp[A188088(n+1)]]`
-/

namespace A188086.P14791825291594614581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188088 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188086.P14791825291594614581

namespace A188086

/-- `Δ[fp[A188088(n+1)]]` -/
def P14791825291594614581.Spec : Prop :=
  ∀ n, P14791825291594614581.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P902087145837475197

`A188083(A188083(n+1)+n+1)`
-/

namespace A188086.P902087145837475197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188083 (A188083 (n + 1) + (n + 1 : ℤ)).toNat

end

end A188086.P902087145837475197

namespace A188086

/-- `A188083(A188083(n+1)+n+1)` -/
def P902087145837475197.Spec : Prop :=
  ∀ n, P902087145837475197.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P10127461063612971264

`Δ[A195120(n)-A195120(A195120(n))]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188086

/-- `Δ[A195120(n)-A195120(A195120(n))]` -/
def P10127461063612971264.Spec : Prop :=
  ∀ n, P10127461063612971264.a n = A188086 (n + 1)

theorem P10127461063612971264.correct : P10127461063612971264.Spec := by
  intro n
  simp only [A188086, Nat.add_sub_cancel]

end A188086

/-! ## A188086.P1038025112927809597

`A188071(A007538(n+2)+n+1)`
-/

namespace A188086.P1038025112927809597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188071 (A007538 (n + 2) + (n + 1 : ℤ)).toNat

end

end A188086.P1038025112927809597

namespace A188086

/-- `A188071(A007538(n+2)+n+1)` -/
def P1038025112927809597.Spec : Prop :=
  ∀ n, P1038025112927809597.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P18216663963056657626

`A188082(n+3)*A275855(n+1)`
-/

namespace A188086.P18216663963056657626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188082 (n + 3) * A275855 (n + 1)

end

end A188086.P18216663963056657626

namespace A188086

/-- `A188082(n+3)*A275855(n+1)` -/
def P18216663963056657626.Spec : Prop :=
  ∀ n, P18216663963056657626.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P11697606199496864247

`A080757(n)%A080757(n+3)`
-/

namespace A188086.P11697606199496864247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080757 n) (A080757 (n + 3))

end

end A188086.P11697606199496864247

namespace A188086

/-- `A080757(n)%A080757(n+3)` -/
def P11697606199496864247.Spec : Prop :=
  ∀ n, P11697606199496864247.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P12164608123503136714

`and(Δ[A195120(n+4)], A080757(n))`
-/

namespace A188086.P12164608123503136714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) (A080757 n)

end

end A188086.P12164608123503136714

namespace A188086

/-- `and(Δ[A195120(n+4)], A080757(n))` -/
def P12164608123503136714.Spec : Prop :=
  ∀ n, P12164608123503136714.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P14260388986794564044

`A275855(A276865(n+2)+n+1)`
-/

namespace A188086.P14260388986794564044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275855 (A276865 (n + 2) + (n + 1 : ℤ)).toNat

end

end A188086.P14260388986794564044

namespace A188086

/-- `A275855(A276865(n+2)+n+1)` -/
def P14260388986794564044.Spec : Prop :=
  ∀ n, P14260388986794564044.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P992848097344295008

`A188093(2*(n+1))*A188093(n+1)`
-/

namespace A188086.P992848097344295008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188093 (2 * (n + 1)) * A188093 (n + 1)

end

end A188086.P992848097344295008

namespace A188086

/-- `A188093(2*(n+1))*A188093(n+1)` -/
def P992848097344295008.Spec : Prop :=
  ∀ n, P992848097344295008.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P7621628329786874534

`A144612(2*n+1)*A144612(A138466(n+2))`
-/

namespace A188086.P7621628329786874534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144612 (2 * n + 1) * A144612 (A138466 (n + 2)).toNat

end

end A188086.P7621628329786874534

namespace A188086

/-- `A144612(2*n+1)*A144612(A138466(n+2))` -/
def P7621628329786874534.Spec : Prop :=
  ∀ n, P7621628329786874534.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P7596902435176282707

`A144612(A003511(2*(n+1))+8)`
-/

namespace A188086.P7596902435176282707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144612 (A003511 (2 * (n + 1)) + 8).toNat

end

end A188086.P7596902435176282707

namespace A188086

/-- `A144612(A003511(2*(n+1))+8)` -/
def P7596902435176282707.Spec : Prop :=
  ∀ n, P7596902435176282707.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P10073067278908707288

`A275855(A188070(2*(n+1))+8)`
-/

namespace A188086.P10073067278908707288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275855 (A188070 (2 * (n + 1)) + 8).toNat

end

end A188086.P10073067278908707288

namespace A188086

/-- `A275855(A188070(2*(n+1))+8)` -/
def P10073067278908707288.Spec : Prop :=
  ∀ n, P10073067278908707288.a n = A188086 (n + 1)

end A188086

/-! ## A188086.P12873073845002903508

`A194667(∑[n]+3)`
-/

namespace A188086.P12873073845002903508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194667 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A188086.P12873073845002903508

namespace A188086

/-- `A194667(∑[n]+3)` -/
def P12873073845002903508.Spec : Prop :=
  ∀ n, P12873073845002903508.a n = A188086 (n + 1)

end A188086

/-!
# A188087: Positions of 0 in A188086; complement of A188088.

The programs for A188087, the canonical program `A188087.P8249051813491709595` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188087 has offset 1).

The definition of A188087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188087.P4034270927064457096

`floor(∑[sqrt(gcd(3, n))])`
-/

namespace A188087.P4034270927064457096
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.gcd 3 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A188087.P4034270927064457096

namespace A188087

/-- `floor(∑[sqrt(gcd(3, n))])` -/
def P4034270927064457096.Spec : Prop :=
  ∀ n, P4034270927064457096.a n = A188087 (n + 1)

end A188087

/-! ## A188087.P14928204518795058921

`floor(∑[3^(char[3*n]/2)])`
-/

namespace A188087.P14928204518795058921
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ (((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℚ) / 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A188087.P14928204518795058921

namespace A188087

/-- `floor(∑[3^(char[3*n]/2)])` -/
def P14928204518795058921.Spec : Prop :=
  ∀ n, P14928204518795058921.a n = A188087 (n + 1)

end A188087

/-! ## A188087.P8249051813491709595

`A215781(round((n+2)/3))+n`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188087

/-- `A215781(round((n+2)/3))+n` -/
def P8249051813491709595.Spec : Prop :=
  ∀ n, P8249051813491709595.a n = A188087 (n + 1)

theorem P8249051813491709595.correct : P8249051813491709595.Spec := by
  intro n
  simp only [A188087, Nat.add_sub_cancel]

end A188087

/-! ## A188087.P11514658039237093982

`comp[A188068(n+1)*A188069(n+1)]`
-/

namespace A188087.P11514658039237093982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188068 (n + 1) * A188069 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188087.P11514658039237093982

namespace A188087

/-- `comp[A188068(n+1)*A188069(n+1)]` -/
def P11514658039237093982.Spec : Prop :=
  ∀ n, (P11514658039237093982.a n : ℤ) = A188087 (n + 1)

end A188087

/-! ## A188087.P15835640294012672137

`∪[A188084(n+1)-1, A188084(n+1)]`
-/

namespace A188087.P15835640294012672137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188084 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188087.P15835640294012672137

namespace A188087

/-- `∪[A188084(n+1)-1, A188084(n+1)]` -/
def P15835640294012672137.Spec : Prop :=
  ∀ n, (P15835640294012672137.a n : ℤ) = A188087 (n + 1)

end A188087

/-! ## A188087.P2978810799105127853

`∑[A080757(A002264(A088439(n)))]`
-/

namespace A188087.P2978810799105127853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080757 (A002264 (A088439 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188087.P2978810799105127853

namespace A188087

/-- `∑[A080757(A002264(A088439(n)))]` -/
def P2978810799105127853.Spec : Prop :=
  ∀ n, P2978810799105127853.a n = A188087 (n + 1)

end A188087

/-! ## A188087.P391628668237204596

`∑[A080757(A142150(A004396(n)))]`
-/

namespace A188087.P391628668237204596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080757 (A142150 (A004396 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188087.P391628668237204596

namespace A188087

/-- `∑[A080757(A142150(A004396(n)))]` -/
def P391628668237204596.Spec : Prop :=
  ∀ n, P391628668237204596.a n = A188087 (n + 1)

end A188087

/-! ## A188087.P10648525389147251694

`comp[(n+1)*A188086(n+1)]`
-/

namespace A188087.P10648525389147251694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188087.P10648525389147251694

namespace A188087

/-- `comp[(n+1)*A188086(n+1)]` -/
def P10648525389147251694.Spec : Prop :=
  ∀ n, (P10648525389147251694.a n : ℤ) = A188087 (n + 1)

end A188087

/-!
# A188088: Positions of 1 in A188086; complement of A188087.

The programs for A188088, the canonical program `A188088.P12262049233856946859` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188088 has offset 1).

The definition of A188088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188088.P18180068062378922188

`3*comp[floor(n*sqrt(3))]-2*(n+1)`
-/

namespace A188088.P18180068062378922188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (2 * (n + 1) : ℤ)

end

end A188088.P18180068062378922188

namespace A188088

/-- `3*comp[floor(n*sqrt(3))]-2*(n+1)` -/
def P18180068062378922188.Spec : Prop :=
  ∀ n, P18180068062378922188.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P12262049233856946859

`abs(3-A188074(n+1))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A188088

/-- `abs(3-A188074(n+1))` -/
def P12262049233856946859.Spec : Prop :=
  ∀ n, P12262049233856946859.a n = A188088 (n + 1)

theorem P12262049233856946859.correct : P12262049233856946859.Spec := by
  intro n
  simp only [A188088, Nat.add_sub_cancel]

end A188088

/-! ## A188088.P16983864405841657562

`A188069(A188070(n+1))`
-/

namespace A188088.P16983864405841657562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188069 (A188070 (n + 1)).toNat

end

end A188088.P16983864405841657562

namespace A188088

/-- `A188069(A188070(n+1))` -/
def P16983864405841657562.Spec : Prop :=
  ∀ n, P16983864405841657562.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P895405906203040315

`A188095(2*(n+1))`
-/

namespace A188088.P895405906203040315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (2 * (n + 1))

end

end A188088.P895405906203040315

namespace A188088

/-- `A188095(2*(n+1))` -/
def P895405906203040315.Spec : Prop :=
  ∀ n, P895405906203040315.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P2756847747194891507

`A188085(A054406(n+1))`
-/

namespace A188088.P2756847747194891507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (A054406 (n + 1)).toNat

end

end A188088.P2756847747194891507

namespace A188088

/-- `A188085(A054406(n+1))` -/
def P2756847747194891507.Spec : Prop :=
  ∀ n, P2756847747194891507.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P13354724173698696854

`∩[A188085(n+1)-1, A188085(n+1)]`
-/

namespace A188088.P13354724173698696854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188088.P13354724173698696854

namespace A188088

/-- `∩[A188085(n+1)-1, A188085(n+1)]` -/
def P13354724173698696854.Spec : Prop :=
  ∀ n, (P13354724173698696854.a n : ℤ) = A188088 (n + 1)

end A188088

/-! ## A188088.P17260100699158154430

`∩[A327181(n+1)-2, A327210(n+1)]`
-/

namespace A188088.P17260100699158154430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327181 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188088.P17260100699158154430

namespace A188088

/-- `∩[A327181(n+1)-2, A327210(n+1)]` -/
def P17260100699158154430.Spec : Prop :=
  ∀ n, (P17260100699158154430.a n : ℤ) = A188088 (n + 1)

end A188088

/-! ## A188088.P10285467401511622189

`A188072(2*A188070(n+1)-1)`
-/

namespace A188088.P10285467401511622189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (2 * A188070 (n + 1) - 1).toNat

end

end A188088.P10285467401511622189

namespace A188088

/-- `A188072(2*A188070(n+1)-1)` -/
def P10285467401511622189.Spec : Prop :=
  ∀ n, P10285467401511622189.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P6346030903562842725

`∩[A188084(2*n+1)-2, A327210(n+2)]`
-/

namespace A188088.P6346030903562842725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188084 (2 * n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327210 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188088.P6346030903562842725

namespace A188088

/-- `∩[A188084(2*n+1)-2, A327210(n+2)]` -/
def P6346030903562842725.Spec : Prop :=
  ∀ n, (P6346030903562842725.a n : ℤ) = A188088 (n + 1)

end A188088

/-! ## A188088.P14720245299244227833

`A003511(A054406(n+1)+A003511(n+1))`
-/

namespace A188088.P14720245299244227833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (A054406 (n + 1) + A003511 (n + 1)).toNat

end

end A188088.P14720245299244227833

namespace A188088

/-- `A003511(A054406(n+1)+A003511(n+1))` -/
def P14720245299244227833.Spec : Prop :=
  ∀ n, P14720245299244227833.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P11083944119892131829

`A023445(A188074(n+1))`
-/

namespace A188088.P11083944119892131829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A188074 (n + 1)).toNat

end

end A188088.P11083944119892131829

namespace A188088

/-- `A023445(A188074(n+1))` -/
def P11083944119892131829.Spec : Prop :=
  ∀ n, P11083944119892131829.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P449360181815320162

`filter[A090964(n), A188086(#)]`
-/

namespace A188088.P449360181815320162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P449360181815320162

namespace A188088

/-- `filter[A090964(n), A188086(#)]` -/
def P449360181815320162.Spec : Prop :=
  ∀ n, P449360181815320162.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P6729319707087693681

`filter[A092486(n), A188086(#)]`
-/

namespace A188088.P6729319707087693681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P6729319707087693681

namespace A188088

/-- `filter[A092486(n), A188086(#)]` -/
def P6729319707087693681.Spec : Prop :=
  ∀ n, P6729319707087693681.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P6718724367458659029

`filter[A116966(n), A188086(#)]`
-/

namespace A188088.P6718724367458659029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P6718724367458659029

namespace A188088

/-- `filter[A116966(n), A188086(#)]` -/
def P6718724367458659029.Spec : Prop :=
  ∀ n, P6718724367458659029.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P16345142287113146712

`filter[A133259(n), A188086(#)]`
-/

namespace A188088.P16345142287113146712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P16345142287113146712

namespace A188088

/-- `filter[A133259(n), A188086(#)]` -/
def P16345142287113146712.Spec : Prop :=
  ∀ n, P16345142287113146712.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P11848320721943697534

`filter[A140595(n), A188086(#)]`
-/

namespace A188088.P11848320721943697534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P11848320721943697534

namespace A188088

/-- `filter[A140595(n), A188086(#)]` -/
def P11848320721943697534.Spec : Prop :=
  ∀ n, P11848320721943697534.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P17894939072123041547

`filter[A263449(n), A188086(#)]`
-/

namespace A188088.P17894939072123041547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P17894939072123041547

namespace A188088

/-- `filter[A263449(n), A188086(#)]` -/
def P17894939072123041547.Spec : Prop :=
  ∀ n, P17894939072123041547.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P668050689269687377

`filter[A263694(n), A188086(#)]`
-/

namespace A188088.P668050689269687377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263694 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P668050689269687377

namespace A188088

/-- `filter[A263694(n), A188086(#)]` -/
def P668050689269687377.Spec : Prop :=
  ∀ n, P668050689269687377.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P2206120184862467575

`filter[A271830(n), A188086(#)]`
-/

namespace A188088.P2206120184862467575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P2206120184862467575

namespace A188088

/-- `filter[A271830(n), A188086(#)]` -/
def P2206120184862467575.Spec : Prop :=
  ∀ n, P2206120184862467575.a n = A188088 (n + 1)

end A188088

/-! ## A188088.P12121905436801182205

`filter[A271833(n), A188086(#)]`
-/

namespace A188088.P12121905436801182205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271833 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188086 (f1 j).toNat = 1) n)

end

end A188088.P12121905436801182205

namespace A188088

/-- `filter[A271833(n), A188086(#)]` -/
def P12121905436801182205.Spec : Prop :=
  ∀ n, P12121905436801182205.a n = A188088 (n + 1)

end A188088

/-!
# A188089: Positions of 0 in the zero-one sequence [nr+4r]-[nr]-[4r], where r=sqrt(3), n>=1.

The programs for A188089, the canonical program `A188089.P18310189432462336947` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188089 has offset 1).

The definition of A188089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188089.P16175844944417659121

`floor(floor((n+1)*(2+sqrt(3)))*(2+sqrt(3)))`
-/

namespace A188089.P16175844944417659121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(n + 1 : ℝ) * (2 + Real.sqrt (3 : ℝ))⌋ : ℝ) * (2 + Real.sqrt (3 : ℝ))⌋

end

end A188089.P16175844944417659121

namespace A188089

/-- `floor(floor((n+1)*(2+sqrt(3)))*(2+sqrt(3)))` -/
def P16175844944417659121.Spec : Prop :=
  ∀ n, P16175844944417659121.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P17103654423758478959

`∑[or(11, A276865(n+1))]`
-/

namespace A188089.P17103654423758478959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 11 (A276865 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188089.P17103654423758478959

namespace A188089

/-- `∑[or(11, A276865(n+1))]` -/
def P17103654423758478959.Spec : Prop :=
  ∀ n, P17103654423758478959.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P1536516317286811327

`∑[9+lcm(A007538(n+1), 2)]`
-/

namespace A188089.P1536516317286811327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 + Int.lcm (A007538 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188089.P1536516317286811327

namespace A188089

/-- `∑[9+lcm(A007538(n+1), 2)]` -/
def P1536516317286811327.Spec : Prop :=
  ∀ n, (P1536516317286811327.a n : ℤ) = A188089 (n + 1)

end A188089

/-! ## A188089.P18310189432462336947

`4*A003512(n+1)-(n+1)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188089

/-- `4*A003512(n+1)-(n+1)` -/
def P18310189432462336947.Spec : Prop :=
  ∀ n, P18310189432462336947.a n = A188089 (n + 1)

theorem P18310189432462336947.correct : P18310189432462336947.Spec := by
  intro n
  simp only [A188089, Nat.add_sub_cancel]

end A188089

/-! ## A188089.P15840915592682263752

`A188075(2+n)-4`
-/

namespace A188089.P15840915592682263752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188075 (2 + n) - 4

end

end A188089.P15840915592682263752

namespace A188089

/-- `A188075(2+n)-4` -/
def P15840915592682263752.Spec : Prop :=
  ∀ n, P15840915592682263752.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P8897227112387918812

`∑[abs(Δ[A188075(n+1)])]`
-/

namespace A188089.P8897227112387918812
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188075 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188089.P8897227112387918812

namespace A188089

/-- `∑[abs(Δ[A188075(n+1)])]` -/
def P8897227112387918812.Spec : Prop :=
  ∀ n, P8897227112387918812.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P12526501581850215593

`A188074(A054088(n+1))`
-/

namespace A188089.P12526501581850215593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188074 (A054088 (n + 1)).toNat

end

end A188089.P12526501581850215593

namespace A188089

/-- `A188074(A054088(n+1))` -/
def P12526501581850215593.Spec : Prop :=
  ∀ n, P12526501581850215593.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P18011858169969933679

`A182778(A003511(2*(n+1)))+n+2`
-/

namespace A188089.P18011858169969933679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182778 (A003511 (2 * (n + 1))).toNat + (n + 2 : ℤ)

end

end A188089.P18011858169969933679

namespace A188089

/-- `A182778(A003511(2*(n+1)))+n+2` -/
def P18011858169969933679.Spec : Prop :=
  ∀ n, P18011858169969933679.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P16454266867937109767

`A180123(A180123(n+1))+5`
-/

namespace A188089.P16454266867937109767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180123 (A180123 (n + 1)).toNat + 5

end

end A188089.P16454266867937109767

namespace A188089

/-- `A180123(A180123(n+1))+5` -/
def P16454266867937109767.Spec : Prop :=
  ∀ n, P16454266867937109767.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P16431598626182883952

`A080590(ceil((sqrt(3)+2)*(n+1))-1)+2`
-/

namespace A188089.P16431598626182883952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080590 (⌈(Real.sqrt (3 : ℝ) + 2) * (n + 1 : ℝ)⌉ - 1).toNat + 2

end

end A188089.P16431598626182883952

namespace A188089

/-- `A080590(ceil((sqrt(3)+2)*(n+1))-1)+2` -/
def P16431598626182883952.Spec : Prop :=
  ∀ n, P16431598626182883952.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P808801458053629706

`A003512(A003512(n+1))`
-/

namespace A188089.P808801458053629706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003512 (A003512 (n + 1)).toNat

end

end A188089.P808801458053629706

namespace A188089

/-- `A003512(A003512(n+1))` -/
def P808801458053629706.Spec : Prop :=
  ∀ n, P808801458053629706.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P1460511860214580807

`A081840(A188069(n+2))`
-/

namespace A188089.P1460511860214580807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081840 (A188069 (n + 2)).toNat

end

end A188089.P1460511860214580807

namespace A188089

/-- `A081840(A188069(n+2))` -/
def P1460511860214580807.Spec : Prop :=
  ∀ n, P1460511860214580807.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P8615175675917937281

`A004767(A054088(n+1)+n)-n`
-/

namespace A188089.P8615175675917937281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 (A054088 (n + 1) + (n : ℤ)).toNat - (n : ℤ)

end

end A188089.P8615175675917937281

namespace A188089

/-- `A004767(A054088(n+1)+n)-n` -/
def P8615175675917937281.Spec : Prop :=
  ∀ n, P8615175675917937281.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P5690140143544777407

`A008587(A182778(n+1)-(n+1))-A182778(n+1)`
-/

namespace A188089.P5690140143544777407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (A182778 (n + 1) - (n + 1 : ℤ)).toNat - A182778 (n + 1)

end

end A188089.P5690140143544777407

namespace A188089

/-- `A008587(A182778(n+1)-(n+1))-A182778(n+1)` -/
def P5690140143544777407.Spec : Prop :=
  ∀ n, P5690140143544777407.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P11111847704670271974

`A188091(A182778(n+1))`
-/

namespace A188089.P11111847704670271974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188091 (A182778 (n + 1)).toNat

end

end A188089.P11111847704670271974

namespace A188089

/-- `A188091(A182778(n+1))` -/
def P11111847704670271974.Spec : Prop :=
  ∀ n, P11111847704670271974.a n = A188089 (n + 1)

end A188089

/-! ## A188089.P5300229759775925484

`A023446(A188075(n+2))`
-/

namespace A188089.P5300229759775925484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A188075 (n + 2)).toNat

end

end A188089.P5300229759775925484

namespace A188089

/-- `A023446(A188075(n+2))` -/
def P5300229759775925484.Spec : Prop :=
  ∀ n, P5300229759775925484.a n = A188089 (n + 1)

end A188089

/-!
# A188090: [nr+kr]-[nr]-[kr], where r=sqrt(3), k=5, [ ]=floor.

The programs for A188090, the canonical program `A188090.P33254598537910454` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188090 has offset 1).

The definition of A188090 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9996 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188090.P5557237338146803104

`Δ[fp[A188092(n+1)]]`
-/

namespace A188090.P5557237338146803104
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188092 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188090.P5557237338146803104

namespace A188090

/-- `Δ[fp[A188092(n+1)]]` -/
def P5557237338146803104.Spec : Prop :=
  ∀ n, P5557237338146803104.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P13747742198790171800

`char[A188092(1+n)-1]`
-/

namespace A188090.P13747742198790171800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188092 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188090.P13747742198790171800

namespace A188090

/-- `char[A188092(1+n)-1]` -/
def P13747742198790171800.Spec : Prop :=
  ∀ n, (P13747742198790171800.a n : ℤ) = A188090 (n + 1)

end A188090

/-! ## A188090.P9351488501290919425

`1-char[A188091(n+1)-1]`
-/

namespace A188090.P9351488501290919425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188091 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A188090.P9351488501290919425

namespace A188090

/-- `1-char[A188091(n+1)-1]` -/
def P9351488501290919425.Spec : Prop :=
  ∀ n, P9351488501290919425.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P3147197455260337793

`A188093(1-a(n-1)+n)` with `a(0)=1`
-/

namespace A188090.P3147197455260337793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188093 (1 - a (n - 1) + (n : ℤ)).toNat

end

end A188090.P3147197455260337793

namespace A188090

/-- `A188093(1-a(n-1)+n)` -/
def P3147197455260337793.Spec : Prop :=
  ∀ n, P3147197455260337793.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P33254598537910454

`A188082(n+1)*A188082(n+5)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A188090

/-- `A188082(n+1)*A188082(n+5)` -/
def P33254598537910454.Spec : Prop :=
  ∀ n, P33254598537910454.a n = A188090 (n + 1)

theorem P33254598537910454.correct : P33254598537910454.Spec := by
  intro n
  simp only [A188090, Nat.add_sub_cancel]

end A188090

/-! ## A188090.P14923308749368948705

`A188076(n+6)`
-/

namespace A188090.P14923308749368948705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (n + 6)

end

end A188090.P14923308749368948705

namespace A188090

/-- `A188076(n+6)` -/
def P14923308749368948705.Spec : Prop :=
  ∀ n, P14923308749368948705.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P14555793732517470168

`A127001(A374005(n+1))`
-/

namespace A188090.P14555793732517470168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127001 (A374005 (n + 1)).toNat

end

end A188090.P14555793732517470168

namespace A188090

/-- `A127001(A374005(n+1))` -/
def P14555793732517470168.Spec : Prop :=
  ∀ n, P14555793732517470168.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P14205151611536481778

`A011655(A056525(2*n+1)+1)`
-/

namespace A188090.P14205151611536481778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (A056525 (2 * n + 1) + 1).toNat

end

end A188090.P14205151611536481778

namespace A188090

/-- `A011655(A056525(2*n+1)+1)` -/
def P14205151611536481778.Spec : Prop :=
  ∀ n, P14205151611536481778.a n = A188090 (n + 1)

end A188090

/-! ## A188090.P2945485997312537425

`(A255574(A156230(2*n+1))+1)%2`
-/

namespace A188090.P2945485997312537425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255574 (A156230 (2 * n + 1)).toNat + 1) 2

end

end A188090.P2945485997312537425

namespace A188090

/-- `(A255574(A156230(2*n+1))+1)%2` -/
def P2945485997312537425.Spec : Prop :=
  ∀ n, P2945485997312537425.a n = A188090 (n + 1)

end A188090

/-!
# A188091: Positions of 0 in A188090; complement of A188092.

The programs for A188091, the canonical program `A188091.P13272439363286867468` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188091 has offset 1).

The definition of A188091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188091.P13272439363286867468

`A188077(n+4)-5`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A188091

/-- `A188077(n+4)-5` -/
def P13272439363286867468.Spec : Prop :=
  ∀ n, P13272439363286867468.a n = A188091 (n + 1)

theorem P13272439363286867468.correct : P13272439363286867468.Spec := by
  intro n
  simp only [A188091, Nat.add_sub_cancel]

end A188091

/-! ## A188091.P1189641888941166972

`∑[abs(Δ[A188077(3+n)])]`
-/

namespace A188091.P1189641888941166972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (3 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P1189641888941166972

namespace A188091

/-- `∑[abs(Δ[A188077(3+n)])]` -/
def P1189641888941166972.Spec : Prop :=
  ∀ n, P1189641888941166972.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P1646383204101356342

`∑[A000027(Δ[A188077(n+3)])]`
-/

namespace A188091.P1646383204101356342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P1646383204101356342

namespace A188091

/-- `∑[A000027(Δ[A188077(n+3)])]` -/
def P1646383204101356342.Spec : Prop :=
  ∀ n, P1646383204101356342.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P14769791552264331268

`∑[A000961(Δ[A188077(n+3)])]`
-/

namespace A188091.P14769791552264331268
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P14769791552264331268

namespace A188091

/-- `∑[A000961(Δ[A188077(n+3)])]` -/
def P14769791552264331268.Spec : Prop :=
  ∀ n, P14769791552264331268.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P2928427409407071331

`∑[A001935(Δ[A188077(n+3)])]`
-/

namespace A188091.P2928427409407071331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001935 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P2928427409407071331

namespace A188091

/-- `∑[A001935(Δ[A188077(n+3)])]` -/
def P2928427409407071331.Spec : Prop :=
  ∀ n, P2928427409407071331.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P1212011966994253693

`∑[A004278(Δ[A188077(n+3)])]`
-/

namespace A188091.P1212011966994253693
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P1212011966994253693

namespace A188091

/-- `∑[A004278(Δ[A188077(n+3)])]` -/
def P1212011966994253693.Spec : Prop :=
  ∀ n, P1212011966994253693.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P10763335385274451269

`∑[A005349(Δ[A188077(n+3)])]`
-/

namespace A188091.P10763335385274451269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005349 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P10763335385274451269

namespace A188091

/-- `∑[A005349(Δ[A188077(n+3)])]` -/
def P10763335385274451269.Spec : Prop :=
  ∀ n, P10763335385274451269.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P10489477031706542734

`∑[A005941(Δ[A188077(n+3)])]`
-/

namespace A188091.P10489477031706542734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188077 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005941 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188091.P10489477031706542734

namespace A188091

/-- `∑[A005941(Δ[A188077(n+3)])]` -/
def P10489477031706542734.Spec : Prop :=
  ∀ n, P10489477031706542734.a n = A188091 (n + 1)

end A188091

/-! ## A188091.P14318269300997789325

`∩[A188094(n+1)+1, A188094(n+1)]`
-/

namespace A188091.P14318269300997789325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188094 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188091.P14318269300997789325

namespace A188091

/-- `∩[A188094(n+1)+1, A188094(n+1)]` -/
def P14318269300997789325.Spec : Prop :=
  ∀ n, (P14318269300997789325.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P8577511715612084263

`comp[A188092(n+1)-1]+1`
-/

namespace A188091.P8577511715612084263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188092 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188091.P8577511715612084263

namespace A188091

/-- `comp[A188092(n+1)-1]+1` -/
def P8577511715612084263.Spec : Prop :=
  ∀ n, (P8577511715612084263.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P16685098155051960792

`lt[(n+1)*A188090(n+1), 1]+1`
-/

namespace A188091.P16685098155051960792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188090 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A188091.P16685098155051960792

namespace A188091

/-- `lt[(n+1)*A188090(n+1), 1]+1` -/
def P16685098155051960792.Spec : Prop :=
  ∀ n, (P16685098155051960792.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P8116778160571325095

`lt[n*A188076(n+5), n]`
-/

namespace A188091.P8116778160571325095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A188076 (n + 5)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A188091.P8116778160571325095

namespace A188091

/-- `lt[n*A188076(n+5), n]` -/
def P8116778160571325095.Spec : Prop :=
  ∀ n, (P8116778160571325095.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P15336632410494154052

`comp[(n+1)*A188090(n+1)]`
-/

namespace A188091.P15336632410494154052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188091.P15336632410494154052

namespace A188091

/-- `comp[(n+1)*A188090(n+1)]` -/
def P15336632410494154052.Spec : Prop :=
  ∀ n, (P15336632410494154052.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P15161315425168863525

`comp[n-2-2*A188076(n+2)]+1`
-/

namespace A188091.P15161315425168863525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 - 2 * A188076 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188091.P15161315425168863525

namespace A188091

/-- `comp[n-2-2*A188076(n+2)]+1` -/
def P15161315425168863525.Spec : Prop :=
  ∀ n, (P15161315425168863525.a n : ℤ) = A188091 (n + 1)

end A188091

/-! ## A188091.P11061514229551260277

`eq[1, A188090(A233583(n+1))+1]`
-/

namespace A188091.P11061514229551260277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188090 (A233583 (n + 1)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A188091.P11061514229551260277

namespace A188091

/-- `eq[1, A188090(A233583(n+1))+1]` -/
def P11061514229551260277.Spec : Prop :=
  ∀ n, (P11061514229551260277.a n : ℤ) = A188091 (n + 1)

end A188091

/-!
# A188092: Positions of 1 in A188090; complement of A188091.

The programs for A188092, the canonical program `A188092.P5511721666516196798` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188092 has offset 1).

The definition of A188092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188092.P7853459684228097637

`∪[A188095(n+1)+1, A188095(n+1)]`
-/

namespace A188092.P7853459684228097637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188092.P7853459684228097637

namespace A188092

/-- `∪[A188095(n+1)+1, A188095(n+1)]` -/
def P7853459684228097637.Spec : Prop :=
  ∀ n, (P7853459684228097637.a n : ℤ) = A188092 (n + 1)

end A188092

/-! ## A188092.P5511721666516196798

`A188078(n+3)-5`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188092

/-- `A188078(n+3)-5` -/
def P5511721666516196798.Spec : Prop :=
  ∀ n, P5511721666516196798.a n = A188092 (n + 1)

theorem P5511721666516196798.correct : P5511721666516196798.Spec := by
  intro n
  simp only [A188092, Nat.add_sub_cancel]

end A188092

/-! ## A188092.P17843145777331176523

`record[(1+n)*A188090(n+1)]`
-/

namespace A188092.P17843145777331176523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A188090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188092.P17843145777331176523

namespace A188092

/-- `record[(1+n)*A188090(n+1)]` -/
def P17843145777331176523.Spec : Prop :=
  ∀ n, P17843145777331176523.a n = A188092 (n + 1)

end A188092

/-! ## A188092.P17057701971120321096

`filter[A003511(n+1), A188090(#)]`
-/

namespace A188092.P17057701971120321096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188090 (f1 j).toNat = 1) n)

end

end A188092.P17057701971120321096

namespace A188092

/-- `filter[A003511(n+1), A188090(#)]` -/
def P17057701971120321096.Spec : Prop :=
  ∀ n, P17057701971120321096.a n = A188092 (n + 1)

end A188092

/-! ## A188092.P15928010067483788184

`lt[0, A188076(n+5)*(n+1)]`
-/

namespace A188092.P15928010067483788184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188076 (n + 5) * (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A188092.P15928010067483788184

namespace A188092

/-- `lt[0, A188076(n+5)*(n+1)]` -/
def P15928010067483788184.Spec : Prop :=
  ∀ n, (P15928010067483788184.a n : ℤ) = A188092 (n + 1)

end A188092

/-! ## A188092.P9174020760096227623

`filter[A054086(n+1), A188090(#)]`
-/

namespace A188092.P9174020760096227623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188090 (f1 j).toNat = 1) n)

end

end A188092.P9174020760096227623

namespace A188092

/-- `filter[A054086(n+1), A188090(#)]` -/
def P9174020760096227623.Spec : Prop :=
  ∀ n, P9174020760096227623.a n = A188092 (n + 1)

end A188092

/-! ## A188092.P14151614830436417151

`filter[A038459(n+1), A188090(#)]`
-/

namespace A188092.P14151614830436417151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188090 (f1 j).toNat = 1) n)

end

end A188092.P14151614830436417151

namespace A188092

/-- `filter[A038459(n+1), A188090(#)]` -/
def P14151614830436417151.Spec : Prop :=
  ∀ n, P14151614830436417151.a n = A188092 (n + 1)

end A188092

/-! ## A188092.P13524167242886594007

`eq[A054977(n), A188090(A233583(n+1))]`
-/

namespace A188092.P13524167242886594007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188090 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188092.P13524167242886594007

namespace A188092

/-- `eq[A054977(n), A188090(A233583(n+1))]` -/
def P13524167242886594007.Spec : Prop :=
  ∀ n, (P13524167242886594007.a n : ℤ) = A188092 (n + 1)

end A188092

/-! ## A188092.P13925352088449964029

`eq[A057427(n), A188090(A233583(n+1))]`
-/

namespace A188092.P13925352088449964029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188090 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188092.P13925352088449964029

namespace A188092

/-- `eq[A057427(n), A188090(A233583(n+1))]` -/
def P13925352088449964029.Spec : Prop :=
  ∀ n, (P13925352088449964029.a n : ℤ) = A188092 (n + 1)

end A188092

/-! ## A188092.P10450401665436466360

`eq[-A188090(A233583(n+1)), A057428(n)]`
-/

namespace A188092.P10450401665436466360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A188090 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188092.P10450401665436466360

namespace A188092

/-- `eq[-A188090(A233583(n+1)), A057428(n)]` -/
def P10450401665436466360.Spec : Prop :=
  ∀ n, (P10450401665436466360.a n : ℤ) = A188092 (n + 1)

end A188092

/-! ## A188092.P6840267998014035460

`eq[A019431(2*n), A188090(A233583(n+1))]`
-/

namespace A188092.P6840267998014035460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019431 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188090 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A188092.P6840267998014035460

namespace A188092

/-- `eq[A019431(2*n), A188090(A233583(n+1))]` -/
def P6840267998014035460.Spec : Prop :=
  ∀ n, (P6840267998014035460.a n : ℤ) = A188092 (n + 1)

end A188092

/-!
# A188093: [nr+kr]-[nr]-[kr], where r=sqrt(3), k=6, [ ]=floor.

The programs for A188093, the canonical program `A188093.P3936759761348455546` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188093 has offset 1).

The definition of A188093 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188093.P9885824369811577482

`Δ[fp[A188095(n+1)]]`
-/

namespace A188093.P9885824369811577482
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A188093.P9885824369811577482

namespace A188093

/-- `Δ[fp[A188095(n+1)]]` -/
def P9885824369811577482.Spec : Prop :=
  ∀ n, P9885824369811577482.a n = A188093 (n + 1)

end A188093

/-! ## A188093.P13234644751299925051

`char[A188095(1+n)-1]`
-/

namespace A188093.P13234644751299925051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A188093.P13234644751299925051

namespace A188093

/-- `char[A188095(1+n)-1]` -/
def P13234644751299925051.Spec : Prop :=
  ∀ n, (P13234644751299925051.a n : ℤ) = A188093 (n + 1)

end A188093

/-! ## A188093.P3936759761348455546

`char[A188081(1+n)-7]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A188093

/-- `char[A188081(1+n)-7]` -/
def P3936759761348455546.Spec : Prop :=
  ∀ n, (P3936759761348455546.a n : ℤ) = A188093 (n + 1)

theorem P3936759761348455546.correct : P3936759761348455546.Spec := by
  intro n
  simp only [A188093, Nat.add_sub_cancel]

end A188093

/-! ## A188093.P13651348117653889027

`A188090(n+1+a(n-1))` with `a(0)=1`
-/

namespace A188093.P13651348117653889027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188090 ((n + 1 : ℤ) + a (n - 1)).toNat

end

end A188093.P13651348117653889027

namespace A188093

/-- `A188090(n+1+a(n-1))` -/
def P13651348117653889027.Spec : Prop :=
  ∀ n, P13651348117653889027.a n = A188093 (n + 1)

end A188093

/-! ## A188093.P7224726882784033184

`min(A188090(n+1), A188090(n+2))`
-/

namespace A188093.P7224726882784033184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A188090 (n + 1)) (A188090 (n + 2))

end

end A188093.P7224726882784033184

namespace A188093

/-- `min(A188090(n+1), A188090(n+2))` -/
def P7224726882784033184.Spec : Prop :=
  ∀ n, P7224726882784033184.a n = A188093 (n + 1)

end A188093

/-! ## A188093.P10820567705968050292

`A188086(n+1)+A188086(n+4)`
-/

namespace A188093.P10820567705968050292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188086 (n + 1) + A188086 (n + 4)

end

end A188093.P10820567705968050292

namespace A188093

/-- `A188086(n+1)+A188086(n+4)` -/
def P10820567705968050292.Spec : Prop :=
  ∀ n, P10820567705968050292.a n = A188093 (n + 1)

end A188093

/-! ## A188093.P4220326774245215946

`A188079(n+7)`
-/

namespace A188093.P4220326774245215946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188079 (n + 7)

end

end A188093.P4220326774245215946

namespace A188093

/-- `A188079(n+7)` -/
def P4220326774245215946.Spec : Prop :=
  ∀ n, P4220326774245215946.a n = A188093 (n + 1)

end A188093

/-! ## A188093.P4951842428523123771

`A127001(A374007(n+1))`
-/

namespace A188093.P4951842428523123771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127001 (A374007 (n + 1)).toNat

end

end A188093.P4951842428523123771

namespace A188093

/-- `A127001(A374007(n+1))` -/
def P4951842428523123771.Spec : Prop :=
  ∀ n, P4951842428523123771.a n = A188093 (n + 1)

end A188093

/-!
# A188094: Positions of 0 in A188093; complement of A188095.

The programs for A188094, the canonical program `A188094.P3541759424176705084` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188094 has offset 1).

The definition of A188094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188094.P2847317350616971353

`comp[A188095(n+1)-1]+1`
-/

namespace A188094.P2847317350616971353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188095 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A188094.P2847317350616971353

namespace A188094

/-- `comp[A188095(n+1)-1]+1` -/
def P2847317350616971353.Spec : Prop :=
  ∀ n, (P2847317350616971353.a n : ℤ) = A188094 (n + 1)

end A188094

/-! ## A188094.P3541759424176705084

`∪[A188091(n+1)-1, A188091(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A188094

/-- `∪[A188091(n+1)-1, A188091(n+1)]` -/
def P3541759424176705084.Spec : Prop :=
  ∀ n, (P3541759424176705084.a n : ℤ) = A188094 (n + 1)

theorem P3541759424176705084.correct : P3541759424176705084.Spec := by
  intro n
  simp only [A188094, Nat.add_sub_cancel]

end A188094

/-! ## A188094.P15749249534634711582

`A188080(6+n)-6`
-/

namespace A188094.P15749249534634711582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (6 + n) - 6

end

end A188094.P15749249534634711582

namespace A188094

/-- `A188080(6+n)-6` -/
def P15749249534634711582.Spec : Prop :=
  ∀ n, P15749249534634711582.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P9211483124976298281

`∑[abs(Δ[A188080(n+5)])]`
-/

namespace A188094.P9211483124976298281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P9211483124976298281

namespace A188094

/-- `∑[abs(Δ[A188080(n+5)])]` -/
def P9211483124976298281.Spec : Prop :=
  ∀ n, P9211483124976298281.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P6004582413503293462

`∑[A000041(Δ[A188080(n+5)])]`
-/

namespace A188094.P6004582413503293462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P6004582413503293462

namespace A188094

/-- `∑[A000041(Δ[A188080(n+5)])]` -/
def P6004582413503293462.Spec : Prop :=
  ∀ n, P6004582413503293462.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P15372336239979714534

`∑[A005117(Δ[A188080(n+5)])]`
-/

namespace A188094.P15372336239979714534
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P15372336239979714534

namespace A188094

/-- `∑[A005117(Δ[A188080(n+5)])]` -/
def P15372336239979714534.Spec : Prop :=
  ∀ n, P15372336239979714534.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P8145456720664248708

`∑[A006530(Δ[A188080(n+5)])]`
-/

namespace A188094.P8145456720664248708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P8145456720664248708

namespace A188094

/-- `∑[A006530(Δ[A188080(n+5)])]` -/
def P8145456720664248708.Spec : Prop :=
  ∀ n, P8145456720664248708.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P11860206354264664866

`∑[A014963(Δ[A188080(n+5)])]`
-/

namespace A188094.P11860206354264664866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P11860206354264664866

namespace A188094

/-- `∑[A014963(Δ[A188080(n+5)])]` -/
def P11860206354264664866.Spec : Prop :=
  ∀ n, P11860206354264664866.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P6031777733993328665

`∑[A020639(Δ[A188080(n+5)])]`
-/

namespace A188094.P6031777733993328665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P6031777733993328665

namespace A188094

/-- `∑[A020639(Δ[A188080(n+5)])]` -/
def P6031777733993328665.Spec : Prop :=
  ∀ n, P6031777733993328665.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P14185290345503896072

`∑[A213921(Δ[A188080(n+5)])]`
-/

namespace A188094.P14185290345503896072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213921 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P14185290345503896072

namespace A188094

/-- `∑[A213921(Δ[A188080(n+5)])]` -/
def P14185290345503896072.Spec : Prop :=
  ∀ n, P14185290345503896072.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P4794281609835744028

`∑[Δ[A188080(n+5)]%A017341(n)]`
-/

namespace A188094.P4794281609835744028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A017341 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188094.P4794281609835744028

namespace A188094

/-- `∑[Δ[A188080(n+5)]%A017341(n)]` -/
def P4794281609835744028.Spec : Prop :=
  ∀ n, P4794281609835744028.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P3806384744820261844

`Δ[A188080(n+5)]+a(-A024000(n))` with `a(0)=2`
-/

namespace A188094.P3806384744820261844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (n + 1) - f1 n + a (-A024000 n).toNat

end

end A188094.P3806384744820261844

namespace A188094

/-- `Δ[A188080(n+5)]+a(-A024000(n))` -/
def P3806384744820261844.Spec : Prop :=
  ∀ n, P3806384744820261844.a n = A188094 (n + 1)

end A188094

/-! ## A188094.P2909713562630447722

`comp[(n+1)*A188093(n+1)]`
-/

namespace A188094.P2909713562630447722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188094.P2909713562630447722

namespace A188094

/-- `comp[(n+1)*A188093(n+1)]` -/
def P2909713562630447722.Spec : Prop :=
  ∀ n, (P2909713562630447722.a n : ℤ) = A188094 (n + 1)

end A188094

/-!
# A188095: Positions of 1 in A188093; complement of A188094.

The programs for A188095, the canonical program `A188095.P11723710385775795557` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188095 has offset 1).

The definition of A188095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5941 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188095.P4411735163267871096

`A188081(n+2)-6`
-/

namespace A188095.P4411735163267871096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 2) - 6

end

end A188095.P4411735163267871096

namespace A188095

/-- `A188081(n+2)-6` -/
def P4411735163267871096.Spec : Prop :=
  ∀ n, P4411735163267871096.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P728468291704563059

`∑[Δ[A188081(n+1)]%(n+3)]`
-/

namespace A188095.P728468291704563059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188081 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188095.P728468291704563059

namespace A188095

/-- `∑[Δ[A188081(n+1)]%(n+3)]` -/
def P728468291704563059.Spec : Prop :=
  ∀ n, P728468291704563059.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P4936139252604794267

`∑[A188081(n+2)%A188081(n+1)]`
-/

namespace A188095.P4936139252604794267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188081 (n + 2)) (A188081 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188095.P4936139252604794267

namespace A188095

/-- `∑[A188081(n+2)%A188081(n+1)]` -/
def P4936139252604794267.Spec : Prop :=
  ∀ n, P4936139252604794267.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P12657711874762513227

`comp[A188080(1+n)-6]`
-/

namespace A188095.P12657711874762513227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (1 + n) - 6

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A188095.P12657711874762513227

namespace A188095

/-- `comp[A188080(1+n)-6]` -/
def P12657711874762513227.Spec : Prop :=
  ∀ n, (P12657711874762513227.a n : ℤ) = A188095 (n + 1)

end A188095

/-! ## A188095.P11723710385775795557

`∩[A188092(n+1)-1, A188092(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A188095

/-- `∩[A188092(n+1)-1, A188092(n+1)]` -/
def P11723710385775795557.Spec : Prop :=
  ∀ n, (P11723710385775795557.a n : ℤ) = A188095 (n + 1)

theorem P11723710385775795557.correct : P11723710385775795557.Spec := by
  intro n
  simp only [A188095, Nat.add_sub_cancel]

end A188095

/-! ## A188095.P851322175103552348

`record[(n+1)*A188093(n+1)]`
-/

namespace A188095.P851322175103552348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188095.P851322175103552348

namespace A188095

/-- `record[(n+1)*A188093(n+1)]` -/
def P851322175103552348.Spec : Prop :=
  ∀ n, P851322175103552348.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P2314745238098656596

`filter[A003511(n+1), A188093(#)]`
-/

namespace A188095.P2314745238098656596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P2314745238098656596

namespace A188095

/-- `filter[A003511(n+1), A188093(#)]` -/
def P2314745238098656596.Spec : Prop :=
  ∀ n, P2314745238098656596.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P1871452256133945536

`filter[A132999(n+1), A188093(#)]`
-/

namespace A188095.P1871452256133945536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P1871452256133945536

namespace A188095

/-- `filter[A132999(n+1), A188093(#)]` -/
def P1871452256133945536.Spec : Prop :=
  ∀ n, P1871452256133945536.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P5341334841474730009

`filter[A188072(n+1), A188093(#)]`
-/

namespace A188095.P5341334841474730009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188072 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P5341334841474730009

namespace A188095

/-- `filter[A188072(n+1), A188093(#)]` -/
def P5341334841474730009.Spec : Prop :=
  ∀ n, P5341334841474730009.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P9884026997931179972

`filter[A188080(n+1), A188093(#)]`
-/

namespace A188095.P9884026997931179972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P9884026997931179972

namespace A188095

/-- `filter[A188080(n+1), A188093(#)]` -/
def P9884026997931179972.Spec : Prop :=
  ∀ n, P9884026997931179972.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P2996400787375405861

`record[(abs(n-2)-1)*A188079(n+3)]`
-/

namespace A188095.P2996400787375405861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|(n : ℤ) - 2| - 1) * A188079 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188095.P2996400787375405861

namespace A188095

/-- `record[(abs(n-2)-1)*A188079(n+3)]` -/
def P2996400787375405861.Spec : Prop :=
  ∀ n, P2996400787375405861.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P14006451060794681793

`A023448(A188081(n+2))`
-/

namespace A188095.P14006451060794681793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A188081 (n + 2)).toNat

end

end A188095.P14006451060794681793

namespace A188095

/-- `A023448(A188081(n+2))` -/
def P14006451060794681793.Spec : Prop :=
  ∀ n, P14006451060794681793.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P696181356941987793

`filter[A054086(n+1), A188093(#)]`
-/

namespace A188095.P696181356941987793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P696181356941987793

namespace A188095

/-- `filter[A054086(n+1), A188093(#)]` -/
def P696181356941987793.Spec : Prop :=
  ∀ n, P696181356941987793.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P1660237343960407959

`filter[A038459(n+1), A188093(#)]`
-/

namespace A188095.P1660237343960407959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P1660237343960407959

namespace A188095

/-- `filter[A038459(n+1), A188093(#)]` -/
def P1660237343960407959.Spec : Prop :=
  ∀ n, P1660237343960407959.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P1115487521272615473

`filter[A072442(n), A188093(#)]`
-/

namespace A188095.P1115487521272615473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P1115487521272615473

namespace A188095

/-- `filter[A072442(n), A188093(#)]` -/
def P1115487521272615473.Spec : Prop :=
  ∀ n, P1115487521272615473.a n = A188095 (n + 1)

end A188095

/-! ## A188095.P15193108273355344371

`filter[A115510(n+1), A188093(#)]`
-/

namespace A188095.P15193108273355344371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115510 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188093 (f1 j).toNat = 1) n)

end

end A188095.P15193108273355344371

namespace A188095

/-- `filter[A115510(n+1), A188093(#)]` -/
def P15193108273355344371.Spec : Prop :=
  ∀ n, P15193108273355344371.a n = A188095 (n + 1)

end A188095

/-!
# A188096: Number of (n+3)X(n+3) binary arrays with every 4X4 subblock commuting with each horizontal and vertical neighbor 4X4 subblock.

The programs for A188096, there is no canonical definition to state claims against.
-/

/-! ## A188096.P17077334226039444145

`A188105(∑[4*n]+1)`
-/

namespace A188096.P17077334226039444145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188105 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188096.P17077334226039444145

/-!
# A188097: Number of (n+3) X 4 binary arrays with every 4 X 4 subblock commuting with each horizontal and vertical neighbor 4 X 4 subblock.

The programs for A188097, there is no canonical definition to state claims against.
-/

/-! ## A188097.P7811998677987145337

`A188105(1+∑[n])`
-/

namespace A188097.P7811998677987145337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188105 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A188097.P7811998677987145337

/-!
# A188098: Number of (n+3) X 5 binary arrays with every 4 X 4 subblock commuting with each horizontal and vertical neighbor 4 X 4 subblock.

The programs for A188098, there is no canonical definition to state claims against.
-/

/-! ## A188098.P2402548773665076396

`A188105(∑[1+n]+2)`
-/

namespace A188098.P2402548773665076396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188105 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A188098.P2402548773665076396

/-! ## A188098.P13712409675430209414

`Δ[A188105(A133263(n))+a(n-1)]` with `a(0)=1`
-/

namespace A188098.P13712409675430209414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A188105 (A133263 n).toNat + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188098.P13712409675430209414

/-!
# A188099: Number of (n+3) X 6 binary arrays with every 4 X 4 subblock commuting with each horizontal and vertical neighbor 4 X 4 subblock.

The programs for A188099, there is no canonical definition to state claims against.
-/

/-! ## A188099.P2362954086087572376

`A188105(∑[2+n]+4)`
-/

namespace A188099.P2362954086087572376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188105 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188099.P2362954086087572376

