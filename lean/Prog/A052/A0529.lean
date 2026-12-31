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
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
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
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.Generated.bitwise_constants
import Tactics.Generated.bitwise_constants_window
import Tactics.Generated.floor_residues
import Tactics.Generated.floor_residues_references
import Tactics.Generated.induction_first_order
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.generating_function_floor
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A052900: Expansion of (1-x)/(1-x-3x^3).

The programs for A052900, the canonical program `A052900.P6166469893920020732` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052900 has offset 0).

The definition of A052900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-3x^3))` (program `A052900.P6166469893920020732`, by `A052900.P6166469893920020732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052900.P6166469893920020732

`ogf((1-x)/(1-x-3x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052900

/-- `ogf((1-x)/(1-x-3x^3))` -/
def P6166469893920020732.Spec : Prop :=
  ∀ n, P6166469893920020732.a n = A052900 n

theorem P6166469893920020732.correct : P6166469893920020732.Spec := by
  intro n
  simp only [A052900]

end A052900

/-! ## A052900.P4281674509526532003

`3*a(n-3)+a(n-1)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A052900.P4281674509526532003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  3 * a (n - 3) + a (n - 1)

end

end A052900.P4281674509526532003

namespace A052900

/-- `3*a(n-3)+a(n-1)` -/
def P4281674509526532003.Spec : Prop :=
  ∀ n, (P4281674509526532003.a n : ℤ) = A052900 n

/-- Found by the tactic `generating_function`. -/
theorem P4281674509526532003.correct : P4281674509526532003.Spec := by
  sequence_tactic Tactics.generating_function [A052900] [A052900.P4281674509526532003.a, A052900.P6166469893920020732.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -3], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052900

/-! ## A052900.P10822216509825841842

`a(n-1)-3*round(-a(n-3))` with `a(0)=1, a(1)=0, a(2)=0`

`round` is left out, it is the identity on integers.
-/

namespace A052900.P10822216509825841842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 1) - 3 * (-a (n - 3))

end

end A052900.P10822216509825841842

namespace A052900

/-- `a(n-1)-3*round(-a(n-3))` -/
def P10822216509825841842.Spec : Prop :=
  ∀ n, P10822216509825841842.a n = A052900 n

/-- Found by the tactic `generating_function`. -/
theorem P10822216509825841842.correct : P10822216509825841842.Spec := by
  sequence_tactic Tactics.generating_function [A052900] [A052900.P10822216509825841842.a, A052900.P6166469893920020732.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -3], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052900

/-! ## A052900.P13345449334824226612

`4*a(n-3)-(a(n-3)-a(n-1))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A052900.P13345449334824226612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  4 * a (n - 3) - (a (n - 3) - a (n - 1))

end

end A052900.P13345449334824226612

namespace A052900

/-- `4*a(n-3)-(a(n-3)-a(n-1))` -/
def P13345449334824226612.Spec : Prop :=
  ∀ n, P13345449334824226612.a n = A052900 n

/-- Found by the tactic `generating_function`. -/
theorem P13345449334824226612.correct : P13345449334824226612.Spec := by
  sequence_tactic Tactics.generating_function [A052900] [A052900.P13345449334824226612.a, A052900.P6166469893920020732.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -3], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052900

/-! ## A052900.P1683282401444285937

`a(n-1)+a(n-3)+a(n-3)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A052900.P1683282401444285937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 1) + (a (n - 3) + (a (n - 3) + a (n - 3)))

end

end A052900.P1683282401444285937

namespace A052900

/-- `a(n-1)+a(n-3)+a(n-3)+a(n-3)` -/
def P1683282401444285937.Spec : Prop :=
  ∀ n, (P1683282401444285937.a n : ℤ) = A052900 n

/-- Found by the tactic `generating_function`. -/
theorem P1683282401444285937.correct : P1683282401444285937.Spec := by
  sequence_tactic Tactics.generating_function [A052900] [A052900.P1683282401444285937.a, A052900.P6166469893920020732.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -3], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052900

/-! ## A052900.P10980787574465255713

`Δ[Δ[A084386(n+1)/3]]`
-/

namespace A052900.P10980787574465255713
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084386 (n + 1) : ℚ) / 3

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052900.P10980787574465255713

namespace A052900

/-- `Δ[Δ[A084386(n+1)/3]]` -/
def P10980787574465255713.Spec : Prop :=
  ∀ n, P10980787574465255713.a n = (A052900 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10980787574465255713.correct : P10980787574465255713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052900] [A052900.P10980787574465255713.f2, A052900.P10980787574465255713.f1, A052900.P10980787574465255713.a, A052900.P6166469893920020732.a] [A084386, A084386.P6435567352303681928.a]

end A052900

/-!
# A052901: Periodic with period 3: a(3n)=3, a(3n+1)=a(3n+2)=2.

The programs for A052901, the canonical program `A052901.P5833072980416395154` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052901 has offset 0).

The definition of A052901 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052901.P5833072980416395154

`ogf((3+2x+2x^2)/(1-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052901

/-- `ogf((3+2x+2x^2)/(1-x^3))` -/
def P5833072980416395154.Spec : Prop :=
  ∀ n, P5833072980416395154.a n = A052901 n

theorem P5833072980416395154.correct : P5833072980416395154.Spec := by
  intro n
  simp only [A052901]

end A052901

/-!
# A052902: Take n-th prime p, let P = all primes that can be obtained by permuting the digits of p and possibly omitting zeros; a(n) = |p-q| where q in P is the closest to p but different from p (a(n)=0 if no such q exists).

The programs for A052902, there is no canonical definition to state claims against.
-/

/-! ## A052902.P17267079057808072405

`18*A052998(n+1)`
-/

namespace A052902.P17267079057808072405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A052998 (n + 1)

end

end A052902.P17267079057808072405

/-! ## A052902.P465588505629391433

`A008600(A052998(1+n))`
-/

namespace A052902.P465588505629391433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008600 (A052998 (1 + n)).toNat

end

end A052902.P465588505629391433

/-! ## A052902.P1474451896273454947

`A004236(6^A052998(n+1))`
-/

namespace A052902.P1474451896273454947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004236 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A052998 (n + 1) : ℤ))).toNat

end

end A052902.P1474451896273454947

/-!
# A052903: Expansion of (1-x^3)/(1-2x-x^3+x^4).

The programs for A052903, the canonical program `A052903.P13101012123192536246` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052903 has offset 0).

The definition of A052903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^3)/(1-2x-x^3+x^4))` (program `A052903.P13101012123192536246`, by `A052903.P13101012123192536246.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052903.P13101012123192536246

`ogf((1-x^3)/(1-2x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052903

/-- `ogf((1-x^3)/(1-2x-x^3+x^4))` -/
def P13101012123192536246.Spec : Prop :=
  ∀ n, P13101012123192536246.a n = A052903 n

theorem P13101012123192536246.correct : P13101012123192536246.Spec := by
  intro n
  simp only [A052903]

end A052903

/-! ## A052903.P13045907945168294993

`∑[A052908(n)]`
-/

namespace A052903.P13045907945168294993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052903.P13045907945168294993

namespace A052903

/-- `∑[A052908(n)]` -/
def P13045907945168294993.Spec : Prop :=
  ∀ n, P13045907945168294993.a n = A052903 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13045907945168294993.correct : P13045907945168294993.Spec := by
  sequence_tactic Tactics.common_recurrence [A052903] [A052903.P13045907945168294993.f1, A052903.P13045907945168294993.a, A052903.P13101012123192536246.a] [A052908, A052908.P4144264818074347102.a] {expansion := "canonical", numerator := [1, 0, 0, -1], denominator := [1, -2, 0, -1, 1], common := [1, -3, 2, -1, 2, -1], part := [1, -2, 0, -1, 1], cofactor := [1, -1], base := 5, partial_sum := 1, terms := [[[1, -1, 0, -1, 1], [1, -2, 0, -1, 1], [1], 0, 0, []]]}

end A052903

/-! ## A052903.P993152169887703764

`A052908(n%n²)+a(n-1)` with `a(0)=1`
-/

namespace A052903.P993152169887703764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052908 (n % n ^ 2) + a (n - 1)

end

end A052903.P993152169887703764

namespace A052903

/-- `A052908(n%n²)+a(n-1)` -/
def P993152169887703764.Spec : Prop :=
  ∀ n, P993152169887703764.a n = A052903 n

end A052903

/-! ## A052903.P3467901239142456327

`A052908(n)+a(abs(A024000(n)))` with `a(0)=1`
-/

namespace A052903.P3467901239142456327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052908 n + a |A024000 n|.toNat

end

end A052903.P3467901239142456327

namespace A052903

/-- `A052908(n)+a(abs(A024000(n)))` -/
def P3467901239142456327.Spec : Prop :=
  ∀ n, P3467901239142456327.a n = A052903 n

end A052903

/-! ## A052903.P16874951692280655775

`a(n-1)+A052908(n)*A054977(n)` with `a(0)=1`
-/

namespace A052903.P16874951692280655775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A052908 n * A054977 n

end

end A052903.P16874951692280655775

namespace A052903

/-- `a(n-1)+A052908(n)*A054977(n)` -/
def P16874951692280655775.Spec : Prop :=
  ∀ n, P16874951692280655775.a n = A052903 n

end A052903

/-! ## A052903.P14782346168932014613

`A052540(n)+A052540(n+2)%A052908(n+1)`
-/

namespace A052903.P14782346168932014613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052540 n + Int.tmod (A052540 (n + 2)) (A052908 (n + 1))

end

end A052903.P14782346168932014613

namespace A052903

/-- `A052540(n)+A052540(n+2)%A052908(n+1)` -/
def P14782346168932014613.Spec : Prop :=
  ∀ n, P14782346168932014613.a n = A052903 n

end A052903

/-!
# A052904: Expansion of (1-x)/(1-2x-4x^2+4x^3).

The programs for A052904, the canonical program `A052904.P16910566977850552289` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052904 has offset 0).

The definition of A052904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-4x^2+4x^3))` (program `A052904.P16910566977850552289`, by `A052904.P16910566977850552289.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052904.P16910566977850552289

`ogf((1-x)/(1-2x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052904

/-- `ogf((1-x)/(1-2x-4x^2+4x^3))` -/
def P16910566977850552289.Spec : Prop :=
  ∀ n, P16910566977850552289.a n = A052904 n

theorem P16910566977850552289.correct : P16910566977850552289.Spec := by
  intro n
  simp only [A052904]

end A052904

/-! ## A052904.P16628156912242348055

`A088940(A160823(n))`
-/

namespace A052904.P16628156912242348055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088940 (A160823 n).toNat

end

end A052904.P16628156912242348055

namespace A052904

/-- `A088940(A160823(n))` -/
def P16628156912242348055.Spec : Prop :=
  ∀ n, P16628156912242348055.a n = A052904 n

end A052904

/-!
# A052905: a(n) = (n^2 + 7*n + 2)/2.

The programs for A052905, the canonical program `A052905.P4963333039952962522` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052905 has offset 0).

The definition of A052905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+7*n+2)/2` (program `A052905.P2928803985487181652`, by `A052905.P2928803985487181652.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052905.P2723714371023617386

`n*(n+7)/2+1`
-/

namespace A052905.P2723714371023617386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 7) : ℚ) / 2 + 1

end

end A052905.P2723714371023617386

namespace A052905

/-- `n*(n+7)/2+1` -/
def P2723714371023617386.Spec : Prop :=
  ∀ n, P2723714371023617386.a n = (A052905 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2723714371023617386.correct : P2723714371023617386.Spec := by
  sequence_tactic Tactics.induction_first_order [A052905] [A052905.P2723714371023617386.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P4963333039952962522

`a(n-1)+n+3` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052905

/-- `a(n-1)+n+3` -/
def P4963333039952962522.Spec : Prop :=
  ∀ n, (P4963333039952962522.a n : ℤ) = A052905 n

theorem P4963333039952962522.correct : P4963333039952962522.Spec := by
  intro n
  simp only [A052905]

end A052905

/-! ## A052905.P7763211079550859432

`ogf((1+2x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A052905.P7763211079550859432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -3, 3, -1] n

end

end A052905.P7763211079550859432

namespace A052905

/-- `ogf((1+2x-2x^2)/(1-3x+3x^2-x^3))` -/
def P7763211079550859432.Spec : Prop :=
  ∀ n, P7763211079550859432.a n = A052905 n

/-- Found by the tactic `generating_function`. -/
theorem P7763211079550859432.correct : P7763211079550859432.Spec := by
  sequence_tactic Tactics.generating_function [A052905] [A052905.P7763211079550859432.a, A052905.P4963333039952962522.a] [] {numerator := [1, 2, -2], denominator := [1, -3, 3, -1], expansion := "program", seeds := 1, shifts := [1], features := []}

end A052905

/-! ## A052905.P2928803985487181652

`(n²+7*n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A052905.P2928803985487181652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 7 * n + 2 : ℚ) / 2

end

end A052905.P2928803985487181652

namespace A052905

/-- `(n²+7*n+2)/2` -/
def P2928803985487181652.Spec : Prop :=
  ∀ n, P2928803985487181652.a n = (A052905 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2928803985487181652.correct : P2928803985487181652.Spec := by
  sequence_tactic Tactics.induction_first_order [A052905] [A052905.P2928803985487181652.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P9511112035537417651

`C(4+n, 2)-5`
-/

namespace A052905.P9511112035537417651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 + n) 2 : ℤ) - 5

end

end A052905.P9511112035537417651

namespace A052905

/-- `C(4+n, 2)-5` -/
def P9511112035537417651.Spec : Prop :=
  ∀ n, P9511112035537417651.a n = A052905 n

end A052905

/-! ## A052905.P17659515514495104821

`∑{#}[2, C(n, #)+n]`
-/

namespace A052905.P17659515514495104821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k + n)

end

end A052905.P17659515514495104821

namespace A052905

/-- `∑{#}[2, C(n, #)+n]` -/
def P17659515514495104821.Spec : Prop :=
  ∀ n, (P17659515514495104821.a n : ℤ) = A052905 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17659515514495104821.correct : P17659515514495104821.Spec := by
  sequence_tactic Tactics.keepers_merged [A052905] [A052905.P17659515514495104821.f1, A052905.P17659515514495104821.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P12016555305503242505

`∑[3%comp[∑[n]]+n]`
-/

namespace A052905.P12016555305503242505
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P12016555305503242505

namespace A052905

/-- `∑[3%comp[∑[n]]+n]` -/
def P12016555305503242505.Spec : Prop :=
  ∀ n, (P12016555305503242505.a n : ℤ) = A052905 n

end A052905

/-! ## A052905.P2941312616640070067

`∑[gcd(n+3, floor(acot(n)))]`
-/

namespace A052905.P2941312616640070067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 3 : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P2941312616640070067

namespace A052905

/-- `∑[gcd(n+3, floor(acot(n)))]` -/
def P2941312616640070067.Spec : Prop :=
  ∀ n, (P2941312616640070067.a n : ℤ) = A052905 n

end A052905

/-! ## A052905.P2035859075244027392

`∑[round(∑[cosh(acot(n-1))])]`
-/

namespace A052905.P2035859075244027392
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cosh (SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P2035859075244027392

namespace A052905

/-- `∑[round(∑[cosh(acot(n-1))])]` -/
def P2035859075244027392.Spec : Prop :=
  ∀ n, P2035859075244027392.a n = A052905 n

end A052905

/-! ## A052905.P12890717518352235835

`a(n-1)+n+3` with `a(0)=1`
-/

namespace A052905.P12890717518352235835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 3)

end

end A052905.P12890717518352235835

namespace A052905

/-- `a(n-1)+n+3` -/
def P12890717518352235835.Spec : Prop :=
  ∀ n, (P12890717518352235835.a n : ℤ) = A052905 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12890717518352235835.correct : P12890717518352235835.Spec := by
  sequence_tactic Tactics.unfold_ring [A052905] [A052905.P12890717518352235835.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P16060146807817024860

`∑[(n+3)^ceil(abs(sin(n)))]`
-/

namespace A052905.P16060146807817024860
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) ^ (⌈|Real.sin (n : ℝ)|⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P16060146807817024860

namespace A052905

/-- `∑[(n+3)^ceil(abs(sin(n)))]` -/
def P16060146807817024860.Spec : Prop :=
  ∀ n, P16060146807817024860.a n = (A052905 n : ℚ)

end A052905

/-! ## A052905.P10184640460237314603

`∑[ogf((1+2x-2x^2)/(1-2x+x^2))]`
-/

namespace A052905.P10184640460237314603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P10184640460237314603

namespace A052905

/-- `∑[ogf((1+2x-2x^2)/(1-2x+x^2))]` -/
def P10184640460237314603.Spec : Prop :=
  ∀ n, P10184640460237314603.a n = A052905 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10184640460237314603.correct : P10184640460237314603.Spec := by
  sequence_tactic Tactics.keepers_merged [A052905] [A052905.P10184640460237314603.f1, A052905.P10184640460237314603.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P14751498055913451118

`∑[(n+3)%(3*n+2)]`
-/

namespace A052905.P14751498055913451118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) % (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P14751498055913451118

namespace A052905

/-- `∑[(n+3)%(3*n+2)]` -/
def P14751498055913451118.Spec : Prop :=
  ∀ n, (P14751498055913451118.a n : ℤ) = A052905 n

end A052905

/-! ## A052905.P12278045949122871951

`record[C(n, 2)-(3*n-1)]`
-/

namespace A052905.P12278045949122871951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - ((3 * n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052905.P12278045949122871951

namespace A052905

/-- `record[C(n, 2)-(3*n-1)]` -/
def P12278045949122871951.Spec : Prop :=
  ∀ n, P12278045949122871951.a n = A052905 n

end A052905

/-! ## A052905.P15640219256154960343

`-(∑[xor(n+2, -1)]+2)`
-/

namespace A052905.P15640219256154960343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 2 : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A052905.P15640219256154960343

namespace A052905

/-- `-(∑[xor(n+2, -1)]+2)` -/
def P15640219256154960343.Spec : Prop :=
  ∀ n, P15640219256154960343.a n = A052905 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P15640219256154960343.correct : P15640219256154960343.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052905] [A052905.P15640219256154960343.f1, A052905.P15640219256154960343.a, A052905.P4963333039952962522.a] []

end A052905

/-! ## A052905.P816640266677381534

`record[a(n-1)-(4-n)]` with `a(0)=1`
-/

namespace A052905.P816640266677381534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - (4 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052905.P816640266677381534

namespace A052905

/-- `record[a(n-1)-(4-n)]` -/
def P816640266677381534.Spec : Prop :=
  ∀ n, P816640266677381534.a n = A052905 n

end A052905

/-! ## A052905.P16410814190746602857

`∑[ceil(atan(2*n)+n+1)]`
-/

namespace A052905.P16410814190746602857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (2 * n : ℝ) + (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P16410814190746602857

namespace A052905

/-- `∑[ceil(atan(2*n)+n+1)]` -/
def P16410814190746602857.Spec : Prop :=
  ∀ n, P16410814190746602857.a n = A052905 n

end A052905

/-! ## A052905.P3989218715251569709

`∑[3^floor(atan(n+1))+n]`
-/

namespace A052905.P3989218715251569709
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (⌊Real.arctan (n + 1 : ℝ)⌋ : ℤ) + (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P3989218715251569709

namespace A052905

/-- `∑[3^floor(atan(n+1))+n]` -/
def P3989218715251569709.Spec : Prop :=
  ∀ n, P3989218715251569709.a n = (A052905 n : ℚ)

end A052905

/-! ## A052905.P13718572366346320818

`∑[C(n+3, floor(atan(n+1)))]`
-/

namespace A052905.P13718572366346320818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) ⌊Real.arctan (n + 1 : ℝ)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P13718572366346320818

namespace A052905

/-- `∑[C(n+3, floor(atan(n+1)))]` -/
def P13718572366346320818.Spec : Prop :=
  ∀ n, (P13718572366346320818.a n : ℤ) = A052905 n

end A052905

/-! ## A052905.P5618199144971494903

`∑[xor(n+3, round(acot(2*n)))]`
-/

namespace A052905.P5618199144971494903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 3 : ℤ) (SequenceMachineLib.roundAway (SequenceMachineLib.acot (2 * n : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052905.P5618199144971494903

namespace A052905

/-- `∑[xor(n+3, round(acot(2*n)))]` -/
def P5618199144971494903.Spec : Prop :=
  ∀ n, P5618199144971494903.a n = A052905 n

end A052905

/-!
# A052906: Expansion of (1-x^2)/(1-3*x-x^2).

The programs for A052906, the canonical program `A052906.P6195429938666532701` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052906 has offset 0).

The definition of A052906 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-3x-x^2))` (program `A052906.P6195429938666532701`, by `A052906.P6195429938666532701.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052906.P6195429938666532701

`ogf((1-x^2)/(1-3x-x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052906

/-- `ogf((1-x^2)/(1-3x-x^2))` -/
def P6195429938666532701.Spec : Prop :=
  ∀ n, P6195429938666532701.a n = A052906 n

theorem P6195429938666532701.correct : P6195429938666532701.Spec := by
  intro n
  simp only [A052906]

end A052906

/-! ## A052906.P9651880324434433085

`3*a(n-1)+a(n-2)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A052906.P9651880324434433085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  3 * a (n - 1) + a (n - 2)

end

end A052906.P9651880324434433085

namespace A052906

/-- `3*a(n-1)+a(n-2)` -/
def P9651880324434433085.Spec : Prop :=
  ∀ n, (P9651880324434433085.a n : ℤ) = A052906 n

/-- Found by the tactic `generating_function`. -/
theorem P9651880324434433085.correct : P9651880324434433085.Spec := by
  sequence_tactic Tactics.generating_function [A052906] [A052906.P9651880324434433085.a, A052906.P6195429938666532701.a] [] {numerator := [1, 0, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052906

/-! ## A052906.P5463813134174103778

`Δ[a(n-2)+lcm(3, a(n-1))]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A052906.P5463813134174103778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n f1 =>
  f1 (n - 2) + Nat.lcm 3 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A052906.P5463813134174103778

namespace A052906

/-- `Δ[a(n-2)+lcm(3, a(n-1))]` -/
def P5463813134174103778.Spec : Prop :=
  ∀ n, P5463813134174103778.a n = A052906 n

end A052906

/-! ## A052906.P6287538504745604812

`3-(3*(1-a(n-1))-a(n-2))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A052906.P6287538504745604812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  3 - (3 * (1 - a (n - 1)) - a (n - 2))

end

end A052906.P6287538504745604812

namespace A052906

/-- `3-(3*(1-a(n-1))-a(n-2))` -/
def P6287538504745604812.Spec : Prop :=
  ∀ n, P6287538504745604812.a n = A052906 n

/-- Found by the tactic `generating_function`. -/
theorem P6287538504745604812.correct : P6287538504745604812.Spec := by
  sequence_tactic Tactics.generating_function [A052906] [A052906.P6287538504745604812.a, A052906.P6195429938666532701.a] [] {numerator := [1, 0, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052906

/-! ## A052906.P6630598433416339028

`Δ[a(n-2)+a(n-1)/(1-2/3)]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A052906.P6630598433416339028
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 4] fun n f1 =>
  f1 (n - 2) + f1 (n - 1) / (1 - (2 : ℚ) / 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052906.P6630598433416339028

namespace A052906

/-- `Δ[a(n-2)+a(n-1)/(1-2/3)]` -/
def P6630598433416339028.Spec : Prop :=
  ∀ n, P6630598433416339028.a n = (A052906 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6630598433416339028.correct : P6630598433416339028.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052906] [A052906.P6630598433416339028.f1, A052906.P6630598433416339028.a, A052906.P6195429938666532701.a] []

end A052906

/-! ## A052906.P10678923692104303202

`A018186(n-(1-n)%(n+1))`
-/

namespace A052906.P10678923692104303202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018186 ((n : ℤ) - Int.tmod (1 - (n : ℤ)) (n + 1 : ℤ)).toNat

end

end A052906.P10678923692104303202

namespace A052906

/-- `A018186(n-(1-n)%(n+1))` -/
def P10678923692104303202.Spec : Prop :=
  ∀ n, P10678923692104303202.a n = A052906 n

end A052906

/-! ## A052906.P1704746818278540732

`A249579(A008574(n)+3)`
-/

namespace A052906.P1704746818278540732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249579 (A008574 n + 3).toNat

end

end A052906.P1704746818278540732

namespace A052906

/-- `A249579(A008574(n)+3)` -/
def P1704746818278540732.Spec : Prop :=
  ∀ n, P1704746818278540732.a n = A052906 n

end A052906

/-! ## A052906.P15337401271553728565

`A052991(n)+A006190(n)`
-/

namespace A052906.P15337401271553728565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052991 n + A006190 n

end

end A052906.P15337401271553728565

namespace A052906

/-- `A052991(n)+A006190(n)` -/
def P15337401271553728565.Spec : Prop :=
  ∀ n, P15337401271553728565.a n = A052906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15337401271553728565.correct : P15337401271553728565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052906] [A052906.P15337401271553728565.a, A052906.P6195429938666532701.a] [A006190, A006190.P12879276129277905653.a, A052991, A052991.P5908690221082229812.a]

end A052906

/-! ## A052906.P16357345129362880325

`A305889(2*n)+A052991(n)`
-/

namespace A052906.P16357345129362880325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305889 (2 * n) + A052991 n

end

end A052906.P16357345129362880325

namespace A052906

/-- `A305889(2*n)+A052991(n)` -/
def P16357345129362880325.Spec : Prop :=
  ∀ n, P16357345129362880325.a n = A052906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16357345129362880325.correct : P16357345129362880325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052906] [A052906.P16357345129362880325.a, A052906.P6195429938666532701.a] [A052991, A052991.P5908690221082229812.a, A305889, A305889.P11568633504903886497.a]

end A052906

/-! ## A052906.P2352450179619067834

`A006190(A028310(n))+2*A006190(n)`
-/

namespace A052906.P2352450179619067834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 (A028310 n).toNat + 2 * A006190 n

end

end A052906.P2352450179619067834

namespace A052906

/-- `A006190(A028310(n))+2*A006190(n)` -/
def P2352450179619067834.Spec : Prop :=
  ∀ n, P2352450179619067834.a n = A052906 n

end A052906

/-! ## A052906.P7079808727963084988

`A006190(n+1)-A006190(log2(A011782(n)))`
-/

namespace A052906.P7079808727963084988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 (n + 1) - A006190 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A052906.P7079808727963084988

namespace A052906

/-- `A006190(n+1)-A006190(log2(A011782(n)))` -/
def P7079808727963084988.Spec : Prop :=
  ∀ n, P7079808727963084988.a n = A052906 n

end A052906

/-!
# A052907: Expansion of 1/(1 - 2*x^2 - 2*x^3).

The programs for A052907, the canonical program `A052907.P16877838307373844970` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052907 has offset 0).

The definition of A052907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x^2-2x^3))` (program `A052907.P16877838307373844970`, by `A052907.P16877838307373844970.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052907.P16877838307373844970

`ogf(1/(1-2x^2-2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052907

/-- `ogf(1/(1-2x^2-2x^3))` -/
def P16877838307373844970.Spec : Prop :=
  ∀ n, P16877838307373844970.a n = A052907 n

theorem P16877838307373844970.correct : P16877838307373844970.Spec := by
  intro n
  simp only [A052907]

end A052907

/-! ## A052907.P7486460461359050250

`2*(a(n-2)+a(n-3))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A052907.P7486460461359050250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  2 * (a (n - 2) + a (n - 3))

end

end A052907.P7486460461359050250

namespace A052907

/-- `2*(a(n-2)+a(n-3))` -/
def P7486460461359050250.Spec : Prop :=
  ∀ n, (P7486460461359050250.a n : ℤ) = A052907 n

/-- Found by the tactic `generating_function`. -/
theorem P7486460461359050250.correct : P7486460461359050250.Spec := by
  sequence_tactic Tactics.generating_function [A052907] [A052907.P7486460461359050250.a, A052907.P16877838307373844970.a] [] {numerator := [1], denominator := [1, 0, -2, -2], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052907

/-! ## A052907.P6025337500844187353

`∑{#}[floor(n/2), C(#, n-2*#)*2^#]`
-/

namespace A052907.P6025337500844187353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose k ((n : ℤ) - (2 * k : ℤ)).toNat * 2 ^ k

end

end A052907.P6025337500844187353

namespace A052907

/-- `∑{#}[floor(n/2), C(#, n-2*#)*2^#]` -/
def P6025337500844187353.Spec : Prop :=
  ∀ n, (P6025337500844187353.a n : ℤ) = A052907 n

end A052907

/-! ## A052907.P8109880172866743366

`a(n-2)+a(n-3)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A052907.P8109880172866743366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (n - 2) + (a (n - 3) + (a (n - 2) + a (n - 3)))

end

end A052907.P8109880172866743366

namespace A052907

/-- `a(n-2)+a(n-3)+a(n-2)+a(n-3)` -/
def P8109880172866743366.Spec : Prop :=
  ∀ n, (P8109880172866743366.a n : ℤ) = A052907 n

/-- Found by the tactic `generating_function`. -/
theorem P8109880172866743366.correct : P8109880172866743366.Spec := by
  sequence_tactic Tactics.generating_function [A052907] [A052907.P8109880172866743366.a, A052907.P16877838307373844970.a] [] {numerator := [1], denominator := [1, 0, -2, -2], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052907

/-! ## A052907.P16408353630152981196

`∑[A078023(n)]`
-/

namespace A052907.P16408353630152981196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052907.P16408353630152981196

namespace A052907

/-- `∑[A078023(n)]` -/
def P16408353630152981196.Spec : Prop :=
  ∀ n, P16408353630152981196.a n = A052907 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16408353630152981196.correct : P16408353630152981196.Spec := by
  sequence_tactic Tactics.common_recurrence [A052907] [A052907.P16408353630152981196.f1, A052907.P16408353630152981196.a, A052907.P16877838307373844970.a] [A078023, A078023.P18051740563718430126.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -2, -2], common := [1, -1, -2, 0, 2], part := [1, 0, -2, -2], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -1], [1, 0, -2, -2], [1], 0, 0, []]]}

end A052907

/-! ## A052907.P17004909845923877098

`A247302(3*(n+1))`
-/

namespace A052907.P17004909845923877098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247302 (3 * (n + 1))

end

end A052907.P17004909845923877098

namespace A052907

/-- `A247302(3*(n+1))` -/
def P17004909845923877098.Spec : Prop :=
  ∀ n, P17004909845923877098.a n = A052907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17004909845923877098.correct : P17004909845923877098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052907] [A052907.P17004909845923877098.a, A052907.P16877838307373844970.a] [A247302, A247302.P9179466868375926850.a]

end A052907

/-! ## A052907.P9648421916132975845

`abs(∑[A078025(n)])`
-/

namespace A052907.P9648421916132975845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078025 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052907.P9648421916132975845

namespace A052907

/-- `abs(∑[A078025(n)])` -/
def P9648421916132975845.Spec : Prop :=
  ∀ n, P9648421916132975845.a n = A052907 n

end A052907

/-! ## A052907.P13228435824917440478

`A107383(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052907.P13228435824917440478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A107383 (n + 1) - a (n - 1)

end

end A052907.P13228435824917440478

namespace A052907

/-- `A107383(n+1)-a(n-1)` -/
def P13228435824917440478.Spec : Prop :=
  ∀ n, P13228435824917440478.a n = A052907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13228435824917440478.correct : P13228435824917440478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052907] [A052907.P13228435824917440478.a, A052907.P16877838307373844970.a] [A107383, A107383.P10422069596086832301.a]

end A052907

/-! ## A052907.P16097447526475213118

`A061279(n+1)-(A107383(n)+A061279(n))`
-/

namespace A052907.P16097447526475213118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061279 (n + 1) - (A107383 n + A061279 n)

end

end A052907.P16097447526475213118

namespace A052907

/-- `A061279(n+1)-(A107383(n)+A061279(n))` -/
def P16097447526475213118.Spec : Prop :=
  ∀ n, P16097447526475213118.a n = A052907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16097447526475213118.correct : P16097447526475213118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052907] [A052907.P16097447526475213118.a, A052907.P16877838307373844970.a] [A061279, A061279.P2040637913008576226.a, A107383, A107383.P10422069596086832301.a]

end A052907

/-! ## A052907.P17372917190419917786

`A061279(n)-Δ[Δ[A061279(n)]]`
-/

namespace A052907.P17372917190419917786
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061279 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061279 n - (f1 (n + 1) - f1 n)

end

end A052907.P17372917190419917786

namespace A052907

/-- `A061279(n)-Δ[Δ[A061279(n)]]` -/
def P17372917190419917786.Spec : Prop :=
  ∀ n, P17372917190419917786.a n = A052907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17372917190419917786.correct : P17372917190419917786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052907] [A052907.P17372917190419917786.f2, A052907.P17372917190419917786.f1, A052907.P17372917190419917786.a, A052907.P16877838307373844970.a] [A061279, A061279.P2040637913008576226.a]

end A052907

/-! ## A052907.P1469569161592899083

`∑{#}[n, (-1)^(n-#)*C(n, #)*A098182(#)]`
-/

namespace A052907.P1469569161592899083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A098182 k : ℚ)

end

end A052907.P1469569161592899083

namespace A052907

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A098182(#)]` -/
def P1469569161592899083.Spec : Prop :=
  ∀ n, P1469569161592899083.a n = (A052907 n : ℚ)

end A052907

/-!
# A052908: Expansion of 1 + x/(1 - 2*x - x^3 + x^4).

The programs for A052908, the canonical program `A052908.P4144264818074347102` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052908 has offset 0).

The definition of A052908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^3+x^4)/(1-2x-x^3+x^4))` (program `A052908.P4144264818074347102`, by `A052908.P4144264818074347102.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052908.P4144264818074347102

`ogf((1-x-x^3+x^4)/(1-2x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052908

/-- `ogf((1-x-x^3+x^4)/(1-2x-x^3+x^4))` -/
def P4144264818074347102.Spec : Prop :=
  ∀ n, P4144264818074347102.a n = A052908 n

theorem P4144264818074347102.correct : P4144264818074347102.Spec := by
  intro n
  simp only [A052908]

end A052908

/-! ## A052908.P8305517924844810810

`2*a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=9`
-/

namespace A052908.P8305517924844810810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4, 9] fun n a =>
  2 * a (n - 1) + a (n - 3) - a (n - 4)

end

end A052908.P8305517924844810810

namespace A052908

/-- `2*a(n-1)+a(n-3)-a(n-4)` -/
def P8305517924844810810.Spec : Prop :=
  ∀ n, P8305517924844810810.a n = A052908 n

/-- Found by the tactic `generating_function`. -/
theorem P8305517924844810810.correct : P8305517924844810810.Spec := by
  sequence_tactic Tactics.generating_function [A052908] [A052908.P8305517924844810810.a, A052908.P4144264818074347102.a] [] {numerator := [1, -1, 0, -1, 1], denominator := [1, -2, 0, -1, 1], expansion := "canonical", seeds := 5, shifts := [1, 3, 4], features := []}

end A052908

/-! ## A052908.P9489925327592255037

`A052540(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A052908.P9489925327592255037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A052540 (n - 1) + a (n - 1)

end

end A052908.P9489925327592255037

namespace A052908

/-- `A052540(n-1)+a(n-1)` -/
def P9489925327592255037.Spec : Prop :=
  ∀ n, P9489925327592255037.a n = A052908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9489925327592255037.correct : P9489925327592255037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052908] [A052908.P9489925327592255037.a, A052908.P4144264818074347102.a] [A052540, A052540.P1299557429056273682.a]

end A052908

/-! ## A052908.P14497033852644499136

`A004525(round(ϕ^3*a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A052908.P14497033852644499136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A004525 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 3 * (a (n - 1) : ℝ))).toNat

end

end A052908.P14497033852644499136

namespace A052908

/-- `A004525(round(ϕ^3*a(n-1)))` -/
def P14497033852644499136.Spec : Prop :=
  ∀ n, P14497033852644499136.a n = A052908 n

end A052908

/-! ## A052908.P2042921058085060325

`A226190(floor(sqrt(A026762(n+1))))`
-/

namespace A052908.P2042921058085060325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (Int.sqrt (A026762 (n + 1))).toNat

end

end A052908.P2042921058085060325

namespace A052908

/-- `A226190(floor(sqrt(A026762(n+1))))` -/
def P2042921058085060325.Spec : Prop :=
  ∀ n, P2042921058085060325.a n = A052908 n

end A052908

/-!
# A052909: Expansion of g.f. (1+x-x^2)/((1-x)*(1-3*x)).

The programs for A052909, the canonical program `A052909.P9641342594808510780` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052909 has offset 0).

The definition of A052909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^2)/(1-4x+3x^2))` (program `A052909.P9641342594808510780`, by `A052909.P9641342594808510780.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052909.P9641342594808510780

`ogf((1+x-x^2)/(1-4x+3x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052909

/-- `ogf((1+x-x^2)/(1-4x+3x^2))` -/
def P9641342594808510780.Spec : Prop :=
  ∀ n, P9641342594808510780.a n = A052909 n

theorem P9641342594808510780.correct : P9641342594808510780.Spec := by
  intro n
  simp only [A052909]

end A052909

/-! ## A052909.P16707789595671282948

`3*a(n-1)+1` with `a(0)=1, a(1)=5`
-/

namespace A052909.P16707789595671282948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 * a (n - 1) + 1

end

end A052909.P16707789595671282948

namespace A052909

/-- `3*a(n-1)+1` -/
def P16707789595671282948.Spec : Prop :=
  ∀ n, (P16707789595671282948.a n : ℤ) = A052909 n

/-- Found by the tactic `generating_function`. -/
theorem P16707789595671282948.correct : P16707789595671282948.Spec := by
  sequence_tactic Tactics.generating_function [A052909] [A052909.P16707789595671282948.a, A052909.P9641342594808510780.a] [] {numerator := [1, 1, -1], denominator := [1, -4, 3], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052909

/-! ## A052909.P16665459120835432854

`floor(11*3^n/6)`
-/

namespace A052909.P16665459120835432854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊11 * ((3 ^ n : ℚ) / 6)⌋

end

end A052909.P16665459120835432854

namespace A052909

/-- `floor(11*3^n/6)` -/
def P16665459120835432854.Spec : Prop :=
  ∀ n, P16665459120835432854.a n = A052909 n

end A052909

/-! ## A052909.P14392026380099262379

`record[3*T(n-1,k)+1]` with `a(0)=1, a(1)=5, a(2)=16`
-/

namespace A052909.P14392026380099262379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 16] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052909.P14392026380099262379

namespace A052909

/-- `record[3*T(n-1,k)+1]` -/
def P14392026380099262379.Spec : Prop :=
  ∀ n, (P14392026380099262379.a n : ℤ) = A052909 n

end A052909

/-! ## A052909.P7655409117308409003

`1+lcm(3, a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A052909.P7655409117308409003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  1 + Nat.lcm 3 (a (n - 1))

end

end A052909.P7655409117308409003

namespace A052909

/-- `1+lcm(3, a(n-1))` -/
def P7655409117308409003.Spec : Prop :=
  ∀ n, (P7655409117308409003.a n : ℤ) = A052909 n

end A052909

/-! ## A052909.P16008881432694257635

`∑[3*a(n-1)]` with `a(0)=1, a(1)=4, a(2)=11`
-/

namespace A052909.P16008881432694257635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 11] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052909.P16008881432694257635

namespace A052909

/-- `∑[3*a(n-1)]` -/
def P16008881432694257635.Spec : Prop :=
  ∀ n, (P16008881432694257635.a n : ℤ) = A052909 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16008881432694257635.correct : P16008881432694257635.Spec := by
  sequence_tactic Tactics.keepers_merged [A052909] [A052909.P16008881432694257635.f1, A052909.P16008881432694257635.a, A052909.P9641342594808510780.a] []

end A052909

/-! ## A052909.P9292086825652480783

`4-3*(1-a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A052909.P9292086825652480783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  4 - 3 * (1 - a (n - 1))

end

end A052909.P9292086825652480783

namespace A052909

/-- `4-3*(1-a(n-1))` -/
def P9292086825652480783.Spec : Prop :=
  ∀ n, P9292086825652480783.a n = A052909 n

/-- Found by the tactic `generating_function`. -/
theorem P9292086825652480783.correct : P9292086825652480783.Spec := by
  sequence_tactic Tactics.generating_function [A052909] [A052909.P9292086825652480783.a, A052909.P9641342594808510780.a] [] {numerator := [1, 1, -1], denominator := [1, -4, 3], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052909

/-! ## A052909.P8370906154291883078

`a(n-1)/cot(atan(3))+1` with `a(0)=1, a(1)=5`
-/

namespace A052909.P8370906154291883078
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) / Real.cot (Real.arctan (3 : ℝ)) + 1

end

end A052909.P8370906154291883078

namespace A052909

/-- `a(n-1)/cot(atan(3))+1` -/
def P8370906154291883078.Spec : Prop :=
  ∀ n, P8370906154291883078.a n = (A052909 n : ℝ)

end A052909

/-! ## A052909.P610458725942588217

`a(n-1)/sqrt(1/9)+1` with `a(0)=1, a(1)=5`
-/

namespace A052909.P610458725942588217
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ) + 1

end

end A052909.P610458725942588217

namespace A052909

/-- `a(n-1)/sqrt(1/9)+1` -/
def P610458725942588217.Spec : Prop :=
  ∀ n, P610458725942588217.a n = (A052909 n : ℝ)

/-- Found by the tactic `generating_function`. -/
theorem P610458725942588217.correct : P610458725942588217.Spec := by
  sequence_tactic Tactics.generating_function [A052909] [A052909.P610458725942588217.a, A052909.P9641342594808510780.a] [] {numerator := [1, 1, -1], denominator := [1, -4, 3], expansion := "canonical", seeds := 2, shifts := [1], features := ["sqrt"]}

end A052909

/-! ## A052909.P11305780358225812828

`a(n-1)+a(n-1)+a(n-1)+1` with `a(0)=1, a(1)=5`
-/

namespace A052909.P11305780358225812828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 1))

end

end A052909.P11305780358225812828

namespace A052909

/-- `a(n-1)+a(n-1)+a(n-1)+1` -/
def P11305780358225812828.Spec : Prop :=
  ∀ n, (P11305780358225812828.a n : ℤ) = A052909 n

/-- Found by the tactic `generating_function`. -/
theorem P11305780358225812828.correct : P11305780358225812828.Spec := by
  sequence_tactic Tactics.generating_function [A052909] [A052909.P11305780358225812828.a, A052909.P9641342594808510780.a] [] {numerator := [1, 1, -1], denominator := [1, -4, 3], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052909

/-! ## A052909.P4390487309090639281

`A239288(3*n)+1`
-/

namespace A052909.P4390487309090639281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239288 (3 * n) + 1

end

end A052909.P4390487309090639281

namespace A052909

/-- `A239288(3*n)+1` -/
def P4390487309090639281.Spec : Prop :=
  ∀ n, P4390487309090639281.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4390487309090639281.correct : P4390487309090639281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P4390487309090639281.a, A052909.P9641342594808510780.a] [A239288, A239288.P4175178068735540835.a]

end A052909

/-! ## A052909.P7883456810176804720

`A253062(3*n+2)`
-/

namespace A052909.P7883456810176804720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253062 (3 * n + 2)

end

end A052909.P7883456810176804720

namespace A052909

/-- `A253062(3*n+2)` -/
def P7883456810176804720.Spec : Prop :=
  ∀ n, P7883456810176804720.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7883456810176804720.correct : P7883456810176804720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P7883456810176804720.a, A052909.P9641342594808510780.a] [A253062, A253062.P9378358428103636899.a]

end A052909

/-! ## A052909.P13429183552753041044

`A336337(n)+2^n`
-/

namespace A052909.P13429183552753041044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336337 n + (2 ^ n : ℤ)

end

end A052909.P13429183552753041044

namespace A052909

/-- `A336337(n)+2^n` -/
def P13429183552753041044.Spec : Prop :=
  ∀ n, P13429183552753041044.a n = A052909 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13429183552753041044.correct : P13429183552753041044.Spec := by
  sequence_tactic Tactics.common_recurrence [A052909] [A052909.P13429183552753041044.a, A052909.P9641342594808510780.a] [A336337, A336337.P8850625818573474990.a] {expansion := "canonical", numerator := [1, 1, -1], denominator := [1, -4, 3], common := [1, -10, 38, -68, 57, -18], part := [1, -10, 38, -68, 57, -18], cofactor := [1, -6, 11, -6], base := 6, partial_sum := 0, terms := [[[0, 3, -6, 2], [1, -6, 11, -6], [1, -4, 3], 0, 0, []]]}

end A052909

/-! ## A052909.P12805958211583518023

`A003946(n)+A003462(n)`
-/

namespace A052909.P12805958211583518023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n + A003462 n

end

end A052909.P12805958211583518023

namespace A052909

/-- `A003946(n)+A003462(n)` -/
def P12805958211583518023.Spec : Prop :=
  ∀ n, P12805958211583518023.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12805958211583518023.correct : P12805958211583518023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P12805958211583518023.a, A052909.P9641342594808510780.a] [A003462, A003462.P13985754852886705544.a, A003946, A003946.P16906267465822723131.a]

end A052909

/-! ## A052909.P9116993854931292646

`∑[A140429(n)+A080923(n)]`
-/

namespace A052909.P9116993854931292646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + A080923 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052909.P9116993854931292646

namespace A052909

/-- `∑[A140429(n)+A080923(n)]` -/
def P9116993854931292646.Spec : Prop :=
  ∀ n, P9116993854931292646.a n = A052909 n

end A052909

/-! ## A052909.P18345105063602814872

`A052156(n+1)+A003462(n)`
-/

namespace A052909.P18345105063602814872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 (n + 1) + A003462 n

end

end A052909.P18345105063602814872

namespace A052909

/-- `A052156(n+1)+A003462(n)` -/
def P18345105063602814872.Spec : Prop :=
  ∀ n, P18345105063602814872.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18345105063602814872.correct : P18345105063602814872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P18345105063602814872.a, A052909.P9641342594808510780.a] [A003462, A003462.P13985754852886705544.a, A052156, A052156.P6548149786995819042.a]

end A052909

/-! ## A052909.P16023817024636412463

`A090327(n+1)+A001047(n)`
-/

namespace A052909.P16023817024636412463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090327 (n + 1) + A001047 n

end

end A052909.P16023817024636412463

namespace A052909

/-- `A090327(n+1)+A001047(n)` -/
def P16023817024636412463.Spec : Prop :=
  ∀ n, P16023817024636412463.a n = A052909 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16023817024636412463.correct : P16023817024636412463.Spec := by
  sequence_tactic Tactics.common_recurrence [A052909] [A052909.P16023817024636412463.a, A052909.P9641342594808510780.a] [A001047, A001047.P13659031121335709313.a, A090327, A090327.P16952469586221601951.a] {expansion := "canonical", numerator := [1, 1, -1], denominator := [1, -4, 3], common := [1, -10, 38, -68, 57, -18], part := [1, -10, 38, -68, 57, -18], cofactor := [1, -6, 11, -6], base := 6, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -6, 11, -6], [1, -4, 3], 1, 1, [4, 1, 2, 3]]]}

end A052909

/-! ## A052909.P16221104802605194961

`A094388(n)+A029858(n+1)`
-/

namespace A052909.P16221104802605194961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n + A029858 (n + 1)

end

end A052909.P16221104802605194961

namespace A052909

/-- `A094388(n)+A029858(n+1)` -/
def P16221104802605194961.Spec : Prop :=
  ∀ n, P16221104802605194961.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16221104802605194961.correct : P16221104802605194961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P16221104802605194961.a, A052909.P9641342594808510780.a] [A029858, A029858.P4049020238019730915.a, A094388, A094388.P16914362371361978954.a]

end A052909

/-! ## A052909.P3318640247492312929

`A085279(n)+A053152(n+1)`
-/

namespace A052909.P3318640247492312929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085279 n + A053152 (n + 1)

end

end A052909.P3318640247492312929

namespace A052909

/-- `A085279(n)+A053152(n+1)` -/
def P3318640247492312929.Spec : Prop :=
  ∀ n, P3318640247492312929.a n = A052909 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3318640247492312929.correct : P3318640247492312929.Spec := by
  sequence_tactic Tactics.common_recurrence [A052909] [A052909.P3318640247492312929.a, A052909.P9641342594808510780.a] [A053152, A053152.P7459038386704673678.a, A085279, A085279.P3698221855780300432.a] {expansion := "canonical", numerator := [1, 1, -1], denominator := [1, -4, 3], common := [1, -10, 38, -68, 57, -18], part := [1, -10, 38, -68, 57, -18], cofactor := [1, -6, 11, -6], base := 6, partial_sum := 0, terms := [[[0, 2, -3], [1, -6, 11, -6], [1, -4, 3], 1, 1, []], [[1, -2, -2], [1, -5, 6], [1, -5, 7, -3], 0, 0, []]]}

end A052909

/-! ## A052909.P13037934309621720810

`A027107(n)-A003462(n)`
-/

namespace A052909.P13037934309621720810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027107 n - A003462 n

end

end A052909.P13037934309621720810

namespace A052909

/-- `A027107(n)-A003462(n)` -/
def P13037934309621720810.Spec : Prop :=
  ∀ n, P13037934309621720810.a n = A052909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13037934309621720810.correct : P13037934309621720810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052909] [A052909.P13037934309621720810.a, A052909.P9641342594808510780.a] [A003462, A003462.P13985754852886705544.a, A027107, A027107.P16778851292589090352.a]

end A052909

/-!
# A052910: Expansion of 1 + 2/(1-2*x-x^3).

The programs for A052910, the canonical program `A052910.P16454518782238249052` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052910 has offset 0).

The definition of A052910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052910.P3371963616602907808

`ogf((1-x^3)/(1-2x-x^3))`
-/

namespace A052910.P3371963616602907808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1] [1, -2, 0, -1] n

end

end A052910.P3371963616602907808

namespace A052910

/-- `ogf((1-x^3)/(1-2x-x^3))` -/
def P3371963616602907808.Spec : Prop :=
  ∀ n, P3371963616602907808.a n = A052910 n

/-- Found by the tactic `generating_function`. -/
theorem P3371963616602907808.correct : P3371963616602907808.Spec := by
  sequence_tactic Tactics.generating_function [A052910] [A052910.P3371963616602907808.a, A052910.P16454518782238249052.a] [] {numerator := [1, 0, 0, -1], denominator := [1, -2, 0, -1], expansion := "program", seeds := 4, shifts := [1, 3], features := []}

end A052910

/-! ## A052910.P16454518782238249052

`2*a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052910

/-- `2*a(n-1)+a(n-3)` -/
def P16454518782238249052.Spec : Prop :=
  ∀ n, (P16454518782238249052.a n : ℤ) = A052910 n

theorem P16454518782238249052.correct : P16454518782238249052.Spec := by
  intro n
  simp only [A052910]

end A052910

/-! ## A052910.P16556140275223786576

`a(n-1)+a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`
-/

namespace A052910.P16556140275223786576
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 8] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 3))

end

end A052910.P16556140275223786576

namespace A052910

/-- `a(n-1)+a(n-1)+a(n-3)` -/
def P16556140275223786576.Spec : Prop :=
  ∀ n, (P16556140275223786576.a n : ℤ) = A052910 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16556140275223786576.correct : P16556140275223786576.Spec := by
  sequence_tactic Tactics.unfold_ring [A052910] [A052910.P16556140275223786576.a, A052910.P16454518782238249052.a] []

end A052910

/-! ## A052910.P6579229534174934337

`A008998(n)-A332647(n)%A052980(n)`
-/

namespace A052910.P6579229534174934337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 n - Int.tmod (A332647 n) (A052980 n)

end

end A052910.P6579229534174934337

namespace A052910

/-- `A008998(n)-A332647(n)%A052980(n)` -/
def P6579229534174934337.Spec : Prop :=
  ∀ n, P6579229534174934337.a n = A052910 n

end A052910

/-! ## A052910.P10121087554161000549

`A000007(n)+Δ[A193641(n)]`
-/

namespace A052910.P10121087554161000549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A052910.P10121087554161000549

namespace A052910

/-- `A000007(n)+Δ[A193641(n)]` -/
def P10121087554161000549.Spec : Prop :=
  ∀ n, P10121087554161000549.a n = A052910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10121087554161000549.correct : P10121087554161000549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052910] [A052910.P10121087554161000549.f1, A052910.P10121087554161000549.a, A052910.P16454518782238249052.a] [A000007, A000007.P6599383543502402472.a, A193641, A193641.P7593706893453398985.a]

end A052910

/-! ## A052910.P1986363733007577067

`Δ[A193641(n)+A040000(n)]`
-/

namespace A052910.P1986363733007577067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052910.P1986363733007577067

namespace A052910

/-- `Δ[A193641(n)+A040000(n)]` -/
def P1986363733007577067.Spec : Prop :=
  ∀ n, P1986363733007577067.a n = A052910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1986363733007577067.correct : P1986363733007577067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052910] [A052910.P1986363733007577067.f1, A052910.P1986363733007577067.a, A052910.P16454518782238249052.a] [A040000, A040000.P13981935369101830614.a, A193641, A193641.P7593706893453398985.a]

end A052910

/-! ## A052910.P5540817807293949308

`A193641(n+1)+A000007(n)-A193641(n)`
-/

namespace A052910.P5540817807293949308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 (n + 1) + (A000007 n - A193641 n)

end

end A052910.P5540817807293949308

namespace A052910

/-- `A193641(n+1)+A000007(n)-A193641(n)` -/
def P5540817807293949308.Spec : Prop :=
  ∀ n, P5540817807293949308.a n = A052910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5540817807293949308.correct : P5540817807293949308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052910] [A052910.P5540817807293949308.a, A052910.P16454518782238249052.a] [A000007, A000007.P6599383543502402472.a, A193641, A193641.P7593706893453398985.a]

end A052910

/-! ## A052910.P2482661975052695036

`A193641(n+1)-A057427(n)*A193641(n)`
-/

namespace A052910.P2482661975052695036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 (n + 1) - A057427 n * A193641 n

end

end A052910.P2482661975052695036

namespace A052910

/-- `A193641(n+1)-A057427(n)*A193641(n)` -/
def P2482661975052695036.Spec : Prop :=
  ∀ n, P2482661975052695036.a n = A052910 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2482661975052695036.correct : P2482661975052695036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052910] [A052910.P2482661975052695036.a, A052910.P16454518782238249052.a] [A057427, A057427.P17645173493419391152.a, A193641, A193641.P7593706893453398985.a]

end A052910

/-! ## A052910.P9751420656235856751

`A335274(n+1)-A008998(n)%A077852(n)`
-/

namespace A052910.P9751420656235856751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (n + 1) - Int.tmod (A008998 n) (A077852 n)

end

end A052910.P9751420656235856751

namespace A052910

/-- `A335274(n+1)-A008998(n)%A077852(n)` -/
def P9751420656235856751.Spec : Prop :=
  ∀ n, P9751420656235856751.a n = A052910 n

end A052910

/-! ## A052910.P17235278533896655213

`A052980(n+1)-A008998(n+1)%A335274(n+1)`
-/

namespace A052910.P17235278533896655213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052980 (n + 1) - Int.tmod (A008998 (n + 1)) (A335274 (n + 1))

end

end A052910.P17235278533896655213

namespace A052910

/-- `A052980(n+1)-A008998(n+1)%A335274(n+1)` -/
def P17235278533896655213.Spec : Prop :=
  ∀ n, P17235278533896655213.a n = A052910 n

end A052910

/-! ## A052910.P16226359536466888845

`Δ[A193641(n)%A249059(n)]`
-/

namespace A052910.P16226359536466888845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A193641 n) (A249059 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052910.P16226359536466888845

namespace A052910

/-- `Δ[A193641(n)%A249059(n)]` -/
def P16226359536466888845.Spec : Prop :=
  ∀ n, P16226359536466888845.a n = A052910 n

end A052910

/-!
# A052911: Expansion of (1-x)/(1 - 3*x - x^2 + 2*x^3).

The programs for A052911, the canonical program `A052911.P17183817005748457731` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052911 has offset 0).

The definition of A052911 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x-x^2+2x^3))` (program `A052911.P17183817005748457731`, by `A052911.P17183817005748457731.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052911.P17183817005748457731

`ogf((1-x)/(1-3x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052911

/-- `ogf((1-x)/(1-3x-x^2+2x^3))` -/
def P17183817005748457731.Spec : Prop :=
  ∀ n, P17183817005748457731.a n = A052911 n

theorem P17183817005748457731.correct : P17183817005748457731.Spec := by
  intro n
  simp only [A052911]

end A052911

/-! ## A052911.P11145882957043451291

`3*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A052911.P11145882957043451291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  3 * a (n - 1) + a (n - 2) - 2 * a (n - 3)

end

end A052911.P11145882957043451291

namespace A052911

/-- `3*a(n-1)+a(n-2)-2*a(n-3)` -/
def P11145882957043451291.Spec : Prop :=
  ∀ n, P11145882957043451291.a n = A052911 n

/-- Found by the tactic `generating_function`. -/
theorem P11145882957043451291.correct : P11145882957043451291.Spec := by
  sequence_tactic Tactics.generating_function [A052911] [A052911.P11145882957043451291.a, A052911.P17183817005748457731.a] [] {numerator := [1, -1], denominator := [1, -3, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052911

/-! ## A052911.P1921603903974769187

`A100059(n)+a(n-1)` with `a(0)=1`
-/

namespace A052911.P1921603903974769187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A100059 n + a (n - 1)

end

end A052911.P1921603903974769187

namespace A052911

/-- `A100059(n)+a(n-1)` -/
def P1921603903974769187.Spec : Prop :=
  ∀ n, P1921603903974769187.a n = A052911 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1921603903974769187.correct : P1921603903974769187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052911] [A052911.P1921603903974769187.a, A052911.P17183817005748457731.a] [A100059, A100059.P1717465946971346680.a]

end A052911

/-! ## A052911.P11698012952489554118

`A052939(n)-a(n-1)` with `a(0)=1`
-/

namespace A052911.P11698012952489554118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052939 n - a (n - 1)

end

end A052911.P11698012952489554118

namespace A052911

/-- `A052939(n)-a(n-1)` -/
def P11698012952489554118.Spec : Prop :=
  ∀ n, P11698012952489554118.a n = A052911 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11698012952489554118.correct : P11698012952489554118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052911] [A052911.P11698012952489554118.a, A052911.P17183817005748457731.a] [A052939, A052939.P13017272327102901285.a]

end A052911

/-! ## A052911.P11413538379303871985

`∑[A100059(round(sqrt(n²+1)))]`
-/

namespace A052911.P11413538379303871985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100059 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052911.P11413538379303871985

namespace A052911

/-- `∑[A100059(round(sqrt(n²+1)))]` -/
def P11413538379303871985.Spec : Prop :=
  ∀ n, P11413538379303871985.a n = A052911 n

end A052911

/-! ## A052911.P15469697449545735538

`A100059(n+1)-Δ[A052550(n)]`
-/

namespace A052911.P15469697449545735538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100059 (n + 1) - (f1 (n + 1) - f1 n)

end

end A052911.P15469697449545735538

namespace A052911

/-- `A100059(n+1)-Δ[A052550(n)]` -/
def P15469697449545735538.Spec : Prop :=
  ∀ n, P15469697449545735538.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15469697449545735538.correct : P15469697449545735538.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P15469697449545735538.f1, A052911.P15469697449545735538.a, A052911.P17183817005748457731.a] [A052550, A052550.P7304336276943108275.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 0, 0, []], [[1, -2], [1, -3, -1, 2], [1], 1, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 1, 1, [3, 1, 2, 3]]]}

end A052911

/-! ## A052911.P1664377300000563269

`A052939(n)+A052939(n)-A052550(n+1)`
-/

namespace A052911.P1664377300000563269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052939 n + (A052939 n - A052550 (n + 1))

end

end A052911.P1664377300000563269

namespace A052911

/-- `A052939(n)+A052939(n)-A052550(n+1)` -/
def P1664377300000563269.Spec : Prop :=
  ∀ n, P1664377300000563269.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1664377300000563269.correct : P1664377300000563269.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P1664377300000563269.a, A052911.P17183817005748457731.a] [A052550, A052550.P7304336276943108275.a, A052939, A052939.P13017272327102901285.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 1, 0, []], [[1, 0, -1], [1, -3, -1, 2], [1], 0, 0, []]]}

end A052911

/-! ## A052911.P7795262073594928839

`A100059(n+1)+A052550(n)-A052550(n+1)`
-/

namespace A052911.P7795262073594928839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100059 (n + 1) + (A052550 n - A052550 (n + 1))

end

end A052911.P7795262073594928839

namespace A052911

/-- `A100059(n+1)+A052550(n)-A052550(n+1)` -/
def P7795262073594928839.Spec : Prop :=
  ∀ n, P7795262073594928839.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7795262073594928839.correct : P7795262073594928839.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P7795262073594928839.a, A052911.P17183817005748457731.a] [A052550, A052550.P7304336276943108275.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 0, 0, []], [[1, -2], [1, -3, -1, 2], [1], 1, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 1, 1, [3, 1, 2, 3]]]}

end A052911

/-! ## A052911.P10459785749071127346

`Δ[A100058(n)]-A100059(n+1)`
-/

namespace A052911.P10459785749071127346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100058 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A100059 (n + 1)

end

end A052911.P10459785749071127346

namespace A052911

/-- `Δ[A100058(n)]-A100059(n+1)` -/
def P10459785749071127346.Spec : Prop :=
  ∀ n, P10459785749071127346.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10459785749071127346.correct : P10459785749071127346.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P10459785749071127346.f1, A052911.P10459785749071127346.a, A052911.P17183817005748457731.a] [A100058, A100058.P8347065271442415847.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -3, -1, 2], [1], 0, 0, []], [[1], [1, -3, -1, 2], [1], 1, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 1, 1, [3, 1, 2, 3]]]}

end A052911

/-! ## A052911.P1582177621432752824

`A052550(n+2)-A052939(n+1)`
-/

namespace A052911.P1582177621432752824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052550 (n + 2) - A052939 (n + 1)

end

end A052911.P1582177621432752824

namespace A052911

/-- `A052550(n+2)-A052939(n+1)` -/
def P1582177621432752824.Spec : Prop :=
  ∀ n, P1582177621432752824.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1582177621432752824.correct : P1582177621432752824.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P1582177621432752824.a, A052911.P17183817005748457731.a] [A052550, A052550.P7304336276943108275.a, A052939, A052939.P13017272327102901285.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 2, 0, []], [[1, 0, -1], [1, -3, -1, 2], [1], 1, 0, []]]}

end A052911

/-! ## A052911.P8205755654791824256

`(A100059(n+2)-A100058(n+1))/2`
-/

namespace A052911.P8205755654791824256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100059 (n + 2) - A100058 (n + 1) : ℚ) / 2

end

end A052911.P8205755654791824256

namespace A052911

/-- `(A100059(n+2)-A100058(n+1))/2` -/
def P8205755654791824256.Spec : Prop :=
  ∀ n, P8205755654791824256.a n = (A052911 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8205755654791824256.correct : P8205755654791824256.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P8205755654791824256.a, A052911.P17183817005748457731.a] [A100058, A100058.P8347065271442415847.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -3, -1, 2], [1], 1, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 2, 1, [3, 1, 2, 3]]]}

end A052911

/-! ## A052911.P18066819998300952655

`A052939(n+1)+A100058(n)-A100058(n+1)`
-/

namespace A052911.P18066819998300952655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052939 (n + 1) + (A100058 n - A100058 (n + 1))

end

end A052911.P18066819998300952655

namespace A052911

/-- `A052939(n+1)+A100058(n)-A100058(n+1)` -/
def P18066819998300952655.Spec : Prop :=
  ∀ n, P18066819998300952655.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18066819998300952655.correct : P18066819998300952655.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P18066819998300952655.a, A052911.P17183817005748457731.a] [A052939, A052939.P13017272327102901285.a, A100058, A100058.P8347065271442415847.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 0, -1], [1, -3, -1, 2], [1], 1, 0, []], [[1], [1, -3, -1, 2], [1], 0, 0, []], [[1], [1, -3, -1, 2], [1], 1, 0, []]]}

end A052911

/-! ## A052911.P181357171452651387

`A100058(n+1)-(A100059(n+1)+A100058(n))`
-/

namespace A052911.P181357171452651387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100058 (n + 1) - (A100059 (n + 1) + A100058 n)

end

end A052911.P181357171452651387

namespace A052911

/-- `A100058(n+1)-(A100059(n+1)+A100058(n))` -/
def P181357171452651387.Spec : Prop :=
  ∀ n, P181357171452651387.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P181357171452651387.correct : P181357171452651387.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P181357171452651387.a, A052911.P17183817005748457731.a] [A100058, A100058.P8347065271442415847.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -3, -1, 2], [1], 0, 0, []], [[1], [1, -3, -1, 2], [1], 1, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 1, 1, [3, 1, 2, 3]]]}

end A052911

/-! ## A052911.P9357217468845509345

`A019481(n+1)-A052550(n+3)`
-/

namespace A052911.P9357217468845509345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019481 (n + 1) - A052550 (n + 3)

end

end A052911.P9357217468845509345

namespace A052911

/-- `A019481(n+1)-A052550(n+3)` -/
def P9357217468845509345.Spec : Prop :=
  ∀ n, P9357217468845509345.a n = A052911 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9357217468845509345.correct : P9357217468845509345.Spec := by
  sequence_tactic Tactics.common_recurrence [A052911] [A052911.P9357217468845509345.a, A052911.P17183817005748457731.a] [A019481, A019481.P15282223044704217942.a, A052550, A052550.P7304336276943108275.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, -1, 2], [1], 1, 0, [3, 1, 2, 3]], [[1, -2], [1, -3, -1, 2], [1], 3, 0, []]]}

end A052911

/-! ## A052911.P352755433203881945

`Δ[A052939(n+2)%A052939(n+1)]`
-/

namespace A052911.P352755433203881945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052939 (n + 2)) (A052939 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052911.P352755433203881945

namespace A052911

/-- `Δ[A052939(n+2)%A052939(n+1)]` -/
def P352755433203881945.Spec : Prop :=
  ∀ n, P352755433203881945.a n = A052911 n

end A052911

/-!
# A052912: Expansion of 1/(1-2*x-2*x^3).

The programs for A052912, the canonical program `A052912.P3655550449553510719` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052912 has offset 0).

The definition of A052912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-2x^3))` (program `A052912.P3655550449553510719`, by `A052912.P3655550449553510719.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052912.P3655550449553510719

`ogf(1/(1-2x-2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052912

/-- `ogf(1/(1-2x-2x^3))` -/
def P3655550449553510719.Spec : Prop :=
  ∀ n, P3655550449553510719.a n = A052912 n

theorem P3655550449553510719.correct : P3655550449553510719.Spec := by
  intro n
  simp only [A052912]

end A052912

/-! ## A052912.P11858057849980019933

`2*a(n-1)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A052912.P11858057849980019933
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * a (n - 1) + 2 * a (n - 3)

end

end A052912.P11858057849980019933

namespace A052912

/-- `2*a(n-1)+2*a(n-3)` -/
def P11858057849980019933.Spec : Prop :=
  ∀ n, (P11858057849980019933.a n : ℤ) = A052912 n

/-- Found by the tactic `generating_function`. -/
theorem P11858057849980019933.correct : P11858057849980019933.Spec := by
  sequence_tactic Tactics.generating_function [A052912] [A052912.P11858057849980019933.a, A052912.P3655550449553510719.a] [] {numerator := [1], denominator := [1, -2, 0, -2], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052912

/-! ## A052912.P11337341629547008932

`∑{#}[floor(n/3), C(n-2*#, #)*2^(n-2*#)]`
-/

namespace A052912.P11337341629547008932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (2 * k : ℤ)).toNat k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A052912.P11337341629547008932

namespace A052912

/-- `∑{#}[floor(n/3), C(n-2*#, #)*2^(n-2*#)]` -/
def P11337341629547008932.Spec : Prop :=
  ∀ n, P11337341629547008932.a n = (A052912 n : ℚ)

end A052912

/-! ## A052912.P14035905579752359769

`2*(a(n-1)+a(n-3))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A052912.P14035905579752359769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * (a (n - 1) + a (n - 3))

end

end A052912.P14035905579752359769

namespace A052912

/-- `2*(a(n-1)+a(n-3))` -/
def P14035905579752359769.Spec : Prop :=
  ∀ n, (P14035905579752359769.a n : ℤ) = A052912 n

/-- Found by the tactic `generating_function`. -/
theorem P14035905579752359769.correct : P14035905579752359769.Spec := by
  sequence_tactic Tactics.generating_function [A052912] [A052912.P14035905579752359769.a, A052912.P3655550449553510719.a] [] {numerator := [1], denominator := [1, -2, 0, -2], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052912

/-! ## A052912.P15164080280457507846

`∑[2*(a(n-1)-floor(-a(n-3)))]` with `a(0)=1, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A052912.P15164080280457507846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  2 * (f1 (n - 1) - (-f1 (n - 3)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052912.P15164080280457507846

namespace A052912

/-- `∑[2*(a(n-1)-floor(-a(n-3)))]` -/
def P15164080280457507846.Spec : Prop :=
  ∀ n, P15164080280457507846.a n = A052912 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15164080280457507846.correct : P15164080280457507846.Spec := by
  sequence_tactic Tactics.keepers_merged [A052912] [A052912.P15164080280457507846.f1, A052912.P15164080280457507846.a, A052912.P3655550449553510719.a] []

end A052912

/-! ## A052912.P1067940631383400613

`∑[2*(a(n-1)-ceil(-a(n-3)))]` with `a(0)=1, a(1)=1, a(2)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A052912.P1067940631383400613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  2 * (f1 (n - 1) - (-f1 (n - 3)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052912.P1067940631383400613

namespace A052912

/-- `∑[2*(a(n-1)-ceil(-a(n-3)))]` -/
def P1067940631383400613.Spec : Prop :=
  ∀ n, P1067940631383400613.a n = A052912 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1067940631383400613.correct : P1067940631383400613.Spec := by
  sequence_tactic Tactics.keepers_merged [A052912] [A052912.P1067940631383400613.f1, A052912.P1067940631383400613.a, A052912.P3655550449553510719.a] []

end A052912

/-! ## A052912.P11294818989960107596

`a(n-1)+a(n-1)+a(n-3)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A052912.P11294818989960107596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 3) + a (n - 3)))

end

end A052912.P11294818989960107596

namespace A052912

/-- `a(n-1)+a(n-1)+a(n-3)+a(n-3)` -/
def P11294818989960107596.Spec : Prop :=
  ∀ n, (P11294818989960107596.a n : ℤ) = A052912 n

/-- Found by the tactic `generating_function`. -/
theorem P11294818989960107596.correct : P11294818989960107596.Spec := by
  sequence_tactic Tactics.generating_function [A052912] [A052912.P11294818989960107596.a, A052912.P3655550449553510719.a] [] {numerator := [1], denominator := [1, -2, 0, -2], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052912

/-! ## A052912.P16007335704771727144

`∑[A077999(n)]`
-/

namespace A052912.P16007335704771727144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052912.P16007335704771727144

namespace A052912

/-- `∑[A077999(n)]` -/
def P16007335704771727144.Spec : Prop :=
  ∀ n, P16007335704771727144.a n = A052912 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16007335704771727144.correct : P16007335704771727144.Spec := by
  sequence_tactic Tactics.common_recurrence [A052912] [A052912.P16007335704771727144.f1, A052912.P16007335704771727144.a, A052912.P3655550449553510719.a] [A077999, A077999.P5569483175579266823.a] {expansion := "canonical", numerator := [1], denominator := [1, -2, 0, -2], common := [1, -3, 2, -2, 2], part := [1, -2, 0, -2], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -1], [1, -2, 0, -2], [1], 0, 0, []]]}

end A052912

/-! ## A052912.P3295338286174927620

`∑[abs(A110524(n))]`
-/

namespace A052912.P3295338286174927620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110524 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052912.P3295338286174927620

namespace A052912

/-- `∑[abs(A110524(n))]` -/
def P3295338286174927620.Spec : Prop :=
  ∀ n, P3295338286174927620.a n = A052912 n

end A052912

/-! ## A052912.P10352539233255196700

`A239333(n)+A239333(n)-A077999(n+1)`
-/

namespace A052912.P10352539233255196700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239333 n + (A239333 n - A077999 (n + 1))

end

end A052912.P10352539233255196700

namespace A052912

/-- `A239333(n)+A239333(n)-A077999(n+1)` -/
def P10352539233255196700.Spec : Prop :=
  ∀ n, P10352539233255196700.a n = A052912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10352539233255196700.correct : P10352539233255196700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052912] [A052912.P10352539233255196700.a, A052912.P3655550449553510719.a] [A077999, A077999.P5569483175579266823.a, A239333, A239333.P7440387068817124374.a]

end A052912

/-! ## A052912.P9428944638469094689

`abs(∑[A078062(n)])`
-/

namespace A052912.P9428944638469094689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052912.P9428944638469094689

namespace A052912

/-- `abs(∑[A078062(n)])` -/
def P9428944638469094689.Spec : Prop :=
  ∀ n, P9428944638469094689.a n = A052912 n

end A052912

/-! ## A052912.P16382680809461166886

`A239040(n+1)-A239333(n+1)`
-/

namespace A052912.P16382680809461166886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239040 (n + 1) - A239333 (n + 1)

end

end A052912.P16382680809461166886

namespace A052912

/-- `A239040(n+1)-A239333(n+1)` -/
def P16382680809461166886.Spec : Prop :=
  ∀ n, P16382680809461166886.a n = A052912 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16382680809461166886.correct : P16382680809461166886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052912] [A052912.P16382680809461166886.a, A052912.P3655550449553510719.a] [A239040, A239040.P12123050277820941157.a, A239333, A239333.P7440387068817124374.a]

end A052912

/-! ## A052912.P17458694682788283388

`A239333(n+2)%A239333(n+1)`
-/

namespace A052912.P17458694682788283388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239333 (n + 2)) (A239333 (n + 1))

end

end A052912.P17458694682788283388

namespace A052912

/-- `A239333(n+2)%A239333(n+1)` -/
def P17458694682788283388.Spec : Prop :=
  ∀ n, P17458694682788283388.a n = A052912 n

end A052912

/-! ## A052912.P3535355050876485967

`A077851(n+1)-(A077999(n+1)+A077851(n))`
-/

namespace A052912.P3535355050876485967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077851 (n + 1) - (A077999 (n + 1) + A077851 n)

end

end A052912.P3535355050876485967

namespace A052912

/-- `A077851(n+1)-(A077999(n+1)+A077851(n))` -/
def P3535355050876485967.Spec : Prop :=
  ∀ n, P3535355050876485967.a n = A052912 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3535355050876485967.correct : P3535355050876485967.Spec := by
  sequence_tactic Tactics.common_recurrence [A052912] [A052912.P3535355050876485967.a, A052912.P3655550449553510719.a] [A077851, A077851.P859344082722273856.a, A077999, A077999.P5569483175579266823.a] {expansion := "canonical", numerator := [1], denominator := [1, -2, 0, -2], common := [1, -5, 8, -8, 12, -8, 4, -4], part := [1, -5, 8, -8, 12, -8, 4, -4], cofactor := [1, -3, 2, -2, 2], base := 7, partial_sum := 0, terms := [[[1], [1, -3, 2, -2, 2], [1, -2, 0, -2], 0, 0, []], [[1], [1, -3, 2, -2, 2], [1, -2, 0, -2], 1, 0, []], [[1, -1], [1, -2, 0, -2], [1, -3, 2, -2, 2], 1, 0, []]]}

end A052912

/-! ## A052912.P5153846048762330509

`∑[A110522(∑[n])*A110524(n)]`
-/

namespace A052912.P5153846048762330509
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110522 (∑ j ∈ Finset.range (n + 1), f2 j) * A110524 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052912.P5153846048762330509

namespace A052912

/-- `∑[A110522(∑[n])*A110524(n)]` -/
def P5153846048762330509.Spec : Prop :=
  ∀ n, P5153846048762330509.a n = A052912 n

end A052912

/-!
# A052913: a(n+2) = 5*a(n+1) - 2*a(n), with a(0) = 1, a(1) = 4.

The programs for A052913, the canonical program `A052913.P11197689299417475169` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052913 has offset 0).

The definition of A052913 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A052913.anchor : A052913 0 = 1 ∧ A052913 1 = 4 ∧ ∀ n, A052913 (n + 2) = 5 * A052913 (n + 1) - 2 * A052913 n` in `Proof.A052.A052913`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052913.P11627947421829804186

`ogf((1-x)/(1-5x+2x^2))`
-/

namespace A052913.P11627947421829804186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -5, 2] n

end

end A052913.P11627947421829804186

namespace A052913

/-- `ogf((1-x)/(1-5x+2x^2))` -/
def P11627947421829804186.Spec : Prop :=
  ∀ n, P11627947421829804186.a n = A052913 n

/-- Found by the tactic `generating_function`. -/
theorem P11627947421829804186.correct : P11627947421829804186.Spec := by
  sequence_tactic Tactics.generating_function [A052913] [A052913.P11627947421829804186.a, A052913.P11197689299417475169.a] [] {numerator := [1, -1], denominator := [1, -5, 2], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A052913

/-! ## A052913.P11197689299417475169

`5*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052913

/-- `5*a(n-1)-2*a(n-2)` -/
def P11197689299417475169.Spec : Prop :=
  ∀ n, P11197689299417475169.a n = A052913 n

theorem P11197689299417475169.correct : P11197689299417475169.Spec := by
  intro n
  simp only [A052913]

end A052913

/-! ## A052913.P14861870689323611814

`∑{#}[2^(n+1)-1-2^n, A070871(#+2^n)]`
-/

namespace A052913.P14861870689323611814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - 1 - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A070871 (k + 2 ^ n)

end

end A052913.P14861870689323611814

namespace A052913

/-- `∑{#}[2^(n+1)-1-2^n, A070871(#+2^n)]` -/
def P14861870689323611814.Spec : Prop :=
  ∀ n, P14861870689323611814.a n = A052913 n

end A052913

/-! ## A052913.P3981897134065868946

`∑[A060801(n)]`
-/

namespace A052913.P3981897134065868946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060801 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052913.P3981897134065868946

namespace A052913

/-- `∑[A060801(n)]` -/
def P3981897134065868946.Spec : Prop :=
  ∀ n, P3981897134065868946.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3981897134065868946.correct : P3981897134065868946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P3981897134065868946.f1, A052913.P3981897134065868946.a, A052913.P11197689299417475169.a] [A060801, A060801.P10041296958221191850.a]

end A052913

/-! ## A052913.P17294156244051274277

`A079162(Δ[n²])`
-/

namespace A052913.P17294156244051274277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A052913.P17294156244051274277

namespace A052913

/-- `A079162(Δ[n²])` -/
def P17294156244051274277.Spec : Prop :=
  ∀ n, P17294156244051274277.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17294156244051274277.correct : P17294156244051274277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P17294156244051274277.f1, A052913.P17294156244051274277.a, A052913.P11197689299417475169.a] [A079162, A079162.P697791653568111685.a]

end A052913

/-! ## A052913.P14643697517155124440

`Δ[A005824(2*n)]`
-/

namespace A052913.P14643697517155124440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005824 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P14643697517155124440

namespace A052913

/-- `Δ[A005824(2*n)]` -/
def P14643697517155124440.Spec : Prop :=
  ∀ n, P14643697517155124440.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14643697517155124440.correct : P14643697517155124440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P14643697517155124440.f1, A052913.P14643697517155124440.a, A052913.P11197689299417475169.a] [A005824, A005824.P4946524699460849175.a]

end A052913

/-! ## A052913.P13640865969289128098

`Δ[A249581(4*n)]`
-/

namespace A052913.P13640865969289128098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249581 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P13640865969289128098

namespace A052913

/-- `Δ[A249581(4*n)]` -/
def P13640865969289128098.Spec : Prop :=
  ∀ n, P13640865969289128098.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13640865969289128098.correct : P13640865969289128098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P13640865969289128098.f1, A052913.P13640865969289128098.a, A052913.P11197689299417475169.a] [A249581, A249581.P18017272305484022439.a]

end A052913

/-! ## A052913.P337926681309599269

`A147722(n+1)/2`
-/

namespace A052913.P337926681309599269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147722 (n + 1) : ℚ) / 2

end

end A052913.P337926681309599269

namespace A052913

/-- `A147722(n+1)/2` -/
def P337926681309599269.Spec : Prop :=
  ∀ n, P337926681309599269.a n = (A052913 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P337926681309599269.correct : P337926681309599269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P337926681309599269.a, A052913.P11197689299417475169.a] [A147722, A147722.P12009439855329277847.a]

end A052913

/-! ## A052913.P16273231533790853524

`Δ[(1-A106709(n))/2]`
-/

namespace A052913.P16273231533790853524
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A106709 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P16273231533790853524

namespace A052913

/-- `Δ[(1-A106709(n))/2]` -/
def P16273231533790853524.Spec : Prop :=
  ∀ n, P16273231533790853524.a n = (A052913 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16273231533790853524.correct : P16273231533790853524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P16273231533790853524.f1, A052913.P16273231533790853524.a, A052913.P11197689299417475169.a] [A106709, A106709.P17410200362490289654.a]

end A052913

/-! ## A052913.P16641039512251666302

`Δ[A079162(2*n)/2]`
-/

namespace A052913.P16641039512251666302
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079162 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P16641039512251666302

namespace A052913

/-- `Δ[A079162(2*n)/2]` -/
def P16641039512251666302.Spec : Prop :=
  ∀ n, P16641039512251666302.a n = (A052913 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16641039512251666302.correct : P16641039512251666302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P16641039512251666302.f1, A052913.P16641039512251666302.a, A052913.P11197689299417475169.a] [A079162, A079162.P697791653568111685.a]

end A052913

/-! ## A052913.P6430215833285931687

`Δ[Δ[abs(A152594(n)/2)]]`
-/

namespace A052913.P6430215833285931687
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A152594 n : ℚ) / 2|

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P6430215833285931687

namespace A052913

/-- `Δ[Δ[abs(A152594(n)/2)]]` -/
def P6430215833285931687.Spec : Prop :=
  ∀ n, P6430215833285931687.a n = (A052913 n : ℚ)

end A052913

/-! ## A052913.P8136086522683288862

`∑{#}[n, C(n, #)*A007482(#)]`
-/

namespace A052913.P8136086522683288862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A007482 k

end

end A052913.P8136086522683288862

namespace A052913

/-- `∑{#}[n, C(n, #)*A007482(#)]` -/
def P8136086522683288862.Spec : Prop :=
  ∀ n, P8136086522683288862.a n = A052913 n

end A052913

/-! ## A052913.P16653299170091194621

`A204091(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A052913.P16653299170091194621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A204091 n + 2 * a (n - 1)

end

end A052913.P16653299170091194621

namespace A052913

/-- `A204091(n)+2*a(n-1)` -/
def P16653299170091194621.Spec : Prop :=
  ∀ n, P16653299170091194621.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16653299170091194621.correct : P16653299170091194621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P16653299170091194621.a, A052913.P11197689299417475169.a] [A204091, A204091.P3000982397375792201.a]

end A052913

/-! ## A052913.P11420739284718343230

`record[A079162(floor(n/and(n+1, -(n+1)))+1)]`
-/

namespace A052913.P11420739284718343230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079162 (⌊(n : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ)⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052913.P11420739284718343230

namespace A052913

/-- `record[A079162(floor(n/and(n+1, -(n+1)))+1)]` -/
def P11420739284718343230.Spec : Prop :=
  ∀ n, P11420739284718343230.a n = A052913 n

end A052913

/-! ## A052913.P12781778126012296357

`A020698(n)-A107839(n)`
-/

namespace A052913.P12781778126012296357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020698 n - A107839 n

end

end A052913.P12781778126012296357

namespace A052913

/-- `A020698(n)-A107839(n)` -/
def P12781778126012296357.Spec : Prop :=
  ∀ n, P12781778126012296357.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12781778126012296357.correct : P12781778126012296357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P12781778126012296357.a, A052913.P11197689299417475169.a] [A020698, A020698.P10314354358028169608.a, A107839, A107839.P12919634097150429934.a]

end A052913

/-! ## A052913.P12942528429121894751

`A147722(n)-A106709(n)`
-/

namespace A052913.P12942528429121894751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n - A106709 n

end

end A052913.P12942528429121894751

namespace A052913

/-- `A147722(n)-A106709(n)` -/
def P12942528429121894751.Spec : Prop :=
  ∀ n, P12942528429121894751.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12942528429121894751.correct : P12942528429121894751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P12942528429121894751.a, A052913.P11197689299417475169.a] [A106709, A106709.P17410200362490289654.a, A147722, A147722.P12009439855329277847.a]

end A052913

/-! ## A052913.P1816140878878095686

`Δ[A052984(n)-A147722(n)]`
-/

namespace A052913.P1816140878878095686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052984 n - A147722 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052913.P1816140878878095686

namespace A052913

/-- `Δ[A052984(n)-A147722(n)]` -/
def P1816140878878095686.Spec : Prop :=
  ∀ n, P1816140878878095686.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1816140878878095686.correct : P1816140878878095686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P1816140878878095686.f1, A052913.P1816140878878095686.a, A052913.P11197689299417475169.a] [A052984, A052984.P4855201715455089674.a, A147722, A147722.P12009439855329277847.a]

end A052913

/-! ## A052913.P13371645847734484677

`A052984(n+1)-A020698(n)`
-/

namespace A052913.P13371645847734484677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052984 (n + 1) - A020698 n

end

end A052913.P13371645847734484677

namespace A052913

/-- `A052984(n+1)-A020698(n)` -/
def P13371645847734484677.Spec : Prop :=
  ∀ n, P13371645847734484677.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13371645847734484677.correct : P13371645847734484677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P13371645847734484677.a, A052913.P11197689299417475169.a] [A020698, A020698.P10314354358028169608.a, A052984, A052984.P4855201715455089674.a]

end A052913

/-! ## A052913.P1260760187846768360

`A052984(n)+A005824(2*n)`
-/

namespace A052913.P1260760187846768360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052984 n + A005824 (2 * n)

end

end A052913.P1260760187846768360

namespace A052913

/-- `A052984(n)+A005824(2*n)` -/
def P1260760187846768360.Spec : Prop :=
  ∀ n, P1260760187846768360.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1260760187846768360.correct : P1260760187846768360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P1260760187846768360.a, A052913.P11197689299417475169.a] [A005824, A005824.P4946524699460849175.a, A052984, A052984.P4855201715455089674.a]

end A052913

/-! ## A052913.P102996166016746184

`A107839(n)-A005824(2*n)`
-/

namespace A052913.P102996166016746184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107839 n - A005824 (2 * n)

end

end A052913.P102996166016746184

namespace A052913

/-- `A107839(n)-A005824(2*n)` -/
def P102996166016746184.Spec : Prop :=
  ∀ n, P102996166016746184.a n = A052913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P102996166016746184.correct : P102996166016746184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052913] [A052913.P102996166016746184.a, A052913.P11197689299417475169.a] [A005824, A005824.P4946524699460849175.a, A107839, A107839.P12919634097150429934.a]

end A052913

/-!
# A052914: Expansion of (1-x)/(1 - x - x^3 - 2*x^4 + 2*x^5).

The programs for A052914, the canonical program `A052914.P4016644174638865457` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052914 has offset 0).

The definition of A052914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-x^3-2x^4+2x^5))` (program `A052914.P4016644174638865457`, by `A052914.P4016644174638865457.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052914.P4016644174638865457

`ogf((1-x)/(1-x-x^3-2x^4+2x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052914

/-- `ogf((1-x)/(1-x-x^3-2x^4+2x^5))` -/
def P4016644174638865457.Spec : Prop :=
  ∀ n, P4016644174638865457.a n = A052914 n

theorem P4016644174638865457.correct : P4016644174638865457.Spec := by
  intro n
  simp only [A052914]

end A052914

/-! ## A052914.P11221895136433290817

`a(n-1)+a(n-3)+2*a(n-4)-2*a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=3`
-/

namespace A052914.P11221895136433290817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 3] fun n a =>
  a (n - 1) + a (n - 3) + 2 * a (n - 4) - 2 * a (n - 5)

end

end A052914.P11221895136433290817

namespace A052914

/-- `a(n-1)+a(n-3)+2*a(n-4)-2*a(n-5)` -/
def P11221895136433290817.Spec : Prop :=
  ∀ n, P11221895136433290817.a n = A052914 n

/-- Found by the tactic `generating_function`. -/
theorem P11221895136433290817.correct : P11221895136433290817.Spec := by
  sequence_tactic Tactics.generating_function [A052914] [A052914.P11221895136433290817.a, A052914.P4016644174638865457.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -1, -2, 2], expansion := "canonical", seeds := 5, shifts := [1, 3, 4, 5], features := []}

end A052914

/-!
# A052915: Expansion of (1-x)/(1 - x - x^2 - 3*x^3 + 3*x^4).

The programs for A052915, the canonical program `A052915.P3153660638766742014` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052915 has offset 0).

The definition of A052915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-x^2-3x^3+3x^4))` (program `A052915.P3153660638766742014`, by `A052915.P3153660638766742014.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052915.P3153660638766742014

`ogf((1-x)/(1-x-x^2-3x^3+3x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052915

/-- `ogf((1-x)/(1-x-x^2-3x^3+3x^4))` -/
def P3153660638766742014.Spec : Prop :=
  ∀ n, P3153660638766742014.a n = A052915 n

theorem P3153660638766742014.correct : P3153660638766742014.Spec := by
  intro n
  simp only [A052915]

end A052915

/-! ## A052915.P10591527419524236884

`a(n-1)+a(n-2)+3*a(n-3)-3*a(n-4)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=4`
-/

namespace A052915.P10591527419524236884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 4] fun n a =>
  a (n - 1) + a (n - 2) + 3 * a (n - 3) - 3 * a (n - 4)

end

end A052915.P10591527419524236884

namespace A052915

/-- `a(n-1)+a(n-2)+3*a(n-3)-3*a(n-4)` -/
def P10591527419524236884.Spec : Prop :=
  ∀ n, P10591527419524236884.a n = A052915 n

/-- Found by the tactic `generating_function`. -/
theorem P10591527419524236884.correct : P10591527419524236884.Spec := by
  sequence_tactic Tactics.generating_function [A052915] [A052915.P10591527419524236884.a, A052915.P3153660638766742014.a] [] {numerator := [1, -1], denominator := [1, -1, -1, -3, 3], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A052915

/-!
# A052916: Expansion of (1-x)/(1 - x - 2*x^3 + x^4).

The programs for A052916, the canonical program `A052916.P9415419215892109669` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052916 has offset 0).

The definition of A052916 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-2x^3+x^4))` (program `A052916.P9415419215892109669`, by `A052916.P9415419215892109669.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052916.P9415419215892109669

`ogf((1-x)/(1-x-2x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052916

/-- `ogf((1-x)/(1-x-2x^3+x^4))` -/
def P9415419215892109669.Spec : Prop :=
  ∀ n, P9415419215892109669.a n = A052916 n

theorem P9415419215892109669.correct : P9415419215892109669.Spec := by
  intro n
  simp only [A052916]

end A052916

/-! ## A052916.P8621804390433706204

`a(n-1)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052916.P8621804390433706204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  a (n - 1) + 2 * a (n - 3) - a (n - 4)

end

end A052916.P8621804390433706204

namespace A052916

/-- `a(n-1)+2*a(n-3)-a(n-4)` -/
def P8621804390433706204.Spec : Prop :=
  ∀ n, P8621804390433706204.a n = A052916 n

/-- Found by the tactic `generating_function`. -/
theorem P8621804390433706204.correct : P8621804390433706204.Spec := by
  sequence_tactic Tactics.generating_function [A052916] [A052916.P8621804390433706204.a, A052916.P9415419215892109669.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -2, 1], expansion := "canonical", seeds := 4, shifts := [1, 3, 4], features := []}

end A052916

/-! ## A052916.P17232177247371042171

`a(n-1)+a(n-3)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052916.P17232177247371042171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  a (n - 1) + (a (n - 3) + (a (n - 3) - a (n - 4)))

end

end A052916.P17232177247371042171

namespace A052916

/-- `a(n-1)+a(n-3)+a(n-3)-a(n-4)` -/
def P17232177247371042171.Spec : Prop :=
  ∀ n, P17232177247371042171.a n = A052916 n

/-- Found by the tactic `generating_function`. -/
theorem P17232177247371042171.correct : P17232177247371042171.Spec := by
  sequence_tactic Tactics.generating_function [A052916] [A052916.P17232177247371042171.a, A052916.P9415419215892109669.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -2, 1], expansion := "canonical", seeds := 4, shifts := [1, 3, 4], features := []}

end A052916

/-! ## A052916.P9111342741910468059

`a(n-1)-(a(n-4)-a(n-3)-a(n-3))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052916.P9111342741910468059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 3) - a (n - 3))

end

end A052916.P9111342741910468059

namespace A052916

/-- `a(n-1)-(a(n-4)-a(n-3)-a(n-3))` -/
def P9111342741910468059.Spec : Prop :=
  ∀ n, P9111342741910468059.a n = A052916 n

/-- Found by the tactic `generating_function`. -/
theorem P9111342741910468059.correct : P9111342741910468059.Spec := by
  sequence_tactic Tactics.generating_function [A052916] [A052916.P9111342741910468059.a, A052916.P9415419215892109669.a] [] {numerator := [1, -1], denominator := [1, -1, 0, -2, 1], expansion := "canonical", seeds := 4, shifts := [1, 3, 4], features := []}

end A052916

/-! ## A052916.P1121389351539899419

`A176848(n)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A052916.P1121389351539899419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A176848 n + a (n - 3)

end

end A052916.P1121389351539899419

namespace A052916

/-- `A176848(n)+a(n-3)` -/
def P1121389351539899419.Spec : Prop :=
  ∀ n, P1121389351539899419.a n = A052916 n

end A052916

/-! ## A052916.P15536947287491630958

`Δ[A176848(n+2)]`
-/

namespace A052916.P15536947287491630958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176848 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052916.P15536947287491630958

namespace A052916

/-- `Δ[A176848(n+2)]` -/
def P15536947287491630958.Spec : Prop :=
  ∀ n, P15536947287491630958.a n = A052916 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15536947287491630958.correct : P15536947287491630958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052916] [A052916.P15536947287491630958.f1, A052916.P15536947287491630958.a, A052916.P9415419215892109669.a] [A176848, A176848.P9777343039372423874.f1, A176848.P9777343039372423874.a]

end A052916

/-! ## A052916.P6999446901413438281

`Δ[Δ[A113435(n+1)]]`
-/

namespace A052916.P6999446901413438281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113435 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052916.P6999446901413438281

namespace A052916

/-- `Δ[Δ[A113435(n+1)]]` -/
def P6999446901413438281.Spec : Prop :=
  ∀ n, P6999446901413438281.a n = A052916 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6999446901413438281.correct : P6999446901413438281.Spec := by
  sequence_tactic Tactics.common_recurrence [A052916] [A052916.P6999446901413438281.f2, A052916.P6999446901413438281.f1, A052916.P6999446901413438281.a, A052916.P9415419215892109669.a] [A113435, A113435.P11780095909430242374.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, 0, -2, 1], common := [1, -1, 0, -2, 1], part := [1, -1, 0, -2, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, 0, -2, 1], [1], 1, 0, [4, 1, 3, 4]], [[0, 0, 0, 0], [1, -1, 0, -2, 1], [1], 2, 0, [4, 1, 3, 4]], [[0, 0, 0, 0], [1, -1, 0, -2, 1], [1], 3, 0, [4, 1, 3, 4]]]}

end A052916

/-!
# A052917: Expansion of 1/(1-3*x-x^4).

The programs for A052917, the canonical program `A052917.P5504562090487486441` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052917 has offset 0).

The definition of A052917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x-x^4))` (program `A052917.P5504562090487486441`, by `A052917.P5504562090487486441.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052917.P5504562090487486441

`ogf(1/(1-3x-x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052917

/-- `ogf(1/(1-3x-x^4))` -/
def P5504562090487486441.Spec : Prop :=
  ∀ n, P5504562090487486441.a n = A052917 n

theorem P5504562090487486441.correct : P5504562090487486441.Spec := by
  intro n
  simp only [A052917]

end A052917

/-! ## A052917.P11024637405586753779

`3*a(n-1)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27`
-/

namespace A052917.P11024637405586753779
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9, 27] fun n a =>
  3 * a (n - 1) + a (n - 4)

end

end A052917.P11024637405586753779

namespace A052917

/-- `3*a(n-1)+a(n-4)` -/
def P11024637405586753779.Spec : Prop :=
  ∀ n, (P11024637405586753779.a n : ℤ) = A052917 n

/-- Found by the tactic `generating_function`. -/
theorem P11024637405586753779.correct : P11024637405586753779.Spec := by
  sequence_tactic Tactics.generating_function [A052917] [A052917.P11024637405586753779.a, A052917.P5504562090487486441.a] [] {numerator := [1], denominator := [1, -3, 0, 0, -1], expansion := "canonical", seeds := 4, shifts := [1, 4], features := []}

end A052917

/-!
# A052918: a(0) = 1, a(1) = 5, a(n+1) = 5*a(n) + a(n-1).

The programs for A052918, the canonical program `A052918.P17795233823067635881` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052918 has offset 0).

The definition of A052918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052918.P11503214649532788447

`ogf(1/(1-5x-x^2))`
-/

namespace A052918.P11503214649532788447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, -1] n

end

end A052918.P11503214649532788447

namespace A052918

/-- `ogf(1/(1-5x-x^2))` -/
def P11503214649532788447.Spec : Prop :=
  ∀ n, P11503214649532788447.a n = A052918 n

/-- Found by the tactic `generating_function`. -/
theorem P11503214649532788447.correct : P11503214649532788447.Spec := by
  sequence_tactic Tactics.generating_function [A052918] [A052918.P11503214649532788447.a, A052918.P17795233823067635881.a] [] {numerator := [1], denominator := [1, -5, -1], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A052918

/-! ## A052918.P17795233823067635881

`5*a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052918

/-- `5*a(n-1)+a(n-2)` -/
def P17795233823067635881.Spec : Prop :=
  ∀ n, (P17795233823067635881.a n : ℤ) = A052918 n

theorem P17795233823067635881.correct : P17795233823067635881.Spec := by
  intro n
  simp only [A052918]

end A052918

/-! ## A052918.P13940532681200034369

`record[(5-col(n))*T(n-1,k)+T(n-2,k)]` with `a(0)=1`
-/

namespace A052918.P13940532681200034369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (5 - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052918.P13940532681200034369

namespace A052918

/-- `record[(5-col(n))*T(n-1,k)+T(n-2,k)]` -/
def P13940532681200034369.Spec : Prop :=
  ∀ n, P13940532681200034369.a n = A052918 n

end A052918

/-! ## A052918.P8429753940549577015

`∑[a(n-2)+lcm(5, a(n-1))]` with `a(0)=1, a(1)=4`
-/

namespace A052918.P8429753940549577015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) + Nat.lcm 5 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052918.P8429753940549577015

namespace A052918

/-- `∑[a(n-2)+lcm(5, a(n-1))]` -/
def P8429753940549577015.Spec : Prop :=
  ∀ n, (P8429753940549577015.a n : ℤ) = A052918 n

end A052918

/-! ## A052918.P1256561111355707326

`∑{#}[n, C(n-#, #)*5^(n-2*#)]`
-/

namespace A052918.P1256561111355707326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A052918.P1256561111355707326

namespace A052918

/-- `∑{#}[n, C(n-#, #)*5^(n-2*#)]` -/
def P1256561111355707326.Spec : Prop :=
  ∀ n, P1256561111355707326.a n = (A052918 n : ℚ)

end A052918

/-! ## A052918.P9179484097766889754

`6*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A052918.P9179484097766889754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  6 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A052918.P9179484097766889754

namespace A052918

/-- `6*a(n-1)-(a(n-1)-a(n-2))` -/
def P9179484097766889754.Spec : Prop :=
  ∀ n, P9179484097766889754.a n = A052918 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9179484097766889754.correct : P9179484097766889754.Spec := by
  sequence_tactic Tactics.keepers_merged [A052918] [A052918.P9179484097766889754.a, A052918.P17795233823067635881.a] []

end A052918

/-! ## A052918.P1702395174970458519

`∑[A100237(n)]`
-/

namespace A052918.P1702395174970458519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100237 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052918.P1702395174970458519

namespace A052918

/-- `∑[A100237(n)]` -/
def P1702395174970458519.Spec : Prop :=
  ∀ n, P1702395174970458519.a n = A052918 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1702395174970458519.correct : P1702395174970458519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P1702395174970458519.f1, A052918.P1702395174970458519.a, A052918.P17795233823067635881.a] [A100237, A100237.P9888519358899803552.a]

end A052918

/-! ## A052918.P2195913276598485400

`A087130(n)-a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A052918.P2195913276598485400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  A087130 n - a (n - 2)

end

end A052918.P2195913276598485400

namespace A052918

/-- `A087130(n)-a(n-2)` -/
def P2195913276598485400.Spec : Prop :=
  ∀ n, P2195913276598485400.a n = A052918 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2195913276598485400.correct : P2195913276598485400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P2195913276598485400.a, A052918.P17795233823067635881.a] [A087130, A087130.P12768524989575923156.a]

end A052918

/-! ## A052918.P5997867073600672284

`A015449(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052918.P5997867073600672284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A015449 (n + 1) - a (n - 1)

end

end A052918.P5997867073600672284

namespace A052918

/-- `A015449(n+1)-a(n-1)` -/
def P5997867073600672284.Spec : Prop :=
  ∀ n, P5997867073600672284.a n = A052918 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5997867073600672284.correct : P5997867073600672284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P5997867073600672284.a, A052918.P17795233823067635881.a] [A015449, A015449.P17972452977600594882.a]

end A052918

/-! ## A052918.P6622182363087536460

`∑[A087130(n)-A015449(n)]`
-/

namespace A052918.P6622182363087536460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087130 n - A015449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052918.P6622182363087536460

namespace A052918

/-- `∑[A087130(n)-A015449(n)]` -/
def P6622182363087536460.Spec : Prop :=
  ∀ n, P6622182363087536460.a n = A052918 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6622182363087536460.correct : P6622182363087536460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P6622182363087536460.f1, A052918.P6622182363087536460.a, A052918.P17795233823067635881.a] [A015449, A015449.P17972452977600594882.a, A087130, A087130.P12768524989575923156.a]

end A052918

/-! ## A052918.P9137692814446686437

`(A015449(n)+Δ[A164581(n)])/2`
-/

namespace A052918.P9137692814446686437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164581 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015449 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A052918.P9137692814446686437

namespace A052918

/-- `(A015449(n)+Δ[A164581(n)])/2` -/
def P9137692814446686437.Spec : Prop :=
  ∀ n, P9137692814446686437.a n = (A052918 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9137692814446686437.correct : P9137692814446686437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P9137692814446686437.f1, A052918.P9137692814446686437.a, A052918.P17795233823067635881.a] [A015449, A015449.P17972452977600594882.a, A164581, A164581.P7253888553980870521.a]

end A052918

/-! ## A052918.P5473646131484245791

`A164581(n+1)-A015449(n+1)`
-/

namespace A052918.P5473646131484245791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164581 (n + 1) - A015449 (n + 1)

end

end A052918.P5473646131484245791

namespace A052918

/-- `A164581(n+1)-A015449(n+1)` -/
def P5473646131484245791.Spec : Prop :=
  ∀ n, P5473646131484245791.a n = A052918 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5473646131484245791.correct : P5473646131484245791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P5473646131484245791.a, A052918.P17795233823067635881.a] [A015449, A015449.P17972452977600594882.a, A164581, A164581.P7253888553980870521.a]

end A052918

/-! ## A052918.P6059776705505326739

`A155181(n+1)/4`
-/

namespace A052918.P6059776705505326739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155181 (n + 1) : ℚ) / 4

end

end A052918.P6059776705505326739

namespace A052918

/-- `A155181(n+1)/4` -/
def P6059776705505326739.Spec : Prop :=
  ∀ n, P6059776705505326739.a n = (A052918 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6059776705505326739.correct : P6059776705505326739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P6059776705505326739.a, A052918.P17795233823067635881.a] [A155181, A155181.P8199568193168241114.a]

end A052918

/-! ## A052918.P15780300828803649480

`Δ[A015449(n+1)/5]`
-/

namespace A052918.P15780300828803649480
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015449 (n + 1) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052918.P15780300828803649480

namespace A052918

/-- `Δ[A015449(n+1)/5]` -/
def P15780300828803649480.Spec : Prop :=
  ∀ n, P15780300828803649480.a n = (A052918 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15780300828803649480.correct : P15780300828803649480.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052918] [A052918.P15780300828803649480.f1, A052918.P15780300828803649480.a, A052918.P17795233823067635881.a] [A015449, A015449.P17972452977600594882.a]

end A052918

/-! ## A052918.P156553576787228508

`∑{#}[n, (-1)^(n-#)*C(n, #)*A018904(#)]`
-/

namespace A052918.P156553576787228508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A018904 k : ℚ)

end

end A052918.P156553576787228508

namespace A052918

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A018904(#)]` -/
def P156553576787228508.Spec : Prop :=
  ∀ n, P156553576787228508.a n = (A052918 n : ℚ)

end A052918

/-!
# A052919: a(n) = 1 + 2*3^(n-1) with a(0)=2.

The programs for A052919, the canonical program `A052919.P10447713765188693554` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052919 has offset 0).

The definition of A052919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052919.P508292766723330744

`ogf((2-5x+x^2)/(1-4x+3x^2))`
-/

namespace A052919.P508292766723330744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5, 1] [1, -4, 3] n

end

end A052919.P508292766723330744

namespace A052919

/-- `ogf((2-5x+x^2)/(1-4x+3x^2))` -/
def P508292766723330744.Spec : Prop :=
  ∀ n, P508292766723330744.a n = A052919 n

/-- Found by the tactic `generating_function`. -/
theorem P508292766723330744.correct : P508292766723330744.Spec := by
  sequence_tactic Tactics.generating_function [A052919] [A052919.P508292766723330744.a, A052919.P10447713765188693554.a] [] {numerator := [2, -5, 1], denominator := [1, -4, 3], expansion := "program", seeds := 3, shifts := [1, 2], features := []}

end A052919

/-! ## A052919.P10447713765188693554

`4*a(n-1)-3*a(n-2)` with `a(0)=2, a(1)=3, a(2)=7`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052919

/-- `4*a(n-1)-3*a(n-2)` -/
def P10447713765188693554.Spec : Prop :=
  ∀ n, P10447713765188693554.a n = A052919 n

theorem P10447713765188693554.correct : P10447713765188693554.Spec := by
  intro n
  simp only [A052919]

end A052919

/-! ## A052919.P8373620317344613749

`1+sqrt(A270473(n))`
-/

namespace A052919.P8373620317344613749
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 + Real.sqrt (A270473 n : ℝ)

end

end A052919.P8373620317344613749

namespace A052919

/-- `1+sqrt(A270473(n))` -/
def P8373620317344613749.Spec : Prop :=
  ∀ n, P8373620317344613749.a n = (A052919 n : ℝ)

end A052919

/-! ## A052919.P10597732958047039459

`1+Δ[floor(3^(n-1))]`
-/

namespace A052919.P10597732958047039459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (f1 (n + 1) - f1 n)

end

end A052919.P10597732958047039459

namespace A052919

/-- `1+Δ[floor(3^(n-1))]` -/
def P10597732958047039459.Spec : Prop :=
  ∀ n, P10597732958047039459.a n = A052919 n

end A052919

/-! ## A052919.P8061528209079069847

`3*a(n-1)-2` with `a(0)=2, a(1)=3`
-/

namespace A052919.P8061528209079069847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  3 * a (n - 1) - 2

end

end A052919.P8061528209079069847

namespace A052919

/-- `3*a(n-1)-2` -/
def P8061528209079069847.Spec : Prop :=
  ∀ n, P8061528209079069847.a n = A052919 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8061528209079069847.correct : P8061528209079069847.Spec := by
  sequence_tactic Tactics.keepers_merged [A052919] [A052919.P8061528209079069847.a, A052919.P10447713765188693554.a] []

end A052919

/-! ## A052919.P9324302311356687888

`or(2, Δ[floor(3^(n-1))]-1)`
-/

namespace A052919.P9324302311356687888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (n + 1) - f1 n - 1)

end

end A052919.P9324302311356687888

namespace A052919

/-- `or(2, Δ[floor(3^(n-1))]-1)` -/
def P9324302311356687888.Spec : Prop :=
  ∀ n, P9324302311356687888.a n = A052919 n

end A052919

/-! ## A052919.P11522799306111132279

`∑[a(n-1)/sqrt(1/9)]` with `a(0)=2, a(1)=1, a(2)=4`
-/

namespace A052919.P11522799306111132279
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [2, 1, 4] fun n f1 =>
  f1 (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052919.P11522799306111132279

namespace A052919

/-- `∑[a(n-1)/sqrt(1/9)]` -/
def P11522799306111132279.Spec : Prop :=
  ∀ n, P11522799306111132279.a n = (A052919 n : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11522799306111132279.correct : P11522799306111132279.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052919] [A052919.P11522799306111132279.f1, A052919.P11522799306111132279.a, A052919.P10447713765188693554.a] []

end A052919

/-! ## A052919.P9244926723549169436

`a(n-1)+a(n-1)+a(n-1)-2` with `a(0)=2, a(1)=3`
-/

namespace A052919.P9244926723549169436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 1)) - 2

end

end A052919.P9244926723549169436

namespace A052919

/-- `a(n-1)+a(n-1)+a(n-1)-2` -/
def P9244926723549169436.Spec : Prop :=
  ∀ n, P9244926723549169436.a n = A052919 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9244926723549169436.correct : P9244926723549169436.Spec := by
  sequence_tactic Tactics.keepers_merged [A052919] [A052919.P9244926723549169436.a, A052919.P10447713765188693554.a] []

end A052919

/-! ## A052919.P4457211391901310501

`Δ[A094388(n)+n]`
-/

namespace A052919.P4457211391901310501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052919.P4457211391901310501

namespace A052919

/-- `Δ[A094388(n)+n]` -/
def P4457211391901310501.Spec : Prop :=
  ∀ n, P4457211391901310501.a n = A052919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4457211391901310501.correct : P4457211391901310501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052919] [A052919.P4457211391901310501.f1, A052919.P4457211391901310501.a, A052919.P10447713765188693554.a] [A094388, A094388.P16914362371361978954.a]

end A052919

/-! ## A052919.P13208047280533997305

`Δ[A140429(n)+n]`
-/

namespace A052919.P13208047280533997305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052919.P13208047280533997305

namespace A052919

/-- `Δ[A140429(n)+n]` -/
def P13208047280533997305.Spec : Prop :=
  ∀ n, P13208047280533997305.a n = A052919 n

end A052919

/-! ## A052919.P8208264022221435948

`ceil(A079003(n+1)/2)`
-/

namespace A052919.P8208264022221435948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A079003 (n + 1) : ℚ) / 2⌉

end

end A052919.P8208264022221435948

namespace A052919

/-- `ceil(A079003(n+1)/2)` -/
def P8208264022221435948.Spec : Prop :=
  ∀ n, P8208264022221435948.a n = A052919 n

end A052919

/-! ## A052919.P4748962474619030004

`abs(floor(3^(n-1))-A034472(n))`
-/

namespace A052919.P4748962474619030004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A034472 n|

end

end A052919.P4748962474619030004

namespace A052919

/-- `abs(floor(3^(n-1))-A034472(n))` -/
def P4748962474619030004.Spec : Prop :=
  ∀ n, P4748962474619030004.a n = A052919 n

end A052919

/-! ## A052919.P4725653666060315996

`A025579(n+1)+a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A052919.P4725653666060315996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  A025579 (n + 1) + a (n - 1)

end

end A052919.P4725653666060315996

namespace A052919

/-- `A025579(n+1)+a(n-1)` -/
def P4725653666060315996.Spec : Prop :=
  ∀ n, P4725653666060315996.a n = A052919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4725653666060315996.correct : P4725653666060315996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052919] [A052919.P4725653666060315996.a, A052919.P10447713765188693554.a] [A025579, A025579.P2385008044274395620.a]

end A052919

/-! ## A052919.P1016573112839673682

`A054977(n)*A100702(n)`
-/

namespace A052919.P1016573112839673682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A100702 n

end

end A052919.P1016573112839673682

namespace A052919

/-- `A054977(n)*A100702(n)` -/
def P1016573112839673682.Spec : Prop :=
  ∀ n, P1016573112839673682.a n = A052919 n

end A052919

/-! ## A052919.P12498990203473587099

`A100702(n)*A294619(n+2)`
-/

namespace A052919.P12498990203473587099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100702 n * A294619 (n + 2)

end

end A052919.P12498990203473587099

namespace A052919

/-- `A100702(n)*A294619(n+2)` -/
def P12498990203473587099.Spec : Prop :=
  ∀ n, P12498990203473587099.a n = A052919 n

end A052919

/-! ## A052919.P10537864801807160550

`(A040000(n)+A003946(n))/A040000(n)`
-/

namespace A052919.P10537864801807160550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040000 n + A003946 n : ℚ) / (A040000 n : ℚ)

end

end A052919.P10537864801807160550

namespace A052919

/-- `(A040000(n)+A003946(n))/A040000(n)` -/
def P10537864801807160550.Spec : Prop :=
  ∀ n, P10537864801807160550.a n = (A052919 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10537864801807160550.correct : P10537864801807160550.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052919] [A052919.P10537864801807160550.a, A052919.P10447713765188693554.a] [A003946, A003946.P16906267465822723131.a, A040000, A040000.P13981935369101830614.a]

end A052919

/-! ## A052919.P8837492239021941385

`(A198635(n)+1)/3`
-/

namespace A052919.P8837492239021941385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198635 n + 1 : ℚ) / 3

end

end A052919.P8837492239021941385

namespace A052919

/-- `(A198635(n)+1)/3` -/
def P8837492239021941385.Spec : Prop :=
  ∀ n, P8837492239021941385.a n = (A052919 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8837492239021941385.correct : P8837492239021941385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052919] [A052919.P8837492239021941385.a, A052919.P10447713765188693554.a] [A198635, A198635.P6742792106608287894.a]

end A052919

/-! ## A052919.P13298394203556307896

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A243514(#+1)]`
-/

namespace A052919.P13298394203556307896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A243514 (k + 1) : ℚ)

end

end A052919.P13298394203556307896

namespace A052919

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A243514(#+1)]` -/
def P13298394203556307896.Spec : Prop :=
  ∀ n, P13298394203556307896.a n = (A052919 n : ℚ)

end A052919

/-! ## A052919.P4599432262097568169

`A094617(A212342(n+1))`
-/

namespace A052919.P4599432262097568169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094617 (A212342 (n + 1)).toNat

end

end A052919.P4599432262097568169

namespace A052919

/-- `A094617(A212342(n+1))` -/
def P4599432262097568169.Spec : Prop :=
  ∀ n, P4599432262097568169.a n = A052919 n

end A052919

/-!
# A052920: a(n) = a(n-3) + a(n-5) with initial values 1,0,0,1,0.

The programs for A052920, the canonical program `A052920.P10176569915456252614` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052920 has offset 0).

The definition of A052920 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-3)+a(n-5)` (program `A052920.P10176569915456252614`, by `A052920.P10176569915456252614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052920.P10176569915456252614

`a(n-3)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052920

/-- `a(n-3)+a(n-5)` -/
def P10176569915456252614.Spec : Prop :=
  ∀ n, (P10176569915456252614.a n : ℤ) = A052920 n

theorem P10176569915456252614.correct : P10176569915456252614.Spec := by
  intro n
  simp only [A052920]

end A052920

/-! ## A052920.P2825817184179223682

`ogf(1/(1-x^3-x^5))`
-/

namespace A052920.P2825817184179223682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, -1] n

end

end A052920.P2825817184179223682

namespace A052920

/-- `ogf(1/(1-x^3-x^5))` -/
def P2825817184179223682.Spec : Prop :=
  ∀ n, P2825817184179223682.a n = A052920 n

/-- Found by the tactic `generating_function`. -/
theorem P2825817184179223682.correct : P2825817184179223682.Spec := by
  sequence_tactic Tactics.generating_function [A052920] [A052920.P2825817184179223682.a, A052920.P10176569915456252614.a] [] {numerator := [1], denominator := [1, 0, 0, -1, 0, -1], expansion := "program", seeds := 5, shifts := [3, 5], features := []}

end A052920

/-! ## A052920.P9867745018888284382

`Δ[A226503(n+5)]`
-/

namespace A052920.P9867745018888284382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226503 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052920.P9867745018888284382

namespace A052920

/-- `Δ[A226503(n+5)]` -/
def P9867745018888284382.Spec : Prop :=
  ∀ n, P9867745018888284382.a n = A052920 n

end A052920

/-! ## A052920.P3175280011434061600

`A226503(n+6)-A226503(n+5)`
-/

namespace A052920.P3175280011434061600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226503 (n + 6) - A226503 (n + 5)

end

end A052920.P3175280011434061600

namespace A052920

/-- `A226503(n+6)-A226503(n+5)` -/
def P3175280011434061600.Spec : Prop :=
  ∀ n, P3175280011434061600.a n = A052920 n

end A052920

/-! ## A052920.P465370762829814736

`A309236(A376784(n))`
-/

namespace A052920.P465370762829814736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309236 (A376784 n).toNat

end

end A052920.P465370762829814736

namespace A052920

/-- `A309236(A376784(n))` -/
def P465370762829814736.Spec : Prop :=
  ∀ n, P465370762829814736.a n = A052920 n

end A052920

/-!
# A052921: Expansion of (1 - x)/(1 - 3*x + 2*x^2 - x^3).

The programs for A052921, the canonical program `A052921.P10942325696102487285` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052921 has offset 0).

The definition of A052921 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x+2x^2-x^3))` (program `A052921.P10942325696102487285`, by `A052921.P10942325696102487285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052921.P10942325696102487285

`ogf((1-x)/(1-3x+2x^2-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052921

/-- `ogf((1-x)/(1-3x+2x^2-x^3))` -/
def P10942325696102487285.Spec : Prop :=
  ∀ n, P10942325696102487285.a n = A052921 n

theorem P10942325696102487285.correct : P10942325696102487285.Spec := by
  intro n
  simp only [A052921]

end A052921

/-! ## A052921.P11798946070887165265

`3*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A052921.P11798946070887165265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) + a (n - 3)

end

end A052921.P11798946070887165265

namespace A052921

/-- `3*a(n-1)-2*a(n-2)+a(n-3)` -/
def P11798946070887165265.Spec : Prop :=
  ∀ n, P11798946070887165265.a n = A052921 n

/-- Found by the tactic `generating_function`. -/
theorem P11798946070887165265.correct : P11798946070887165265.Spec := by
  sequence_tactic Tactics.generating_function [A052921] [A052921.P11798946070887165265.a, A052921.P10942325696102487285.a] [] {numerator := [1, -1], denominator := [1, -3, 2, -1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052921

/-! ## A052921.P6667050151307399164

`A000931(3*n+5)`
-/

namespace A052921.P6667050151307399164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (3 * n + 5)

end

end A052921.P6667050151307399164

namespace A052921

/-- `A000931(3*n+5)` -/
def P6667050151307399164.Spec : Prop :=
  ∀ n, P6667050151307399164.a n = A052921 n

end A052921

/-! ## A052921.P7624808073207738746

`∑[A034943(1+n)]`
-/

namespace A052921.P7624808073207738746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052921.P7624808073207738746

namespace A052921

/-- `∑[A034943(1+n)]` -/
def P7624808073207738746.Spec : Prop :=
  ∀ n, P7624808073207738746.a n = A052921 n

end A052921

/-! ## A052921.P17476573696935163795

`∑[A182097(3*n)]`
-/

namespace A052921.P17476573696935163795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052921.P17476573696935163795

namespace A052921

/-- `∑[A182097(3*n)]` -/
def P17476573696935163795.Spec : Prop :=
  ∀ n, P17476573696935163795.a n = A052921 n

end A052921

/-! ## A052921.P5286566994694019958

`A329244(n+1)-1`
-/

namespace A052921.P5286566994694019958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329244 (n + 1) - 1

end

end A052921.P5286566994694019958

namespace A052921

/-- `A329244(n+1)-1` -/
def P5286566994694019958.Spec : Prop :=
  ∀ n, P5286566994694019958.a n = A052921 n

end A052921

/-! ## A052921.P7355890387750215630

`A134816(3*n+1)`
-/

namespace A052921.P7355890387750215630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (3 * n + 1)

end

end A052921.P7355890387750215630

namespace A052921

/-- `A134816(3*n+1)` -/
def P7355890387750215630.Spec : Prop :=
  ∀ n, P7355890387750215630.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7355890387750215630.correct : P7355890387750215630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P7355890387750215630.a, A052921.P10942325696102487285.a] [A134816, A134816.P8825365697420007670.a]

end A052921

/-! ## A052921.P1529826745802494329

`A182097(3*n+2)`
-/

namespace A052921.P1529826745802494329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (3 * n + 2)

end

end A052921.P1529826745802494329

namespace A052921

/-- `A182097(3*n+2)` -/
def P1529826745802494329.Spec : Prop :=
  ∀ n, P1529826745802494329.a n = A052921 n

end A052921

/-! ## A052921.P10685132587681846397

`A133034(3*(n+3))`
-/

namespace A052921.P10685132587681846397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (3 * (n + 3))

end

end A052921.P10685132587681846397

namespace A052921

/-- `A133034(3*(n+3))` -/
def P10685132587681846397.Spec : Prop :=
  ∀ n, P10685132587681846397.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10685132587681846397.correct : P10685132587681846397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P10685132587681846397.a, A052921.P10942325696102487285.a] [A133034, A133034.P17997943347392917736.a]

end A052921

/-! ## A052921.P9311009598813570903

`A127682(6*n+3)`
-/

namespace A052921.P9311009598813570903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (6 * n + 3)

end

end A052921.P9311009598813570903

namespace A052921

/-- `A127682(6*n+3)` -/
def P9311009598813570903.Spec : Prop :=
  ∀ n, P9311009598813570903.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9311009598813570903.correct : P9311009598813570903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P9311009598813570903.a, A052921.P10942325696102487285.a] [A127682, A127682.P2283335698202892744.a]

end A052921

/-! ## A052921.P7002396938230896661

`A078027(3*n+7)`
-/

namespace A052921.P7002396938230896661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (3 * n + 7)

end

end A052921.P7002396938230896661

namespace A052921

/-- `A078027(3*n+7)` -/
def P7002396938230896661.Spec : Prop :=
  ∀ n, P7002396938230896661.a n = A052921 n

end A052921

/-! ## A052921.P11952745780422744427

`A135364(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A052921.P11952745780422744427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A135364 n + a (n - 2)

end

end A052921.P11952745780422744427

namespace A052921

/-- `A135364(n)+a(n-2)` -/
def P11952745780422744427.Spec : Prop :=
  ∀ n, P11952745780422744427.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11952745780422744427.correct : P11952745780422744427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P11952745780422744427.a, A052921.P10942325696102487285.a] [A135364, A135364.P15359680529372283036.a]

end A052921

/-! ## A052921.P15694985742867813394

`A181984(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052921.P15694985742867813394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A181984 (n - 1) + a (n - 1)

end

end A052921.P15694985742867813394

namespace A052921

/-- `A181984(n-1)+a(n-1)` -/
def P15694985742867813394.Spec : Prop :=
  ∀ n, P15694985742867813394.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15694985742867813394.correct : P15694985742867813394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P15694985742867813394.a, A052921.P10942325696102487285.a] [A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a]

end A052921

/-! ## A052921.P5818377412907485969

`A164001(A033627(n+1))`
-/

namespace A052921.P5818377412907485969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164001 (A033627 (n + 1)).toNat

end

end A052921.P5818377412907485969

namespace A052921

/-- `A164001(A033627(n+1))` -/
def P5818377412907485969.Spec : Prop :=
  ∀ n, P5818377412907485969.a n = A052921 n

end A052921

/-! ## A052921.P6578974103463015080

`A181984(n)-Δ[A034943(n)]`
-/

namespace A052921.P6578974103463015080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n - (f1 (n + 1) - f1 n)

end

end A052921.P6578974103463015080

namespace A052921

/-- `A181984(n)-Δ[A034943(n)]` -/
def P6578974103463015080.Spec : Prop :=
  ∀ n, P6578974103463015080.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6578974103463015080.correct : P6578974103463015080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P6578974103463015080.f1, A052921.P6578974103463015080.a, A052921.P10942325696102487285.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A052921

/-! ## A052921.P15170766126219780958

`A228361(A019442(n+2)-n)`
-/

namespace A052921.P15170766126219780958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (A019442 (n + 2) - (n : ℤ)).toNat

end

end A052921.P15170766126219780958

namespace A052921

/-- `A228361(A019442(n+2)-n)` -/
def P15170766126219780958.Spec : Prop :=
  ∀ n, P15170766126219780958.a n = A052921 n

end A052921

/-! ## A052921.P12609976860957868850

`record[A000931(record[A026741(n)]+n)]`
-/

namespace A052921.P12609976860957868850
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052921.P12609976860957868850

namespace A052921

/-- `record[A000931(record[A026741(n)]+n)]` -/
def P12609976860957868850.Spec : Prop :=
  ∀ n, P12609976860957868850.a n = A052921 n

end A052921

/-! ## A052921.P16267831793352379403

`A034943(n)+Δ[A034943(n+1)]`
-/

namespace A052921.P16267831793352379403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 n + (f1 (n + 1) - f1 n)

end

end A052921.P16267831793352379403

namespace A052921

/-- `A034943(n)+Δ[A034943(n+1)]` -/
def P16267831793352379403.Spec : Prop :=
  ∀ n, P16267831793352379403.a n = A052921 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16267831793352379403.correct : P16267831793352379403.Spec := by
  sequence_tactic Tactics.common_recurrence [A052921] [A052921.P16267831793352379403.f1, A052921.P16267831793352379403.a, A052921.P10942325696102487285.a] [A034943, A034943.P7979161656748620110.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, 2, -1], common := [1, -3, 2, -1], part := [1, -3, 2, -1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 2, -1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -3, 2, -1], [1], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -3, 2, -1], [1], 2, 0, [3, 1, 2, 3]]]}

end A052921

/-! ## A052921.P15574714364643640864

`Δ[Δ[A034943(n+1)]]`
-/

namespace A052921.P15574714364643640864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052921.P15574714364643640864

namespace A052921

/-- `Δ[Δ[A034943(n+1)]]` -/
def P15574714364643640864.Spec : Prop :=
  ∀ n, P15574714364643640864.a n = A052921 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15574714364643640864.correct : P15574714364643640864.Spec := by
  sequence_tactic Tactics.common_recurrence [A052921] [A052921.P15574714364643640864.f2, A052921.P15574714364643640864.f1, A052921.P15574714364643640864.a, A052921.P10942325696102487285.a] [A034943, A034943.P7979161656748620110.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, 2, -1], common := [1, -3, 2, -1], part := [1, -3, 2, -1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 2, -1], [1], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -3, 2, -1], [1], 2, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -3, 2, -1], [1], 3, 0, [3, 1, 2, 3]]]}

end A052921

/-! ## A052921.P11378003310308837861

`A137584(n)-a(n-1)` with `a(0)=1`
-/

namespace A052921.P11378003310308837861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137584 n - a (n - 1)

end

end A052921.P11378003310308837861

namespace A052921

/-- `A137584(n)-a(n-1)` -/
def P11378003310308837861.Spec : Prop :=
  ∀ n, P11378003310308837861.a n = A052921 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11378003310308837861.correct : P11378003310308837861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052921] [A052921.P11378003310308837861.a, A052921.P10942325696102487285.a] [A137584, A137584.P12189240112993728314.a]

end A052921

/-!
# A052922: Expansion of 1/(1 - 2*x^3 - x^4).

The programs for A052922, the canonical program `A052922.P1207256947885668468` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052922 has offset 0).

The definition of A052922 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x^3-x^4))` (program `A052922.P1207256947885668468`, by `A052922.P1207256947885668468.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052922.P11918559850778860115

`2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052922.P11918559850778860115
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  2 * a (n - 3) + a (n - 4)

end

end A052922.P11918559850778860115

namespace A052922

/-- `2*a(n-3)+a(n-4)` -/
def P11918559850778860115.Spec : Prop :=
  ∀ n, (P11918559850778860115.a n : ℤ) = A052922 n

/-- Found by the tactic `generating_function`. -/
theorem P11918559850778860115.correct : P11918559850778860115.Spec := by
  sequence_tactic Tactics.generating_function [A052922] [A052922.P11918559850778860115.a, A052922.P1207256947885668468.a] [] {numerator := [1], denominator := [1, 0, 0, -2, -1], expansion := "canonical", seeds := 4, shifts := [3, 4], features := []}

end A052922

/-! ## A052922.P1207256947885668468

`ogf(1/(1-2x^3-x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052922

/-- `ogf(1/(1-2x^3-x^4))` -/
def P1207256947885668468.Spec : Prop :=
  ∀ n, P1207256947885668468.a n = A052922 n

theorem P1207256947885668468.correct : P1207256947885668468.Spec := by
  intro n
  simp only [A052922]

end A052922

/-! ## A052922.P4022735837783330197

`a(n-3)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052922.P4022735837783330197
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  a (n - 3) + (a (n - 3) + a (n - 4))

end

end A052922.P4022735837783330197

namespace A052922

/-- `a(n-3)+a(n-3)+a(n-4)` -/
def P4022735837783330197.Spec : Prop :=
  ∀ n, (P4022735837783330197.a n : ℤ) = A052922 n

/-- Found by the tactic `generating_function`. -/
theorem P4022735837783330197.correct : P4022735837783330197.Spec := by
  sequence_tactic Tactics.generating_function [A052922] [A052922.P4022735837783330197.a, A052922.P1207256947885668468.a] [] {numerator := [1], denominator := [1, 0, 0, -2, -1], expansion := "canonical", seeds := 4, shifts := [3, 4], features := []}

end A052922

/-! ## A052922.P13004925563135465702

`3*a(n-3)-(a(n-3)-a(n-4))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A052922.P13004925563135465702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n a =>
  3 * a (n - 3) - (a (n - 3) - a (n - 4))

end

end A052922.P13004925563135465702

namespace A052922

/-- `3*a(n-3)-(a(n-3)-a(n-4))` -/
def P13004925563135465702.Spec : Prop :=
  ∀ n, P13004925563135465702.a n = A052922 n

/-- Found by the tactic `generating_function`. -/
theorem P13004925563135465702.correct : P13004925563135465702.Spec := by
  sequence_tactic Tactics.generating_function [A052922] [A052922.P13004925563135465702.a, A052922.P1207256947885668468.a] [] {numerator := [1], denominator := [1, 0, 0, -2, -1], expansion := "canonical", seeds := 4, shifts := [3, 4], features := []}

end A052922

/-! ## A052922.P13016384817662027289

`abs(A077908(A004906(n+1)))`
-/

namespace A052922.P13016384817662027289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A077908 (A004906 (n + 1)).toNat|

end

end A052922.P13016384817662027289

namespace A052922

/-- `abs(A077908(A004906(n+1)))` -/
def P13016384817662027289.Spec : Prop :=
  ∀ n, P13016384817662027289.a n = A052922 n

end A052922

/-!
# A052923: Expansion of (1-x)/(1 - x - 4*x^2).

The programs for A052923, the canonical program `A052923.P17748193723170042354` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052923 has offset 0).

The definition of A052923 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-4x^2))` (program `A052923.P17748193723170042354`, by `A052923.P17748193723170042354.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052923.P17748193723170042354

`ogf((1-x)/(1-x-4x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052923

/-- `ogf((1-x)/(1-x-4x^2))` -/
def P17748193723170042354.Spec : Prop :=
  ∀ n, P17748193723170042354.a n = A052923 n

theorem P17748193723170042354.correct : P17748193723170042354.Spec := by
  intro n
  simp only [A052923]

end A052923

/-! ## A052923.P4944630976340146928

`a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A052923.P4944630976340146928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) + 4 * a (n - 2)

end

end A052923.P4944630976340146928

namespace A052923

/-- `a(n-1)+4*a(n-2)` -/
def P4944630976340146928.Spec : Prop :=
  ∀ n, (P4944630976340146928.a n : ℤ) = A052923 n

/-- Found by the tactic `generating_function`. -/
theorem P4944630976340146928.correct : P4944630976340146928.Spec := by
  sequence_tactic Tactics.generating_function [A052923] [A052923.P4944630976340146928.a, A052923.P17748193723170042354.a] [] {numerator := [1, -1], denominator := [1, -1, -4], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052923

/-! ## A052923.P13264728647144476971

`Δ[a(n-1)+lcm(4, a(n-2))]` with `a(0)=0, a(1)=1`
-/

namespace A052923.P13264728647144476971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + Nat.lcm 4 (f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A052923.P13264728647144476971

namespace A052923

/-- `Δ[a(n-1)+lcm(4, a(n-2))]` -/
def P13264728647144476971.Spec : Prop :=
  ∀ n, P13264728647144476971.a n = A052923 n

end A052923

/-! ## A052923.P12418816634061833504

`a(n-1)+a(n-2)/(1/2)²` with `a(0)=1, a(1)=0`
-/

namespace A052923.P12418816634061833504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) + a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A052923.P12418816634061833504

namespace A052923

/-- `a(n-1)+a(n-2)/(1/2)²` -/
def P12418816634061833504.Spec : Prop :=
  ∀ n, P12418816634061833504.a n = (A052923 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12418816634061833504.correct : P12418816634061833504.Spec := by
  sequence_tactic Tactics.generating_function [A052923] [A052923.P12418816634061833504.a, A052923.P17748193723170042354.a] [] {numerator := [1, -1], denominator := [1, -1, -4], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052923

/-! ## A052923.P9921243855809051038

`4-(4*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=0`
-/

namespace A052923.P9921243855809051038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  4 - (4 * (1 - a (n - 2)) - a (n - 1))

end

end A052923.P9921243855809051038

namespace A052923

/-- `4-(4*(1-a(n-2))-a(n-1))` -/
def P9921243855809051038.Spec : Prop :=
  ∀ n, P9921243855809051038.a n = A052923 n

/-- Found by the tactic `generating_function`. -/
theorem P9921243855809051038.correct : P9921243855809051038.Spec := by
  sequence_tactic Tactics.generating_function [A052923] [A052923.P9921243855809051038.a, A052923.P17748193723170042354.a] [] {numerator := [1, -1], denominator := [1, -1, -4], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052923

/-! ## A052923.P6476307480236153840

`a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A052923.P6476307480236153840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + (a (n - 1) + a (n - 2))))

end

end A052923.P6476307480236153840

namespace A052923

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` -/
def P6476307480236153840.Spec : Prop :=
  ∀ n, (P6476307480236153840.a n : ℤ) = A052923 n

/-- Found by the tactic `generating_function`. -/
theorem P6476307480236153840.correct : P6476307480236153840.Spec := by
  sequence_tactic Tactics.generating_function [A052923] [A052923.P6476307480236153840.a, A052923.P17748193723170042354.a] [] {numerator := [1, -1], denominator := [1, -1, -4], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052923

/-! ## A052923.P13752668904770940775

`A159612(n)-a(n-1)` with `a(0)=1`
-/

namespace A052923.P13752668904770940775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A159612 n - a (n - 1)

end

end A052923.P13752668904770940775

namespace A052923

/-- `A159612(n)-a(n-1)` -/
def P13752668904770940775.Spec : Prop :=
  ∀ n, P13752668904770940775.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13752668904770940775.correct : P13752668904770940775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P13752668904770940775.a, A052923.P17748193723170042354.a] [A159612, A159612.P7866160520777280370.a]

end A052923

/-! ## A052923.P17164592115119442201

`4*(A006131(n)-a(n-1))/5` with `a(0)=1`
-/

namespace A052923.P17164592115119442201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * (((A006131 n : ℚ) - a (n - 1)) / 5)

end

end A052923.P17164592115119442201

namespace A052923

/-- `4*(A006131(n)-a(n-1))/5` -/
def P17164592115119442201.Spec : Prop :=
  ∀ n, P17164592115119442201.a n = (A052923 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17164592115119442201.correct : P17164592115119442201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P17164592115119442201.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a]

end A052923

/-! ## A052923.P11306923016354942832

`∑{#}[n, A026585(#)*A026585(n-#)]`
-/

namespace A052923.P11306923016354942832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A026585 k * A026585 (n - k)

end

end A052923.P11306923016354942832

namespace A052923

/-- `∑{#}[n, A026585(#)*A026585(n-#)]` -/
def P11306923016354942832.Spec : Prop :=
  ∀ n, P11306923016354942832.a n = A052923 n

end A052923

/-! ## A052923.P5259841864071802556

`Δ[Δ[A193649(n)/2]]`
-/

namespace A052923.P5259841864071802556
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193649 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052923.P5259841864071802556

namespace A052923

/-- `Δ[Δ[A193649(n)/2]]` -/
def P5259841864071802556.Spec : Prop :=
  ∀ n, P5259841864071802556.a n = (A052923 n : ℚ)

end A052923

/-! ## A052923.P10644395717747056167

`A072265(n)-A006131(n)`
-/

namespace A052923.P10644395717747056167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072265 n - A006131 n

end

end A052923.P10644395717747056167

namespace A052923

/-- `A072265(n)-A006131(n)` -/
def P10644395717747056167.Spec : Prop :=
  ∀ n, P10644395717747056167.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10644395717747056167.correct : P10644395717747056167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P10644395717747056167.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A072265, A072265.P9021610257129004148.a]

end A052923

/-! ## A052923.P10400289691994659020

`A102446(n)-A026597(n)`
-/

namespace A052923.P10400289691994659020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102446 n - A026597 n

end

end A052923.P10400289691994659020

namespace A052923

/-- `A102446(n)-A026597(n)` -/
def P10400289691994659020.Spec : Prop :=
  ∀ n, P10400289691994659020.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10400289691994659020.correct : P10400289691994659020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P10400289691994659020.a, A052923.P17748193723170042354.a] [A026597, A026597.P17476102495159940638.a, A102446, A102446.P4663528213397980581.a]

end A052923

/-! ## A052923.P10450705652612456390

`A183774(n)-A006131(n+1)`
-/

namespace A052923.P10450705652612456390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183774 n - A006131 (n + 1)

end

end A052923.P10450705652612456390

namespace A052923

/-- `A183774(n)-A006131(n+1)` -/
def P10450705652612456390.Spec : Prop :=
  ∀ n, P10450705652612456390.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10450705652612456390.correct : P10450705652612456390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P10450705652612456390.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A183774, A183774.P2978237285844373184.a]

end A052923

/-! ## A052923.P16051306894182913983

`2*A006131(n)-A026597(n)`
-/

namespace A052923.P16051306894182913983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006131 n - A026597 n

end

end A052923.P16051306894182913983

namespace A052923

/-- `2*A006131(n)-A026597(n)` -/
def P16051306894182913983.Spec : Prop :=
  ∀ n, P16051306894182913983.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16051306894182913983.correct : P16051306894182913983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P16051306894182913983.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A052923

/-! ## A052923.P2268640719462287736

`A072265(n)-A102446(n)/2`
-/

namespace A052923.P2268640719462287736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072265 n : ℚ) - (A102446 n : ℚ) / 2

end

end A052923.P2268640719462287736

namespace A052923

/-- `A072265(n)-A102446(n)/2` -/
def P2268640719462287736.Spec : Prop :=
  ∀ n, P2268640719462287736.a n = (A052923 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2268640719462287736.correct : P2268640719462287736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P2268640719462287736.a, A052923.P17748193723170042354.a] [A072265, A072265.P9021610257129004148.a, A102446, A102446.P4663528213397980581.a]

end A052923

/-! ## A052923.P16683194681400558876

`A006131(n)+A026597(n)-A026581(n)`
-/

namespace A052923.P16683194681400558876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006131 n + (A026597 n - A026581 n)

end

end A052923.P16683194681400558876

namespace A052923

/-- `A006131(n)+A026597(n)-A026581(n)` -/
def P16683194681400558876.Spec : Prop :=
  ∀ n, P16683194681400558876.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16683194681400558876.correct : P16683194681400558876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P16683194681400558876.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A026581, A026581.P1232774146462448162.a, A026597, A026597.P17476102495159940638.a]

end A052923

/-! ## A052923.P7997929456226538720

`A026597(n)+A026597(n)-A159612(n+1)`
-/

namespace A052923.P7997929456226538720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n + (A026597 n - A159612 (n + 1))

end

end A052923.P7997929456226538720

namespace A052923

/-- `A026597(n)+A026597(n)-A159612(n+1)` -/
def P7997929456226538720.Spec : Prop :=
  ∀ n, P7997929456226538720.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7997929456226538720.correct : P7997929456226538720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P7997929456226538720.a, A052923.P17748193723170042354.a] [A026597, A026597.P17476102495159940638.a, A159612, A159612.P7866160520777280370.a]

end A052923

/-! ## A052923.P15635150443509324962

`A159612(n+1)+A006131(n)-A006131(n+1)`
-/

namespace A052923.P15635150443509324962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159612 (n + 1) + A006131 n - A006131 (n + 1)

end

end A052923.P15635150443509324962

namespace A052923

/-- `A159612(n+1)+A006131(n)-A006131(n+1)` -/
def P15635150443509324962.Spec : Prop :=
  ∀ n, P15635150443509324962.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15635150443509324962.correct : P15635150443509324962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P15635150443509324962.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A159612, A159612.P7866160520777280370.a]

end A052923

/-! ## A052923.P12406193548948743005

`Δ[A026597(n)-A006131(n)]`
-/

namespace A052923.P12406193548948743005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n - A006131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052923.P12406193548948743005

namespace A052923

/-- `Δ[A026597(n)-A006131(n)]` -/
def P12406193548948743005.Spec : Prop :=
  ∀ n, P12406193548948743005.a n = A052923 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12406193548948743005.correct : P12406193548948743005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P12406193548948743005.f1, A052923.P12406193548948743005.a, A052923.P17748193723170042354.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A052923

/-! ## A052923.P10056855459666327005

`A102446(n)-Δ[A026581(n)/2]`
-/

namespace A052923.P10056855459666327005
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026581 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102446 n : ℚ) - (f1 (n + 1) - f1 n)

end

end A052923.P10056855459666327005

namespace A052923

/-- `A102446(n)-Δ[A026581(n)/2]` -/
def P10056855459666327005.Spec : Prop :=
  ∀ n, P10056855459666327005.a n = (A052923 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10056855459666327005.correct : P10056855459666327005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052923] [A052923.P10056855459666327005.f1, A052923.P10056855459666327005.a, A052923.P17748193723170042354.a] [A026581, A026581.P1232774146462448162.a, A102446, A102446.P4663528213397980581.a]

end A052923

/-!
# A052924: Expansion of g.f.: (1-x)/(1 - 3*x - x^2).

The programs for A052924, the canonical program `A052924.P13041191417540024851` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052924 has offset 0).

The definition of A052924 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x-x^2))` (program `A052924.P13041191417540024851`, by `A052924.P13041191417540024851.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052924.P13041191417540024851

`ogf((1-x)/(1-3x-x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052924

/-- `ogf((1-x)/(1-3x-x^2))` -/
def P13041191417540024851.Spec : Prop :=
  ∀ n, P13041191417540024851.a n = A052924 n

theorem P13041191417540024851.correct : P13041191417540024851.Spec := by
  intro n
  simp only [A052924]

end A052924

/-! ## A052924.P13514510681928437905

`3*a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A052924.P13514510681928437905
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 * a (n - 1) + a (n - 2)

end

end A052924.P13514510681928437905

namespace A052924

/-- `3*a(n-1)+a(n-2)` -/
def P13514510681928437905.Spec : Prop :=
  ∀ n, (P13514510681928437905.a n : ℤ) = A052924 n

/-- Found by the tactic `generating_function`. -/
theorem P13514510681928437905.correct : P13514510681928437905.Spec := by
  sequence_tactic Tactics.generating_function [A052924] [A052924.P13514510681928437905.a, A052924.P13041191417540024851.a] [] {numerator := [1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052924

/-! ## A052924.P4777964079782569535

`A006190(n+1)-A006190(n)`
-/

namespace A052924.P4777964079782569535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 (n + 1) - A006190 n

end

end A052924.P4777964079782569535

namespace A052924

/-- `A006190(n+1)-A006190(n)` -/
def P4777964079782569535.Spec : Prop :=
  ∀ n, P4777964079782569535.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4777964079782569535.correct : P4777964079782569535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P4777964079782569535.a, A052924.P13041191417540024851.a] [A006190, A006190.P12879276129277905653.a]

end A052924

/-! ## A052924.P12893421537495326294

`lcm(3, a(n-1))+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A052924.P12893421537495326294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 3 (a (n - 1)) + a (n - 2)

end

end A052924.P12893421537495326294

namespace A052924

/-- `lcm(3, a(n-1))+a(n-2)` -/
def P12893421537495326294.Spec : Prop :=
  ∀ n, (P12893421537495326294.a n : ℤ) = A052924 n

end A052924

/-! ## A052924.P8172378406637934489

`3*a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A052924.P8172378406637934489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 * a (n - 1) - (-a (n - 2))

end

end A052924.P8172378406637934489

namespace A052924

/-- `3*a(n-1)-floor(-a(n-2))` -/
def P8172378406637934489.Spec : Prop :=
  ∀ n, P8172378406637934489.a n = A052924 n

/-- Found by the tactic `generating_function`. -/
theorem P8172378406637934489.correct : P8172378406637934489.Spec := by
  sequence_tactic Tactics.generating_function [A052924] [A052924.P8172378406637934489.a, A052924.P13041191417540024851.a] [] {numerator := [1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052924

/-! ## A052924.P3664353676164645689

`a(n-2)+a(n-1)/cot(atan(3))` with `a(0)=1, a(1)=2`
-/

namespace A052924.P3664353676164645689
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) / Real.cot (Real.arctan (3 : ℝ))

end

end A052924.P3664353676164645689

namespace A052924

/-- `a(n-2)+a(n-1)/cot(atan(3))` -/
def P3664353676164645689.Spec : Prop :=
  ∀ n, P3664353676164645689.a n = (A052924 n : ℝ)

end A052924

/-! ## A052924.P5393063932253751108

`a(n-2)+a(n-1)/sqrt(1/9)` with `a(0)=1, a(1)=2`
-/

namespace A052924.P5393063932253751108
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

end

end A052924.P5393063932253751108

namespace A052924

/-- `a(n-2)+a(n-1)/sqrt(1/9)` -/
def P5393063932253751108.Spec : Prop :=
  ∀ n, P5393063932253751108.a n = (A052924 n : ℝ)

/-- Found by the tactic `generating_function`. -/
theorem P5393063932253751108.correct : P5393063932253751108.Spec := by
  sequence_tactic Tactics.generating_function [A052924] [A052924.P5393063932253751108.a, A052924.P13041191417540024851.a] [] {numerator := [1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := ["sqrt"]}

end A052924

/-! ## A052924.P7715447417169594158

`3-(3*(1-a(n-1))-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A052924.P7715447417169594158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 - (3 * (1 - a (n - 1)) - a (n - 2))

end

end A052924.P7715447417169594158

namespace A052924

/-- `3-(3*(1-a(n-1))-a(n-2))` -/
def P7715447417169594158.Spec : Prop :=
  ∀ n, P7715447417169594158.a n = A052924 n

/-- Found by the tactic `generating_function`. -/
theorem P7715447417169594158.correct : P7715447417169594158.Spec := by
  sequence_tactic Tactics.generating_function [A052924] [A052924.P7715447417169594158.a, A052924.P13041191417540024851.a] [] {numerator := [1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052924

/-! ## A052924.P16394194893452200940

`a(n-1)+a(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A052924.P16394194893452200940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + a (n - 2)))

end

end A052924.P16394194893452200940

namespace A052924

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-2)` -/
def P16394194893452200940.Spec : Prop :=
  ∀ n, (P16394194893452200940.a n : ℤ) = A052924 n

/-- Found by the tactic `generating_function`. -/
theorem P16394194893452200940.correct : P16394194893452200940.Spec := by
  sequence_tactic Tactics.generating_function [A052924] [A052924.P16394194893452200940.a, A052924.P13041191417540024851.a] [] {numerator := [1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052924

/-! ## A052924.P17188558551858011805

`A249579(4*n+2)`
-/

namespace A052924.P17188558551858011805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249579 (4 * n + 2)

end

end A052924.P17188558551858011805

namespace A052924

/-- `A249579(4*n+2)` -/
def P17188558551858011805.Spec : Prop :=
  ∀ n, P17188558551858011805.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17188558551858011805.correct : P17188558551858011805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P17188558551858011805.a, A052924.P13041191417540024851.a] [A249579, A249579.P2943114171069243972.a]

end A052924

/-! ## A052924.P1376011430919712348

`∑{#}[n, C(n, #)*A006130(#)]`
-/

namespace A052924.P1376011430919712348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A006130 k

end

end A052924.P1376011430919712348

namespace A052924

/-- `∑{#}[n, C(n, #)*A006130(#)]` -/
def P1376011430919712348.Spec : Prop :=
  ∀ n, P1376011430919712348.a n = A052924 n

end A052924

/-! ## A052924.P9437657640362671878

`A108300(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052924.P9437657640362671878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A108300 (n - 1) + a (n - 1)

end

end A052924.P9437657640362671878

namespace A052924

/-- `A108300(n-1)+a(n-1)` -/
def P9437657640362671878.Spec : Prop :=
  ∀ n, P9437657640362671878.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9437657640362671878.correct : P9437657640362671878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P9437657640362671878.a, A052924.P13041191417540024851.a] [A108300, A108300.P1521954395106743104.a]

end A052924

/-! ## A052924.P14861631957745678237

`∑[∑[A107856(2*n+1)]]-n`
-/

namespace A052924.P14861631957745678237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107856 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A052924.P14861631957745678237

namespace A052924

/-- `∑[∑[A107856(2*n+1)]]-n` -/
def P14861631957745678237.Spec : Prop :=
  ∀ n, P14861631957745678237.a n = A052924 n

end A052924

/-! ## A052924.P16958297663414830228

`record[Δ[A249579(2*n*and(1, n))]]`
-/

namespace A052924.P16958297663414830228
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249579 (2 * n * Nat.land 1 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052924.P16958297663414830228

namespace A052924

/-- `record[Δ[A249579(2*n*and(1, n))]]` -/
def P16958297663414830228.Spec : Prop :=
  ∀ n, P16958297663414830228.a n = A052924 n

end A052924

/-! ## A052924.P7021722917913885471

`A006189(n)+A006189(n)-A010892(n+1)`
-/

namespace A052924.P7021722917913885471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006189 n + (A006189 n - A010892 (n + 1))

end

end A052924.P7021722917913885471

namespace A052924

/-- `A006189(n)+A006189(n)-A010892(n+1)` -/
def P7021722917913885471.Spec : Prop :=
  ∀ n, P7021722917913885471.a n = A052924 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7021722917913885471.correct : P7021722917913885471.Spec := by
  sequence_tactic Tactics.common_recurrence [A052924] [A052924.P7021722917913885471.a, A052924.P13041191417540024851.a] [A006189, A006189.P1038175083591752185.a, A010892, A010892.P4802983290749115514.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -3, -1], common := [1, -7, 14, -7, 2, 5, 1], part := [1, -7, 14, -7, 2, 5, 1], cofactor := [1, -4, 3, -2, -1], base := 6, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -4, 3, -2, -1], [1, -3, -1], 0, 0, [4, 1, 2, 3, 4]], [[1], [1, -1, 1], [1, -6, 7, 6, 1], 1, 0, []]]}

end A052924

/-! ## A052924.P9743832358117790959

`Δ[A006190(n)]`
-/

namespace A052924.P9743832358117790959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052924.P9743832358117790959

namespace A052924

/-- `Δ[A006190(n)]` -/
def P9743832358117790959.Spec : Prop :=
  ∀ n, P9743832358117790959.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9743832358117790959.correct : P9743832358117790959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P9743832358117790959.f1, A052924.P9743832358117790959.a, A052924.P13041191417540024851.a] [A006190, A006190.P12879276129277905653.a]

end A052924

/-! ## A052924.P14759868308952394889

`Δ[A305889(2*n)]`
-/

namespace A052924.P14759868308952394889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305889 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052924.P14759868308952394889

namespace A052924

/-- `Δ[A305889(2*n)]` -/
def P14759868308952394889.Spec : Prop :=
  ∀ n, P14759868308952394889.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14759868308952394889.correct : P14759868308952394889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P14759868308952394889.f1, A052924.P14759868308952394889.a, A052924.P13041191417540024851.a] [A305889, A305889.P11568633504903886497.a]

end A052924

/-! ## A052924.P4847508864796306810

`Δ[A249579(4*n)]`
-/

namespace A052924.P4847508864796306810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249579 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052924.P4847508864796306810

namespace A052924

/-- `Δ[A249579(4*n)]` -/
def P4847508864796306810.Spec : Prop :=
  ∀ n, P4847508864796306810.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4847508864796306810.correct : P4847508864796306810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P4847508864796306810.f1, A052924.P4847508864796306810.a, A052924.P13041191417540024851.a] [A249579, A249579.P2943114171069243972.a]

end A052924

/-! ## A052924.P4196310378106512411

`Δ[A107855(2*(n+2))]`
-/

namespace A052924.P4196310378106512411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107855 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052924.P4196310378106512411

namespace A052924

/-- `Δ[A107855(2*(n+2))]` -/
def P4196310378106512411.Spec : Prop :=
  ∀ n, P4196310378106512411.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4196310378106512411.correct : P4196310378106512411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P4196310378106512411.f1, A052924.P4196310378106512411.a, A052924.P13041191417540024851.a] [A107855, A107855.P6549640749575912023.a]

end A052924

/-! ## A052924.P5924366337862965968

`A052906(n)-a(n-1)` with `a(0)=1`
-/

namespace A052924.P5924366337862965968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052906 n - a (n - 1)

end

end A052924.P5924366337862965968

namespace A052924

/-- `A052906(n)-a(n-1)` -/
def P5924366337862965968.Spec : Prop :=
  ∀ n, P5924366337862965968.a n = A052924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5924366337862965968.correct : P5924366337862965968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052924] [A052924.P5924366337862965968.a, A052924.P13041191417540024851.a] [A052906, A052906.P6195429938666532701.a]

end A052924

/-!
# A052925: Expansion of (2-6*x+4*x^2-x^3)/((1-x)*(1-3*x+x^2)).

The programs for A052925, the canonical program `A052925.P8931762087011760224` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052925 has offset 0).

The definition of A052925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-6x+4x^2-x^3)/(1-4x+4x^2-x^3))` (program `A052925.P8931762087011760224`, by `A052925.P8931762087011760224.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052925.P8931762087011760224

`ogf((2-6x+4x^2-x^3)/(1-4x+4x^2-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052925

/-- `ogf((2-6x+4x^2-x^3)/(1-4x+4x^2-x^3))` -/
def P8931762087011760224.Spec : Prop :=
  ∀ n, P8931762087011760224.a n = A052925 n

theorem P8931762087011760224.correct : P8931762087011760224.Spec := by
  intro n
  simp only [A052925]

end A052925

/-! ## A052925.P9217888864988584363

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=2, a(1)=2, a(2)=4, a(3)=9`
-/

namespace A052925.P9217888864988584363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 4, 9] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) + a (n - 3)

end

end A052925.P9217888864988584363

namespace A052925

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P9217888864988584363.Spec : Prop :=
  ∀ n, P9217888864988584363.a n = A052925 n

/-- Found by the tactic `generating_function`. -/
theorem P9217888864988584363.correct : P9217888864988584363.Spec := by
  sequence_tactic Tactics.generating_function [A052925] [A052925.P9217888864988584363.a, A052925.P8931762087011760224.a] [] {numerator := [2, -6, 4, -1], denominator := [1, -4, 4, -1], expansion := "canonical", seeds := 4, shifts := [1, 2, 3], features := []}

end A052925

/-! ## A052925.P2091719403443635123

`∑[ogf((2-6x+4x^2-x^3)/(1-3x+x^2))]`
-/

namespace A052925.P2091719403443635123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -6, 4, -1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052925.P2091719403443635123

namespace A052925

/-- `∑[ogf((2-6x+4x^2-x^3)/(1-3x+x^2))]` -/
def P2091719403443635123.Spec : Prop :=
  ∀ n, P2091719403443635123.a n = A052925 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2091719403443635123.correct : P2091719403443635123.Spec := by
  sequence_tactic Tactics.common_recurrence [A052925] [A052925.P2091719403443635123.f1, A052925.P2091719403443635123.a, A052925.P8931762087011760224.a] [] {expansion := "canonical", numerator := [2, -6, 4, -1], denominator := [1, -4, 4, -1], common := [1, -4, 4, -1], part := [1, -3, 1], cofactor := [1], base := 4, partial_sum := 1, terms := [[[2, -6, 4, -1], [1, -3, 1], [1], 0, 0, []]]}

end A052925

/-! ## A052925.P4145620604378217241

`floor(ϕ²*a(n-1))-1` with `a(0)=2, a(1)=2`
-/

namespace A052925.P4145620604378217241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋ - 1

end

end A052925.P4145620604378217241

namespace A052925

/-- `floor(ϕ²*a(n-1))-1` -/
def P4145620604378217241.Spec : Prop :=
  ∀ n, P4145620604378217241.a n = A052925 n

end A052925

/-! ## A052925.P2220572916187615130

`floor(ϕ*floor(ϕ*a(n-1)))` with `a(0)=2, a(1)=2`
-/

namespace A052925.P2220572916187615130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  ⌊Real.goldenRatio * (⌊Real.goldenRatio * (a (n - 1) : ℝ)⌋ : ℝ)⌋

end

end A052925.P2220572916187615130

namespace A052925

/-- `floor(ϕ*floor(ϕ*a(n-1)))` -/
def P2220572916187615130.Spec : Prop :=
  ∀ n, P2220572916187615130.a n = A052925 n

end A052925

/-! ## A052925.P923056293155165102

`∑[3*a(n-1)-a(n-2)]` with `a(0)=2, a(1)=0, a(2)=2, a(3)=5`
-/

namespace A052925.P923056293155165102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 2, 5] fun n f1 =>
  3 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052925.P923056293155165102

namespace A052925

/-- `∑[3*a(n-1)-a(n-2)]` -/
def P923056293155165102.Spec : Prop :=
  ∀ n, P923056293155165102.a n = A052925 n

/-- Found by the tactic `keepers_merged`. -/
theorem P923056293155165102.correct : P923056293155165102.Spec := by
  sequence_tactic Tactics.keepers_merged [A052925] [A052925.P923056293155165102.f1, A052925.P923056293155165102.a, A052925.P8931762087011760224.a] []

end A052925

/-! ## A052925.P5171912106500083351

`A088305(n)+1`
-/

namespace A052925.P5171912106500083351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n + 1

end

end A052925.P5171912106500083351

namespace A052925

/-- `A088305(n)+1` -/
def P5171912106500083351.Spec : Prop :=
  ∀ n, P5171912106500083351.a n = A052925 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5171912106500083351.correct : P5171912106500083351.Spec := by
  sequence_tactic Tactics.common_recurrence [A052925] [A052925.P5171912106500083351.a, A052925.P8931762087011760224.a] [A088305, A088305.P15158109030213123408.a] {expansion := "canonical", numerator := [2, -6, 4, -1], denominator := [1, -4, 4, -1], common := [1, -4, 4, -1], part := [1, -4, 4, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 1], [1, -1], 0, 0, [3, 1, 2]]]}

end A052925

/-! ## A052925.P15863053287136493833

`A324969(Δ[n²])+1`
-/

namespace A052925.P15863053287136493833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A052925.P15863053287136493833

namespace A052925

/-- `A324969(Δ[n²])+1` -/
def P15863053287136493833.Spec : Prop :=
  ∀ n, P15863053287136493833.a n = A052925 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15863053287136493833.correct : P15863053287136493833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052925] [A052925.P15863053287136493833.f1, A052925.P15863053287136493833.a, A052925.P8931762087011760224.a] [A324969, A324969.P8796886275033153302.a]

end A052925

/-! ## A052925.P1929723513500462716

`A000045(2*n)+ceil(acot(n))`
-/

namespace A052925.P1929723513500462716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) + ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A052925.P1929723513500462716

namespace A052925

/-- `A000045(2*n)+ceil(acot(n))` -/
def P1929723513500462716.Spec : Prop :=
  ∀ n, P1929723513500462716.a n = A052925 n

end A052925

/-! ## A052925.P15827433204969529504

`A001519(n)+a(n-1)` with `a(0)=2, a(1)=2`
-/

namespace A052925.P15827433204969529504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A001519 n + a (n - 1)

end

end A052925.P15827433204969529504

namespace A052925

/-- `A001519(n)+a(n-1)` -/
def P15827433204969529504.Spec : Prop :=
  ∀ n, P15827433204969529504.a n = A052925 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15827433204969529504.correct : P15827433204969529504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052925] [A052925.P15827433204969529504.a, A052925.P8931762087011760224.a] [A001519, A001519.P3024448327137573148.a]

end A052925

/-! ## A052925.P7817814906593042689

`A000045(comp[record[xor(1, n+1)]])+1`
-/

namespace A052925.P7817814906593042689
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + 1

end

end A052925.P7817814906593042689

namespace A052925

/-- `A000045(comp[record[xor(1, n+1)]])+1` -/
def P7817814906593042689.Spec : Prop :=
  ∀ n, P7817814906593042689.a n = A052925 n

end A052925

/-! ## A052925.P3159467891928337561

`A000045(floor(acot(n))+2*n)+1`
-/

namespace A052925.P3159467891928337561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (⌊SequenceMachineLib.acot (n : ℝ)⌋ + (2 * n : ℤ)).toNat + 1

end

end A052925.P3159467891928337561

namespace A052925

/-- `A000045(floor(acot(n))+2*n)+1` -/
def P3159467891928337561.Spec : Prop :=
  ∀ n, P3159467891928337561.a n = A052925 n

end A052925

/-! ## A052925.P1360530285993092090

`A000045(floor(3/acot(n))-n)+1`
-/

namespace A052925.P1360530285993092090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ - (n : ℤ)).toNat + 1

end

end A052925.P1360530285993092090

namespace A052925

/-- `A000045(floor(3/acot(n))-n)+1` -/
def P1360530285993092090.Spec : Prop :=
  ∀ n, P1360530285993092090.a n = A052925 n

end A052925

/-! ## A052925.P13787074063258703193

`A000045(floor(acot(n)+n)+n)+1`
-/

namespace A052925.P13787074063258703193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋ + (n : ℤ)).toNat + 1

end

end A052925.P13787074063258703193

namespace A052925

/-- `A000045(floor(acot(n)+n)+n)+1` -/
def P13787074063258703193.Spec : Prop :=
  ∀ n, P13787074063258703193.a n = A052925 n

end A052925

/-! ## A052925.P6672424545023103149

`2+∑{#}[2*(n-1), A000045(#)]`
-/

namespace A052925.P6672424545023103149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ∑ k ∈ Finset.range (f1 n + 1).toNat, A000045 k

end

end A052925.P6672424545023103149

namespace A052925

/-- `2+∑{#}[2*(n-1), A000045(#)]` -/
def P6672424545023103149.Spec : Prop :=
  ∀ n, P6672424545023103149.a n = A052925 n

end A052925

/-! ## A052925.P18173589399370913930

`A000045(abs(1-2*n)+1)+1`
-/

namespace A052925.P18173589399370913930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (|1 - (2 * n : ℤ)| + 1).toNat + 1

end

end A052925.P18173589399370913930

namespace A052925

/-- `A000045(abs(1-2*n)+1)+1` -/
def P18173589399370913930.Spec : Prop :=
  ∀ n, P18173589399370913930.a n = A052925 n

end A052925

/-! ## A052925.P16936082582225926110

`record[A000045(n%4+n)]+ceil(acot(n))`
-/

namespace A052925.P16936082582225926110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + ⌈SequenceMachineLib.acot (n : ℝ)⌉

end

end A052925.P16936082582225926110

namespace A052925

/-- `record[A000045(n%4+n)]+ceil(acot(n))` -/
def P16936082582225926110.Spec : Prop :=
  ∀ n, P16936082582225926110.a n = A052925 n

end A052925

/-! ## A052925.P4437230171015041018

`floor(A000045(2*n-1)+a(n-1))` with `a(0)=2, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A052925.P4437230171015041018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A000045 (2 * n - 1) + a (n - 1)

end

end A052925.P4437230171015041018

namespace A052925

/-- `floor(A000045(2*n-1)+a(n-1))` -/
def P4437230171015041018.Spec : Prop :=
  ∀ n, P4437230171015041018.a n = A052925 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4437230171015041018.correct : P4437230171015041018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052925] [A052925.P4437230171015041018.a, A052925.P8931762087011760224.a] [A000045, A000045.P1633355882836688186.a]

end A052925

/-! ## A052925.P737313156693366617

`A001611(A004277(n))`
-/

namespace A052925.P737313156693366617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (A004277 n).toNat

end

end A052925.P737313156693366617

namespace A052925

/-- `A001611(A004277(n))` -/
def P737313156693366617.Spec : Prop :=
  ∀ n, P737313156693366617.a n = A052925 n

end A052925

/-! ## A052925.P4408521717178328236

`A055588(A028310(n))`
-/

namespace A052925.P4408521717178328236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055588 (A028310 n).toNat

end

end A052925.P4408521717178328236

namespace A052925

/-- `A055588(A028310(n))` -/
def P4408521717178328236.Spec : Prop :=
  ∀ n, P4408521717178328236.a n = A052925 n

end A052925

/-!
# A052926: Expansion of (1-3*x)/(1 - 4*x - x^2 + 3*x^3).

The programs for A052926, the canonical program `A052926.P3699865642264180977` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052926 has offset 0).

The definition of A052926 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x)/(1-4x-x^2+3x^3))` (program `A052926.P3699865642264180977`, by `A052926.P3699865642264180977.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052926.P3699865642264180977

`ogf((1-3x)/(1-4x-x^2+3x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052926

/-- `ogf((1-3x)/(1-4x-x^2+3x^3))` -/
def P3699865642264180977.Spec : Prop :=
  ∀ n, P3699865642264180977.a n = A052926 n

theorem P3699865642264180977.correct : P3699865642264180977.Spec := by
  intro n
  simp only [A052926]

end A052926

/-! ## A052926.P8884554943480765586

`4*a(n-1)+a(n-2)-3*a(n-3)` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A052926.P8884554943480765586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5] fun n a =>
  4 * a (n - 1) + a (n - 2) - 3 * a (n - 3)

end

end A052926.P8884554943480765586

namespace A052926

/-- `4*a(n-1)+a(n-2)-3*a(n-3)` -/
def P8884554943480765586.Spec : Prop :=
  ∀ n, P8884554943480765586.a n = A052926 n

/-- Found by the tactic `generating_function`. -/
theorem P8884554943480765586.correct : P8884554943480765586.Spec := by
  sequence_tactic Tactics.generating_function [A052926] [A052926.P8884554943480765586.a, A052926.P3699865642264180977.a] [] {numerator := [1, -3], denominator := [1, -4, -1, 3], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052926

/-! ## A052926.P10520697053686907623

`A034887(A322981(n+1)+A020522(n))`
-/

namespace A052926.P10520697053686907623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 (A322981 (n + 1) + A020522 n).toNat

end

end A052926.P10520697053686907623

namespace A052926

/-- `A034887(A322981(n+1)+A020522(n))` -/
def P10520697053686907623.Spec : Prop :=
  ∀ n, P10520697053686907623.a n = A052926 n

end A052926

/-!
# A052927: Expansion of 1/(1-4*x-x^3).

The programs for A052927, the canonical program `A052927.P15121372790637152946` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052927 has offset 0).

The definition of A052927 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x-x^3))` (program `A052927.P15121372790637152946`, by `A052927.P15121372790637152946.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052927.P15121372790637152946

`ogf(1/(1-4x-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052927

/-- `ogf(1/(1-4x-x^3))` -/
def P15121372790637152946.Spec : Prop :=
  ∀ n, P15121372790637152946.a n = A052927 n

theorem P15121372790637152946.correct : P15121372790637152946.Spec := by
  intro n
  simp only [A052927]

end A052927

/-! ## A052927.P1128954372079481710

`4*a(n-1)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=16`
-/

namespace A052927.P1128954372079481710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 16] fun n a =>
  4 * a (n - 1) + a (n - 3)

end

end A052927.P1128954372079481710

namespace A052927

/-- `4*a(n-1)+a(n-3)` -/
def P1128954372079481710.Spec : Prop :=
  ∀ n, (P1128954372079481710.a n : ℤ) = A052927 n

/-- Found by the tactic `generating_function`. -/
theorem P1128954372079481710.correct : P1128954372079481710.Spec := by
  sequence_tactic Tactics.generating_function [A052927] [A052927.P1128954372079481710.a, A052927.P15121372790637152946.a] [] {numerator := [1], denominator := [1, -4, 0, -1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052927

/-! ## A052927.P11032525260386464413

`∑{#}[floor(n/3), C(n-2*#, #)*4^(n-3*#)]`
-/

namespace A052927.P11032525260386464413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (2 * k : ℤ)).toNat k : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (3 * k : ℤ) : ℤ)

end

end A052927.P11032525260386464413

namespace A052927

/-- `∑{#}[floor(n/3), C(n-2*#, #)*4^(n-3*#)]` -/
def P11032525260386464413.Spec : Prop :=
  ∀ n, P11032525260386464413.a n = (A052927 n : ℚ)

end A052927

/-! ## A052927.P6743581738983558443

`Δ[a(n-3)-(3-4*a(n-1))]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052927.P6743581738983558443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  f1 (n - 3) - (3 - 4 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052927.P6743581738983558443

namespace A052927

/-- `Δ[a(n-3)-(3-4*a(n-1))]` -/
def P6743581738983558443.Spec : Prop :=
  ∀ n, P6743581738983558443.a n = A052927 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6743581738983558443.correct : P6743581738983558443.Spec := by
  sequence_tactic Tactics.keepers_merged [A052927] [A052927.P6743581738983558443.f1, A052927.P6743581738983558443.a, A052927.P15121372790637152946.a] []

end A052927

/-! ## A052927.P14753520741142917854

`A117716(∑[n+2]+4)`
-/

namespace A052927.P14753520741142917854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117716 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A052927.P14753520741142917854

namespace A052927

/-- `A117716(∑[n+2]+4)` -/
def P14753520741142917854.Spec : Prop :=
  ∀ n, P14753520741142917854.a n = A052927 n

end A052927

/-!
# A052928: The even numbers repeated.

The programs for A052928, the canonical program `A052928.P15665125645728880594` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052928 has offset 0).

The definition of A052928 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A052928.anchor (n : ℕ) : A052928 n = ((2 * (n / 2) : ℕ) : ℤ)` in `Proof.A052.A052928`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052928.P2051964584089913203

`n-n%2`
-/

namespace A052928.P2051964584089913203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n % 2 : ℕ) : ℤ)

end

end A052928.P2051964584089913203

namespace A052928

/-- `n-n%2` -/
def P2051964584089913203.Spec : Prop :=
  ∀ n, P2051964584089913203.a n = A052928 n

/-- Found by the tactic `floor_residues`. -/
theorem P2051964584089913203.correct : P2051964584089913203.Spec := by
  sequence_tactic Tactics.floor_residues [A052928] [A052928.P2051964584089913203.a, A052928.P15665125645728880594.a] []

end A052928

/-! ## A052928.P15665125645728880594

`2*floor(n/2)`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052928

/-- `2*floor(n/2)` -/
def P15665125645728880594.Spec : Prop :=
  ∀ n, P15665125645728880594.a n = A052928 n

theorem P15665125645728880594.correct : P15665125645728880594.Spec := by
  intro n
  simp only [A052928]

end A052928

/-! ## A052928.P2869565824307814803

`ogf(2x^2/(1-x-x^2+x^3))`
-/

namespace A052928.P2869565824307814803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2] [1, -1, -1, 1] n

end

end A052928.P2869565824307814803

namespace A052928

/-- `ogf(2x^2/(1-x-x^2+x^3))` -/
def P2869565824307814803.Spec : Prop :=
  ∀ n, P2869565824307814803.a n = A052928 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P2869565824307814803.correct : P2869565824307814803.Spec := by
  sequence_tactic Tactics.generating_function_floor [A052928] [A052928.P2869565824307814803.a, A052928.P15665125645728880594.a] [] {numerator := [0, 0, 2], denominator := [1, -1, -1, 1], expansion := "program", features := [], period := 2}

end A052928

/-! ## A052928.P16553603039432941890

`a(n-1)+a(n-a(n-1))` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A052928.P16553603039432941890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) + a (n - a (n - 1))

end

end A052928.P16553603039432941890

namespace A052928

/-- `a(n-1)+a(n-a(n-1))` -/
def P16553603039432941890.Spec : Prop :=
  ∀ n, (P16553603039432941890.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P11642883870462909234

`A109613(n)-1`
-/

namespace A052928.P11642883870462909234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n - 1

end

end A052928.P11642883870462909234

namespace A052928

/-- `A109613(n)-1` -/
def P11642883870462909234.Spec : Prop :=
  ∀ n, P11642883870462909234.a n = A052928 n

/-- Found by the tactic `unfold_references`. -/
theorem P11642883870462909234.correct : P11642883870462909234.Spec := by
  sequence_tactic Tactics.unfold_references [A052928] [A052928.P11642883870462909234.a, A052928.P15665125645728880594.a] [A109613, A109613.P11033607296544520888.a] {features := []}

end A052928

/-! ## A052928.P7746718193887578980

`A005843(A004526(n))`
-/

namespace A052928.P7746718193887578980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A004526 n).toNat

end

end A052928.P7746718193887578980

namespace A052928

/-- `A005843(A004526(n))` -/
def P7746718193887578980.Spec : Prop :=
  ∀ n, P7746718193887578980.a n = A052928 n

/-- Found by the tactic `floor_residues_references`. -/
theorem P7746718193887578980.correct : P7746718193887578980.Spec := by
  sequence_tactic Tactics.floor_residues_references [A052928] [A052928.P7746718193887578980.a, A052928.P15665125645728880594.a] [A004526, A004526.P10084182425416171735.a, A005843, A005843.P3167286115683555970.a]

end A052928

/-! ## A052928.P3846766806713766913

`and(n, -2)`
-/

namespace A052928.P3846766806713766913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

end

end A052928.P3846766806713766913

namespace A052928

/-- `and(n, -2)` -/
def P3846766806713766913.Spec : Prop :=
  ∀ n, P3846766806713766913.a n = A052928 n

end A052928

/-! ## A052928.P13344292615473124115

`or(1, n)-1`
-/

namespace A052928.P13344292615473124115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - 1

end

end A052928.P13344292615473124115

namespace A052928

/-- `or(1, n)-1` -/
def P13344292615473124115.Spec : Prop :=
  ∀ n, P13344292615473124115.a n = A052928 n

end A052928

/-! ## A052928.P13295339083265825004

`xor(1, or(1, n))`
-/

namespace A052928.P13295339083265825004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 1 n)

end

end A052928.P13295339083265825004

namespace A052928

/-- `xor(1, or(1, n))` -/
def P13295339083265825004.Spec : Prop :=
  ∀ n, (P13295339083265825004.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P7554946638692763125

`fp[Δ[lcm(2, n)]]`
-/

namespace A052928.P7554946638692763125
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A052928.P7554946638692763125

namespace A052928

/-- `fp[Δ[lcm(2, n)]]` -/
def P7554946638692763125.Spec : Prop :=
  ∀ n, (P7554946638692763125.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P466771241944678660

`fp[or(1, n)+1]`
-/

namespace A052928.P466771241944678660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A052928.P466771241944678660

namespace A052928

/-- `fp[or(1, n)+1]` -/
def P466771241944678660.Spec : Prop :=
  ∀ n, (P466771241944678660.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P10659760428583454719

`fp[xor(1, n)+1]`
-/

namespace A052928.P10659760428583454719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A052928.P10659760428583454719

namespace A052928

/-- `fp[xor(1, n)+1]` -/
def P10659760428583454719.Spec : Prop :=
  ∀ n, (P10659760428583454719.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P5113220993851706491

`xor(n, n²%2)`
-/

namespace A052928.P5113220993851706491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n ^ 2 % 2)

end

end A052928.P5113220993851706491

namespace A052928

/-- `xor(n, n²%2)` -/
def P5113220993851706491.Spec : Prop :=
  ∀ n, (P5113220993851706491.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P10247063778276634634

`fp[gcd(2, n)+n]`
-/

namespace A052928.P10247063778276634634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A052928.P10247063778276634634

namespace A052928

/-- `fp[gcd(2, n)+n]` -/
def P10247063778276634634.Spec : Prop :=
  ∀ n, (P10247063778276634634.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P7487170723775368558

`fp[abs(xor(n, -2))]`
-/

namespace A052928.P7487170723775368558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A052928.P7487170723775368558

namespace A052928

/-- `fp[abs(xor(n, -2))]` -/
def P7487170723775368558.Spec : Prop :=
  ∀ n, (P7487170723775368558.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P14478052063710612701

`fp[-xor(n, -2)]`
-/

namespace A052928.P14478052063710612701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (n : ℤ) (-2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A052928.P14478052063710612701

namespace A052928

/-- `fp[-xor(n, -2)]` -/
def P14478052063710612701.Spec : Prop :=
  ∀ n, (P14478052063710612701.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P9337404500043320508

`xor(n, char[Δ[n²]])`
-/

namespace A052928.P9337404500043320508
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A052928.P9337404500043320508

namespace A052928

/-- `xor(n, char[Δ[n²]])` -/
def P9337404500043320508.Spec : Prop :=
  ∀ n, (P9337404500043320508.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P1944005695714767081

`lt[n, xor(2, n)]-n`
-/

namespace A052928.P1944005695714767081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - (n : ℤ)

end

end A052928.P1944005695714767081

namespace A052928

/-- `lt[n, xor(2, n)]-n` -/
def P1944005695714767081.Spec : Prop :=
  ∀ n, P1944005695714767081.a n = A052928 n

end A052928

/-! ## A052928.P13474864484369974026

`fp[fp[xor(1, n)-1]]`
-/

namespace A052928.P13474864484369974026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n : ℤ) - 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A052928.P13474864484369974026

namespace A052928

/-- `fp[fp[xor(1, n)-1]]` -/
def P13474864484369974026.Spec : Prop :=
  ∀ n, (P13474864484369974026.a n : ℤ) = A052928 n

end A052928

/-! ## A052928.P11296753551117002044

`∑[∑{p}[n, val(#², 2)]]`
-/

namespace A052928.P11296753551117002044
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation (p ^ 2) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052928.P11296753551117002044

namespace A052928

/-- `∑[∑{p}[n, val(#², 2)]]` -/
def P11296753551117002044.Spec : Prop :=
  ∀ n, (P11296753551117002044.a n : ℤ) = A052928 n

end A052928

/-!
# A052929: Expansion of g.f. (2-3*x-x^2)/((1-x^2)*(1-3*x)).

The programs for A052929, the canonical program `A052929.P17328362810636214537` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052929 has offset 0).

The definition of A052929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-3x-x^2)/(1-3x-x^2+3x^3))` (program `A052929.P17328362810636214537`, by `A052929.P17328362810636214537.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052929.P17328362810636214537

`ogf((2-3x-x^2)/(1-3x-x^2+3x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052929

/-- `ogf((2-3x-x^2)/(1-3x-x^2+3x^3))` -/
def P17328362810636214537.Spec : Prop :=
  ∀ n, P17328362810636214537.a n = A052929 n

theorem P17328362810636214537.correct : P17328362810636214537.Spec := by
  intro n
  simp only [A052929]

end A052929

/-! ## A052929.P5605525601399726094

`3^n+(1+(-1)^n)/2`
-/

namespace A052929.P5605525601399726094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℚ) + (1 + (-1) ^ n : ℚ) / 2

end

end A052929.P5605525601399726094

namespace A052929

/-- `3^n+(1+(-1)^n)/2` -/
def P5605525601399726094.Spec : Prop :=
  ∀ n, P5605525601399726094.a n = (A052929 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5605525601399726094.correct : P5605525601399726094.Spec := by
  sequence_tactic Tactics.generating_function [A052929] [A052929.P5605525601399726094.a, A052929.P17328362810636214537.a] [] {numerator := [2, -3, -1], denominator := [1, -3, -1, 3], expansion := "canonical", features := []}

end A052929

/-! ## A052929.P7483711665918805536

`∑{#}[n, (-1)^#+2^#*C(n, #)]`
-/

namespace A052929.P7483711665918805536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k + (2 ^ k * Nat.choose n k : ℤ))

end

end A052929.P7483711665918805536

namespace A052929

/-- `∑{#}[n, (-1)^#+2^#*C(n, #)]` -/
def P7483711665918805536.Spec : Prop :=
  ∀ n, P7483711665918805536.a n = A052929 n

end A052929

/-! ## A052929.P10672198067974056055

`3*a(n-1)+a(n-2)-3*a(n-3)` with `a(0)=2, a(1)=3, a(2)=10`
-/

namespace A052929.P10672198067974056055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 10] fun n a =>
  3 * a (n - 1) + a (n - 2) - 3 * a (n - 3)

end

end A052929.P10672198067974056055

namespace A052929

/-- `3*a(n-1)+a(n-2)-3*a(n-3)` -/
def P10672198067974056055.Spec : Prop :=
  ∀ n, P10672198067974056055.a n = A052929 n

/-- Found by the tactic `generating_function`. -/
theorem P10672198067974056055.correct : P10672198067974056055.Spec := by
  sequence_tactic Tactics.generating_function [A052929] [A052929.P10672198067974056055.a, A052929.P17328362810636214537.a] [] {numerator := [2, -3, -1], denominator := [1, -3, -1, 3], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052929

/-! ## A052929.P13403509994887161407

`log2(gcd(2, n))+3^n`
-/

namespace A052929.P13403509994887161407
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ) + (3 ^ n : ℝ)

end

end A052929.P13403509994887161407

namespace A052929

/-- `log2(gcd(2, n))+3^n` -/
def P13403509994887161407.Spec : Prop :=
  ∀ n, P13403509994887161407.a n = (A052929 n : ℝ)

end A052929

/-! ## A052929.P1513598199149860579

`char[lcm(2, n)]+3^n`
-/

namespace A052929.P1513598199149860579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + 3 ^ n

end

end A052929.P1513598199149860579

namespace A052929

/-- `char[lcm(2, n)]+3^n` -/
def P1513598199149860579.Spec : Prop :=
  ∀ n, (P1513598199149860579.a n : ℤ) = A052929 n

end A052929

/-! ## A052929.P7605535215192857106

`(1+n)%2+3^n`
-/

namespace A052929.P7605535215192857106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) % 2 + 3 ^ n

end

end A052929.P7605535215192857106

namespace A052929

/-- `(1+n)%2+3^n` -/
def P7605535215192857106.Spec : Prop :=
  ∀ n, (P7605535215192857106.a n : ℤ) = A052929 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7605535215192857106.correct : P7605535215192857106.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052929] [A052929.P7605535215192857106.a, A052929.P17328362810636214537.a] []

end A052929

/-! ## A052929.P14906858904905327583

`and(1, n+1)+3^n`
-/

namespace A052929.P14906858904905327583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1) + 3 ^ n

end

end A052929.P14906858904905327583

namespace A052929

/-- `and(1, n+1)+3^n` -/
def P14906858904905327583.Spec : Prop :=
  ∀ n, (P14906858904905327583.a n : ℤ) = A052929 n

end A052929

/-! ## A052929.P1095198194967696180

`or(1, n)+3^n-n`
-/

namespace A052929.P1095198194967696180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) + ((3 ^ n : ℤ) - (n : ℤ))

end

end A052929.P1095198194967696180

namespace A052929

/-- `or(1, n)+3^n-n` -/
def P1095198194967696180.Spec : Prop :=
  ∀ n, P1095198194967696180.a n = A052929 n

end A052929

/-! ## A052929.P6104453691339861076

`∑[ogf((-2+3x+x^2)/(-1+2x+3x^2))]`
-/

namespace A052929.P6104453691339861076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -1] [1, -2, -3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052929.P6104453691339861076

namespace A052929

/-- `∑[ogf((-2+3x+x^2)/(-1+2x+3x^2))]` -/
def P6104453691339861076.Spec : Prop :=
  ∀ n, P6104453691339861076.a n = A052929 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6104453691339861076.correct : P6104453691339861076.Spec := by
  sequence_tactic Tactics.common_recurrence [A052929] [A052929.P6104453691339861076.f1, A052929.P6104453691339861076.a, A052929.P17328362810636214537.a] [] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, -1, 3], common := [1, -3, -1, 3], part := [1, -2, -3], cofactor := [1], base := 3, partial_sum := 1, terms := [[[2, -3, -1], [1, -2, -3], [1], 0, 0, []]]}

end A052929

/-! ## A052929.P17734771885803769201

`xor(2, 3*a(n-1))-1` with `a(0)=2`
-/

namespace A052929.P17734771885803769201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.xor 2 (3 * a (n - 1)) - 1

end

end A052929.P17734771885803769201

namespace A052929

/-- `xor(2, 3*a(n-1))-1` -/
def P17734771885803769201.Spec : Prop :=
  ∀ n, P17734771885803769201.a n = A052929 n

end A052929

/-! ## A052929.P17630123252890139374

`or(2-and(1, n), 3^n-1)`
-/

namespace A052929.P17630123252890139374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 - (Nat.land 1 n : ℤ)) ((3 ^ n : ℤ) - 1)

end

end A052929.P17630123252890139374

namespace A052929

/-- `or(2-and(1, n), 3^n-1)` -/
def P17630123252890139374.Spec : Prop :=
  ∀ n, P17630123252890139374.a n = A052929 n

end A052929

/-! ## A052929.P5922610637524516093

`xor(n%2, or(2, 3^n-1))`
-/

namespace A052929.P5922610637524516093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n % 2 : ℕ) : ℤ) (Int.lor 2 ((3 ^ n : ℤ) - 1))

end

end A052929.P5922610637524516093

namespace A052929

/-- `xor(n%2, or(2, 3^n-1))` -/
def P5922610637524516093.Spec : Prop :=
  ∀ n, P5922610637524516093.a n = A052929 n

end A052929

/-! ## A052929.P10635768350531970236

`∑[-a(n-1)]+3^n` with `a(0)=1`
-/

namespace A052929.P10635768350531970236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (3 ^ n : ℤ)

end

end A052929.P10635768350531970236

namespace A052929

/-- `∑[-a(n-1)]+3^n` -/
def P10635768350531970236.Spec : Prop :=
  ∀ n, P10635768350531970236.a n = A052929 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10635768350531970236.correct : P10635768350531970236.Spec := by
  sequence_tactic Tactics.keepers_merged [A052929] [A052929.P10635768350531970236.f1, A052929.P10635768350531970236.a, A052929.P17328362810636214537.a] []

end A052929

/-! ## A052929.P4241663169172071465

`3*a(n-2)+2*(a(n-1)-1)` with `a(0)=2, a(1)=3`
-/

namespace A052929.P4241663169172071465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  3 * a (n - 2) + 2 * (a (n - 1) - 1)

end

end A052929.P4241663169172071465

namespace A052929

/-- `3*a(n-2)+2*(a(n-1)-1)` -/
def P4241663169172071465.Spec : Prop :=
  ∀ n, P4241663169172071465.a n = A052929 n

/-- Found by the tactic `generating_function`. -/
theorem P4241663169172071465.correct : P4241663169172071465.Spec := by
  sequence_tactic Tactics.generating_function [A052929] [A052929.P4241663169172071465.a, A052929.P17328362810636214537.a] [] {numerator := [2, -3, -1], denominator := [1, -3, -1, 3], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052929

/-! ## A052929.P10304511949534915842

`3*a(n-2)-2*(1-a(n-1))` with `a(0)=2, a(1)=3`
-/

namespace A052929.P10304511949534915842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  3 * a (n - 2) - 2 * (1 - a (n - 1))

end

end A052929.P10304511949534915842

namespace A052929

/-- `3*a(n-2)-2*(1-a(n-1))` -/
def P10304511949534915842.Spec : Prop :=
  ∀ n, P10304511949534915842.a n = A052929 n

/-- Found by the tactic `generating_function`. -/
theorem P10304511949534915842.correct : P10304511949534915842.Spec := by
  sequence_tactic Tactics.generating_function [A052929] [A052929.P10304511949534915842.a, A052929.P17328362810636214537.a] [] {numerator := [2, -3, -1], denominator := [1, -3, -1, 3], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052929

/-! ## A052929.P16052558596704224229

`Δ[A003462(n)+ceil(n/2)]`
-/

namespace A052929.P16052558596704224229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052929.P16052558596704224229

namespace A052929

/-- `Δ[A003462(n)+ceil(n/2)]` -/
def P16052558596704224229.Spec : Prop :=
  ∀ n, P16052558596704224229.a n = A052929 n

end A052929

/-! ## A052929.P11937327980033880390

`xor(3^n-1, A000034(n+1))`
-/

namespace A052929.P11937327980033880390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((3 ^ n : ℤ) - 1) (A000034 (n + 1))

end

end A052929.P11937327980033880390

namespace A052929

/-- `xor(3^n-1, A000034(n+1))` -/
def P11937327980033880390.Spec : Prop :=
  ∀ n, P11937327980033880390.a n = A052929 n

end A052929

/-! ## A052929.P7438443158614535837

`xor(A177499(2*(n+1))-1, 3^n)`
-/

namespace A052929.P7438443158614535837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A177499 (2 * (n + 1)) - 1) (3 ^ n : ℤ)

end

end A052929.P7438443158614535837

namespace A052929

/-- `xor(A177499(2*(n+1))-1, 3^n)` -/
def P7438443158614535837.Spec : Prop :=
  ∀ n, P7438443158614535837.a n = A052929 n

end A052929

/-! ## A052929.P15561308916633014768

`or(A000244(n)-1, (n²²+2)%4)`
-/

namespace A052929.P15561308916633014768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000244 n - 1) ((((n ^ 2) ^ 2 + 2) % 4 : ℕ) : ℤ)

end

end A052929.P15561308916633014768

namespace A052929

/-- `or(A000244(n)-1, (n²²+2)%4)` -/
def P15561308916633014768.Spec : Prop :=
  ∀ n, P15561308916633014768.a n = A052929 n

end A052929

/-!
# A052930: Expansion of (1-x)/(1 - x - 2*x^2 - 2*x^3 + 2*x^4).

The programs for A052930, the canonical program `A052930.P6290959149547148863` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052930 has offset 0).

The definition of A052930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-2x^2-2x^3+2x^4))` (program `A052930.P6290959149547148863`, by `A052930.P6290959149547148863.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052930.P6290959149547148863

`ogf((1-x)/(1-x-2x^2-2x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052930

/-- `ogf((1-x)/(1-x-2x^2-2x^3+2x^4))` -/
def P6290959149547148863.Spec : Prop :=
  ∀ n, P6290959149547148863.a n = A052930 n

theorem P6290959149547148863.correct : P6290959149547148863.Spec := by
  intro n
  simp only [A052930]

end A052930

/-! ## A052930.P14010463641991148704

`a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=4`
-/

namespace A052930.P14010463641991148704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 4] fun n a =>
  a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4)

end

end A052930.P14010463641991148704

namespace A052930

/-- `a(n-1)+2*a(n-2)+2*a(n-3)-2*a(n-4)` -/
def P14010463641991148704.Spec : Prop :=
  ∀ n, P14010463641991148704.a n = A052930 n

/-- Found by the tactic `generating_function`. -/
theorem P14010463641991148704.correct : P14010463641991148704.Spec := by
  sequence_tactic Tactics.generating_function [A052930] [A052930.P14010463641991148704.a, A052930.P6290959149547148863.a] [] {numerator := [1, -1], denominator := [1, -1, -2, -2, 2], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A052930

/-!
# A052931: Expansion of 1/(1 - 3*x^2 - x^3).

The programs for A052931, the canonical program `A052931.P8197643211734053952` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052931 has offset 0).

The definition of A052931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x^2-x^3))` (program `A052931.P8197643211734053952`, by `A052931.P8197643211734053952.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052931.P8197643211734053952

`ogf(1/(1-3x^2-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052931

/-- `ogf(1/(1-3x^2-x^3))` -/
def P8197643211734053952.Spec : Prop :=
  ∀ n, P8197643211734053952.a n = A052931 n

theorem P8197643211734053952.correct : P8197643211734053952.Spec := by
  intro n
  simp only [A052931]

end A052931

/-! ## A052931.P3346017301840636582

`3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A052931.P3346017301840636582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  3 * a (n - 2) + a (n - 3)

end

end A052931.P3346017301840636582

namespace A052931

/-- `3*a(n-2)+a(n-3)` -/
def P3346017301840636582.Spec : Prop :=
  ∀ n, (P3346017301840636582.a n : ℤ) = A052931 n

/-- Found by the tactic `generating_function`. -/
theorem P3346017301840636582.correct : P3346017301840636582.Spec := by
  sequence_tactic Tactics.generating_function [A052931] [A052931.P3346017301840636582.a, A052931.P8197643211734053952.a] [] {numerator := [1], denominator := [1, 0, -3, -1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052931

/-! ## A052931.P4337572046448423152

`A187497(3*(n+1))`
-/

namespace A052931.P4337572046448423152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187497 (3 * (n + 1))

end

end A052931.P4337572046448423152

namespace A052931

/-- `A187497(3*(n+1))` -/
def P4337572046448423152.Spec : Prop :=
  ∀ n, P4337572046448423152.a n = A052931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4337572046448423152.correct : P4337572046448423152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052931] [A052931.P4337572046448423152.a, A052931.P8197643211734053952.a] [A187497, A187497.P5167370357762348075.a]

end A052931

/-! ## A052931.P12470822965432452567

`a(n-2)+a(n-2)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A052931.P12470822965432452567
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + a (n - 3)))

end

end A052931.P12470822965432452567

namespace A052931

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-3)` -/
def P12470822965432452567.Spec : Prop :=
  ∀ n, (P12470822965432452567.a n : ℤ) = A052931 n

/-- Found by the tactic `generating_function`. -/
theorem P12470822965432452567.correct : P12470822965432452567.Spec := by
  sequence_tactic Tactics.generating_function [A052931] [A052931.P12470822965432452567.a, A052931.P8197643211734053952.a] [] {numerator := [1], denominator := [1, 0, -3, -1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052931

/-! ## A052931.P7288562827925117369

`A187496(3*n+4)`
-/

namespace A052931.P7288562827925117369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187496 (3 * n + 4)

end

end A052931.P7288562827925117369

namespace A052931

/-- `A187496(3*n+4)` -/
def P7288562827925117369.Spec : Prop :=
  ∀ n, P7288562827925117369.a n = A052931 n

end A052931

/-! ## A052931.P5646764089195387434

`A187495(3*n+7)`
-/

namespace A052931.P5646764089195387434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187495 (3 * n + 7)

end

end A052931.P5646764089195387434

namespace A052931

/-- `A187495(3*n+7)` -/
def P5646764089195387434.Spec : Prop :=
  ∀ n, P5646764089195387434.a n = A052931 n

end A052931

/-! ## A052931.P13398635939482608698

`A188048(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A052931.P13398635939482608698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A188048 n + a (n - 2)

end

end A052931.P13398635939482608698

namespace A052931

/-- `A188048(n)+a(n-2)` -/
def P13398635939482608698.Spec : Prop :=
  ∀ n, P13398635939482608698.a n = A052931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13398635939482608698.correct : P13398635939482608698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052931] [A052931.P13398635939482608698.a, A052931.P8197643211734053952.a] [A188048, A188048.P15387653882527825682.a]

end A052931

/-! ## A052931.P9282756027945534732

`4*a(n-2)-(a(n-2)-a(n-3))` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A052931.P9282756027945534732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  4 * a (n - 2) - (a (n - 2) - a (n - 3))

end

end A052931.P9282756027945534732

namespace A052931

/-- `4*a(n-2)-(a(n-2)-a(n-3))` -/
def P9282756027945534732.Spec : Prop :=
  ∀ n, P9282756027945534732.a n = A052931 n

/-- Found by the tactic `generating_function`. -/
theorem P9282756027945534732.correct : P9282756027945534732.Spec := by
  sequence_tactic Tactics.generating_function [A052931] [A052931.P9282756027945534732.a, A052931.P8197643211734053952.a] [] {numerator := [1], denominator := [1, 0, -3, -1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052931

/-! ## A052931.P567946605383039713

`A188022(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052931.P567946605383039713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188022 (n + 1) - a (n - 1)

end

end A052931.P567946605383039713

namespace A052931

/-- `A188022(n+1)-a(n-1)` -/
def P567946605383039713.Spec : Prop :=
  ∀ n, P567946605383039713.a n = A052931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P567946605383039713.correct : P567946605383039713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052931] [A052931.P567946605383039713.a, A052931.P8197643211734053952.a] [A188022, A188022.P8007241463055667073.a]

end A052931

/-! ## A052931.P12349564458226957996

`Δ[A188021(n+1)]`
-/

namespace A052931.P12349564458226957996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188021 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052931.P12349564458226957996

namespace A052931

/-- `Δ[A188021(n+1)]` -/
def P12349564458226957996.Spec : Prop :=
  ∀ n, P12349564458226957996.a n = A052931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12349564458226957996.correct : P12349564458226957996.Spec := by
  sequence_tactic Tactics.common_recurrence [A052931] [A052931.P12349564458226957996.f1, A052931.P12349564458226957996.a, A052931.P8197643211734053952.a] [A188021, A188021.P11951133369711768480.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -3, -1], common := [1, -1, -6, 4, 11, -3, -5, -1], part := [1, -1, -6, 4, 11, -3, -5, -1], cofactor := [1, -1, -3, 2, 1], base := 7, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 2, 1], [1, 0, -3, -1], 1, 0, [4, 1, 2, 3, 4]], [[0, 0, 0, 0], [1, -1, -3, 2, 1], [1, 0, -3, -1], 2, 0, [4, 1, 2, 3, 4]]]}

end A052931

/-! ## A052931.P4997200438107589490

`Δ[A187498(3*(n+1))]`
-/

namespace A052931.P4997200438107589490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187498 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052931.P4997200438107589490

namespace A052931

/-- `Δ[A187498(3*(n+1))]` -/
def P4997200438107589490.Spec : Prop :=
  ∀ n, P4997200438107589490.a n = A052931 n

end A052931

/-! ## A052931.P5671060205027899431

`A188021(n+2)-A188021(n+1)`
-/

namespace A052931.P5671060205027899431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188021 (n + 2) - A188021 (n + 1)

end

end A052931.P5671060205027899431

namespace A052931

/-- `A188021(n+2)-A188021(n+1)` -/
def P5671060205027899431.Spec : Prop :=
  ∀ n, P5671060205027899431.a n = A052931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5671060205027899431.correct : P5671060205027899431.Spec := by
  sequence_tactic Tactics.common_recurrence [A052931] [A052931.P5671060205027899431.a, A052931.P8197643211734053952.a] [A188021, A188021.P11951133369711768480.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -3, -1], common := [1, -1, -6, 4, 11, -3, -5, -1], part := [1, -1, -6, 4, 11, -3, -5, -1], cofactor := [1, -1, -3, 2, 1], base := 7, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 2, 1], [1, 0, -3, -1], 1, 0, [4, 1, 2, 3, 4]], [[0, 0, 0, 0], [1, -1, -3, 2, 1], [1, 0, -3, -1], 2, 0, [4, 1, 2, 3, 4]]]}

end A052931

/-! ## A052931.P879781110021811356

`A188048(n+2)-A188022(n+1)`
-/

namespace A052931.P879781110021811356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188048 (n + 2) - A188022 (n + 1)

end

end A052931.P879781110021811356

namespace A052931

/-- `A188048(n+2)-A188022(n+1)` -/
def P879781110021811356.Spec : Prop :=
  ∀ n, P879781110021811356.a n = A052931 n

/-- Found by the tactic `common_recurrence`. -/
theorem P879781110021811356.correct : P879781110021811356.Spec := by
  sequence_tactic Tactics.common_recurrence [A052931] [A052931.P879781110021811356.a, A052931.P8197643211734053952.a] [A188022, A188022.P8007241463055667073.a, A188048, A188048.P15387653882527825682.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -3, -1], common := [1, 0, -3, -1], part := [1, 0, -3, -1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 1, 1], [1, 0, -3, -1], [1], 1, 0, []], [[1, 0, -1], [1, 0, -3, -1], [1], 2, 0, []]]}

end A052931

/-! ## A052931.P15605660756787476520

`∑{#}[n, (-1)^(n-#)*C(n, #)*A052545(#)]`
-/

namespace A052931.P15605660756787476520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A052545 k : ℚ)

end

end A052931.P15605660756787476520

namespace A052931

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A052545(#)]` -/
def P15605660756787476520.Spec : Prop :=
  ∀ n, P15605660756787476520.a n = (A052931 n : ℚ)

end A052931

/-! ## A052931.P10137855799823101642

`A076264(n)²%A076264(n+1)`
-/

namespace A052931.P10137855799823101642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076264 n ^ 2) (A076264 (n + 1))

end

end A052931.P10137855799823101642

namespace A052931

/-- `A076264(n)²%A076264(n+1)` -/
def P10137855799823101642.Spec : Prop :=
  ∀ n, P10137855799823101642.a n = A052931 n

end A052931

/-!
# A052932: Expansion of (1-x)/(1 - 2*x - x^4 + x^5).

The programs for A052932, the canonical program `A052932.P2430706763984211292` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052932 has offset 0).

The definition of A052932 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-x^4+x^5))` (program `A052932.P2430706763984211292`, by `A052932.P2430706763984211292.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052932.P2430706763984211292

`ogf((1-x)/(1-2x-x^4+x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052932

/-- `ogf((1-x)/(1-2x-x^4+x^5))` -/
def P2430706763984211292.Spec : Prop :=
  ∀ n, P2430706763984211292.a n = A052932 n

theorem P2430706763984211292.correct : P2430706763984211292.Spec := by
  intro n
  simp only [A052932]

end A052932

/-! ## A052932.P18150385629819893276

`2*a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=9`
-/

namespace A052932.P18150385629819893276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4, 9] fun n a =>
  2 * a (n - 1) + a (n - 4) - a (n - 5)

end

end A052932.P18150385629819893276

namespace A052932

/-- `2*a(n-1)+a(n-4)-a(n-5)` -/
def P18150385629819893276.Spec : Prop :=
  ∀ n, P18150385629819893276.a n = A052932 n

/-- Found by the tactic `generating_function`. -/
theorem P18150385629819893276.correct : P18150385629819893276.Spec := by
  sequence_tactic Tactics.generating_function [A052932] [A052932.P18150385629819893276.a, A052932.P2430706763984211292.a] [] {numerator := [1, -1], denominator := [1, -2, 0, 0, -1, 1], expansion := "canonical", seeds := 5, shifts := [1, 4, 5], features := []}

end A052932

/-! ## A052932.P1842655023554447960

`ceil(A104864(3*n+2)/18)`
-/

namespace A052932.P1842655023554447960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A104864 (3 * n + 2) : ℚ) / 18⌉

end

end A052932.P1842655023554447960

namespace A052932

/-- `ceil(A104864(3*n+2)/18)` -/
def P1842655023554447960.Spec : Prop :=
  ∀ n, P1842655023554447960.a n = A052932 n

end A052932

/-! ## A052932.P5704467637285352733

`A226190(A367661(n))`
-/

namespace A052932.P5704467637285352733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A367661 n).toNat

end

end A052932.P5704467637285352733

namespace A052932

/-- `A226190(A367661(n))` -/
def P5704467637285352733.Spec : Prop :=
  ∀ n, P5704467637285352733.a n = A052932 n

end A052932

/-! ## A052932.P9039743099231799111

`A163563(A024958(n+2))`
-/

namespace A052932.P9039743099231799111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163563 (A024958 (n + 2)).toNat

end

end A052932.P9039743099231799111

namespace A052932

/-- `A163563(A024958(n+2))` -/
def P9039743099231799111.Spec : Prop :=
  ∀ n, P9039743099231799111.a n = A052932 n

end A052932

/-!
# A052933: Expansion of (1-x^2)/(1 - x - 3*x^2 + 2*x^4).

The programs for A052933, the canonical program `A052933.P3482700871920096840` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052933 has offset 0).

The definition of A052933 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-x-3x^2+2x^4))` (program `A052933.P3482700871920096840`, by `A052933.P3482700871920096840.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052933.P3482700871920096840

`ogf((1-x^2)/(1-x-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052933

/-- `ogf((1-x^2)/(1-x-3x^2+2x^4))` -/
def P3482700871920096840.Spec : Prop :=
  ∀ n, P3482700871920096840.a n = A052933 n

theorem P3482700871920096840.correct : P3482700871920096840.Spec := by
  intro n
  simp only [A052933]

end A052933

/-! ## A052933.P13576234485401772195

`a(n-1)+3*a(n-2)-2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=6`
-/

namespace A052933.P13576234485401772195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 6] fun n a =>
  a (n - 1) + 3 * a (n - 2) - 2 * a (n - 4)

end

end A052933.P13576234485401772195

namespace A052933

/-- `a(n-1)+3*a(n-2)-2*a(n-4)` -/
def P13576234485401772195.Spec : Prop :=
  ∀ n, P13576234485401772195.a n = A052933 n

/-- Found by the tactic `generating_function`. -/
theorem P13576234485401772195.correct : P13576234485401772195.Spec := by
  sequence_tactic Tactics.generating_function [A052933] [A052933.P13576234485401772195.a, A052933.P3482700871920096840.a] [] {numerator := [1, 0, -1], denominator := [1, -1, -3, 0, 2], expansion := "canonical", seeds := 4, shifts := [1, 2, 4], features := []}

end A052933

/-! ## A052933.P713731497033919707

`A281716(n+1)-2^n`
-/

namespace A052933.P713731497033919707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281716 (n + 1) - (2 ^ n : ℤ)

end

end A052933.P713731497033919707

namespace A052933

/-- `A281716(n+1)-2^n` -/
def P713731497033919707.Spec : Prop :=
  ∀ n, P713731497033919707.a n = A052933 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P713731497033919707.correct : P713731497033919707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052933] [A052933.P713731497033919707.a, A052933.P3482700871920096840.a] [A281716, A281716.P4933120202861558162.a]

end A052933

/-! ## A052933.P16409503879310696414

`A281716(n+1)%A281717(n+1)-A000079(n)`
-/

namespace A052933.P16409503879310696414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A281716 (n + 1)) (A281717 (n + 1)) - A000079 n

end

end A052933.P16409503879310696414

namespace A052933

/-- `A281716(n+1)%A281717(n+1)-A000079(n)` -/
def P16409503879310696414.Spec : Prop :=
  ∀ n, P16409503879310696414.a n = A052933 n

end A052933

/-!
# A052934: Expansion of (1-x)/(1-6*x).

The programs for A052934, the canonical program `A052934.P6438643668590336558` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052934 has offset 0).

The definition of A052934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-6x))` (program `A052934.P6438643668590336558`, by `A052934.P6438643668590336558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052934.P6438643668590336558

`ogf((1-x)/(1-6x))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052934

/-- `ogf((1-x)/(1-6x))` -/
def P6438643668590336558.Spec : Prop :=
  ∀ n, P6438643668590336558.a n = A052934 n

theorem P6438643668590336558.correct : P6438643668590336558.Spec := by
  intro n
  simp only [A052934]

end A052934

/-! ## A052934.P18008511915825320199

`6*a(n-1)` with `a(0)=1, a(1)=5`
-/

namespace A052934.P18008511915825320199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  6 * a (n - 1)

end

end A052934.P18008511915825320199

namespace A052934

/-- `6*a(n-1)` -/
def P18008511915825320199.Spec : Prop :=
  ∀ n, (P18008511915825320199.a n : ℤ) = A052934 n

/-- Found by the tactic `generating_function`. -/
theorem P18008511915825320199.correct : P18008511915825320199.Spec := by
  sequence_tactic Tactics.generating_function [A052934] [A052934.P18008511915825320199.a, A052934.P6438643668590336558.a] [] {numerator := [1, -1], denominator := [1, -6], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052934

/-! ## A052934.P11700784404250341766

`record[6*T(n-1,k)]` with `a(0)=1, a(1)=5`
-/

namespace A052934.P11700784404250341766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052934.P11700784404250341766

namespace A052934

/-- `record[6*T(n-1,k)]` -/
def P11700784404250341766.Spec : Prop :=
  ∀ n, (P11700784404250341766.a n : ℤ) = A052934 n

end A052934

/-! ## A052934.P17518687229133752308

`Δ[floor(6^(n-1))]`
-/

namespace A052934.P17518687229133752308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052934.P17518687229133752308

namespace A052934

/-- `Δ[floor(6^(n-1))]` -/
def P17518687229133752308.Spec : Prop :=
  ∀ n, P17518687229133752308.a n = A052934 n

end A052934

/-! ## A052934.P12744822036869984026

`record[6*T(n-1,k-1)]` with `a(0)=1, a(1)=5, a(2)=1`
-/

namespace A052934.P12744822036869984026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 1] fun n f1 =>
  6 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052934.P12744822036869984026

namespace A052934

/-- `record[6*T(n-1,k-1)]` -/
def P12744822036869984026.Spec : Prop :=
  ∀ n, (P12744822036869984026.a n : ℤ) = A052934 n

end A052934

/-! ## A052934.P9915130929328080596

`abs(∏[-a(n-1)])` with `a(0)=1, a(1)=5, a(2)=6`
-/

namespace A052934.P9915130929328080596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A052934.P9915130929328080596

namespace A052934

/-- `abs(∏[-a(n-1)])` -/
def P9915130929328080596.Spec : Prop :=
  ∀ n, P9915130929328080596.a n = A052934 n

end A052934

/-! ## A052934.P11261003887348965469

`ceil(Δ[6^((n-1)%(n+2))])`
-/

namespace A052934.P11261003887348965469
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 2 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A052934.P11261003887348965469

namespace A052934

/-- `ceil(Δ[6^((n-1)%(n+2))])` -/
def P11261003887348965469.Spec : Prop :=
  ∀ n, P11261003887348965469.a n = A052934 n

end A052934

/-! ## A052934.P15492052748106019812

`a(n-1)/(1-5/6)` with `a(0)=1, a(1)=5`
-/

namespace A052934.P15492052748106019812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) / (1 - (5 : ℚ) / 6)

end

end A052934.P15492052748106019812

namespace A052934

/-- `a(n-1)/(1-5/6)` -/
def P15492052748106019812.Spec : Prop :=
  ∀ n, P15492052748106019812.a n = (A052934 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15492052748106019812.correct : P15492052748106019812.Spec := by
  sequence_tactic Tactics.generating_function [A052934] [A052934.P15492052748106019812.a, A052934.P6438643668590336558.a] [] {numerator := [1, -1], denominator := [1, -6], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052934

/-! ## A052934.P2502736976724689821

`lcm(6^(n-1), a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A052934.P2502736976724689821
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Int.lcm (SequenceMachineLib.roundAway ((6 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (a (n - 1) : ℤ)

end

end A052934.P2502736976724689821

namespace A052934

/-- `lcm(6^(n-1), a(n-1))` -/
def P2502736976724689821.Spec : Prop :=
  ∀ n, (P2502736976724689821.a n : ℤ) = A052934 n

end A052934

/-! ## A052934.P12317327787924247977

`∑[A055846(n)]`
-/

namespace A052934.P12317327787924247977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052934.P12317327787924247977

namespace A052934

/-- `∑[A055846(n)]` -/
def P12317327787924247977.Spec : Prop :=
  ∀ n, P12317327787924247977.a n = A052934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12317327787924247977.correct : P12317327787924247977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052934] [A052934.P12317327787924247977.f1, A052934.P12317327787924247977.a, A052934.P6438643668590336558.a] [A055846, A055846.P6509116479688583169.a]

end A052934

/-! ## A052934.P328984209106220364

`∑{#}[n, C(n, #)*A083425(#)]`
-/

namespace A052934.P328984209106220364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A083425 k

end

end A052934.P328984209106220364

namespace A052934

/-- `∑{#}[n, C(n, #)*A083425(#)]` -/
def P328984209106220364.Spec : Prop :=
  ∀ n, P328984209106220364.a n = A052934 n

end A052934

/-! ## A052934.P8752776732989712205

`3^(n-1)*A257113(n+2)`
-/

namespace A052934.P8752776732989712205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A257113 (n + 2) : ℚ)

end

end A052934.P8752776732989712205

namespace A052934

/-- `3^(n-1)*A257113(n+2)` -/
def P8752776732989712205.Spec : Prop :=
  ∀ n, P8752776732989712205.a n = (A052934 n : ℚ)

end A052934

/-! ## A052934.P4637635981009826870

`A166023(A004277(n))`
-/

namespace A052934.P4637635981009826870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166023 (A004277 n).toNat

end

end A052934.P4637635981009826870

namespace A052934

/-- `A166023(A004277(n))` -/
def P4637635981009826870.Spec : Prop :=
  ∀ n, P4637635981009826870.a n = A052934 n

end A052934

/-! ## A052934.P3694873337796389184

`A084244(n)*A123344(n)`
-/

namespace A052934.P3694873337796389184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084244 n * A123344 n

end

end A052934.P3694873337796389184

namespace A052934

/-- `A084244(n)*A123344(n)` -/
def P3694873337796389184.Spec : Prop :=
  ∀ n, P3694873337796389184.a n = A052934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3694873337796389184.correct : P3694873337796389184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052934] [A052934.P3694873337796389184.a, A052934.P6438643668590336558.a] [A084244, A084244.P18278010967446381286.a, A123344, A123344.P4808185925048640944.a]

end A052934

/-! ## A052934.P12944772266435604910

`A133494(n)*A146523(n)`
-/

namespace A052934.P12944772266435604910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 n * A146523 n

end

end A052934.P12944772266435604910

namespace A052934

/-- `A133494(n)*A146523(n)` -/
def P12944772266435604910.Spec : Prop :=
  ∀ n, P12944772266435604910.a n = A052934 n

end A052934

/-! ## A052934.P13135764286205017016

`lcm(A011782(n), A084244(n))`
-/

namespace A052934.P13135764286205017016
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A011782 n) (A084244 n)

end

end A052934.P13135764286205017016

namespace A052934

/-- `lcm(A011782(n), A084244(n))` -/
def P13135764286205017016.Spec : Prop :=
  ∀ n, (P13135764286205017016.a n : ℤ) = A052934 n

end A052934

/-! ## A052934.P8950747825788595025

`2*A000400(n)-A003949(n)`
-/

namespace A052934.P8950747825788595025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000400 n - A003949 n

end

end A052934.P8950747825788595025

namespace A052934

/-- `2*A000400(n)-A003949(n)` -/
def P8950747825788595025.Spec : Prop :=
  ∀ n, P8950747825788595025.a n = A052934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8950747825788595025.correct : P8950747825788595025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052934] [A052934.P8950747825788595025.a, A052934.P6438643668590336558.a] [A000400, A000400.P10889281521385558416.a, A003949, A003949.P12922273811599293497.a]

end A052934

/-! ## A052934.P983746236528076539

`(A067411(n)+A000400(n))/2`
-/

namespace A052934.P983746236528076539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067411 n + A000400 n : ℚ) / 2

end

end A052934.P983746236528076539

namespace A052934

/-- `(A067411(n)+A000400(n))/2` -/
def P983746236528076539.Spec : Prop :=
  ∀ n, P983746236528076539.a n = (A052934 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P983746236528076539.correct : P983746236528076539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052934] [A052934.P983746236528076539.a, A052934.P6438643668590336558.a] [A000400, A000400.P10889281521385558416.a, A067411, A067411.P17980215933823835252.a]

end A052934

/-! ## A052934.P2228588219947169970

`record[A055257(n+1)%A055257(n)]`
-/

namespace A052934.P2228588219947169970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055257 (n + 1)) (A055257 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052934.P2228588219947169970

namespace A052934

/-- `record[A055257(n+1)%A055257(n)]` -/
def P2228588219947169970.Spec : Prop :=
  ∀ n, P2228588219947169970.a n = A052934 n

end A052934

/-! ## A052934.P17150299282895983168

`A000400(n+1)-(A055846(n+1)+A000400(n))`
-/

namespace A052934.P17150299282895983168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 (n + 1) - (A055846 (n + 1) + A000400 n)

end

end A052934.P17150299282895983168

namespace A052934

/-- `A000400(n+1)-(A055846(n+1)+A000400(n))` -/
def P17150299282895983168.Spec : Prop :=
  ∀ n, P17150299282895983168.a n = A052934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17150299282895983168.correct : P17150299282895983168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052934] [A052934.P17150299282895983168.a, A052934.P6438643668590336558.a] [A000400, A000400.P10889281521385558416.a, A055846, A055846.P6509116479688583169.a]

end A052934

/-!
# A052935: Expansion of (2-2*x-x^3)/((1-2*x)*(1-x^3)).

The programs for A052935, the canonical program `A052935.P6905085257828636658` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052935 has offset 0).

The definition of A052935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-2x-x^3)/(1-2x-x^3+2x^4))` (program `A052935.P6905085257828636658`, by `A052935.P6905085257828636658.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052935.P6905085257828636658

`ogf((2-2x-x^3)/(1-2x-x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052935

/-- `ogf((2-2x-x^3)/(1-2x-x^3+2x^4))` -/
def P6905085257828636658.Spec : Prop :=
  ∀ n, P6905085257828636658.a n = A052935 n

theorem P6905085257828636658.correct : P6905085257828636658.Spec := by
  intro n
  simp only [A052935]

end A052935

/-! ## A052935.P5714824004227363695

`a(n-1)+a(n-2)+2*a(n-3)-1` with `a(0)=2, a(1)=2, a(2)=4`
-/

namespace A052935.P5714824004227363695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 4] fun n a =>
  a (n - 1) + a (n - 2) + 2 * a (n - 3) - 1

end

end A052935.P5714824004227363695

namespace A052935

/-- `a(n-1)+a(n-2)+2*a(n-3)-1` -/
def P5714824004227363695.Spec : Prop :=
  ∀ n, P5714824004227363695.a n = A052935 n

/-- Found by the tactic `generating_function`. -/
theorem P5714824004227363695.correct : P5714824004227363695.Spec := by
  sequence_tactic Tactics.generating_function [A052935] [A052935.P5714824004227363695.a, A052935.P6905085257828636658.a] [] {numerator := [2, -2, 0, -1], denominator := [1, -2, 0, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052935

/-! ## A052935.P2207943676282855223

`2^n+char[3*n]`
-/

namespace A052935.P2207943676282855223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + (if ∃ j, f1 j = n then 1 else 0)

end

end A052935.P2207943676282855223

namespace A052935

/-- `2^n+char[3*n]` -/
def P2207943676282855223.Spec : Prop :=
  ∀ n, (P2207943676282855223.a n : ℤ) = A052935 n

end A052935

/-! ## A052935.P1056094341334841279

`floor(log2(gcd(3, n))+2^n)`
-/

namespace A052935.P1056094341334841279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Nat.gcd 3 n : ℝ) + (2 ^ n : ℝ)⌋

end

end A052935.P1056094341334841279

namespace A052935

/-- `floor(log2(gcd(3, n))+2^n)` -/
def P1056094341334841279.Spec : Prop :=
  ∀ n, P1056094341334841279.a n = A052935 n

end A052935

/-! ## A052935.P6620544243475931125

`xor(2^n+1, n²%3)`
-/

namespace A052935.P6620544243475931125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ n + 1) (n ^ 2 % 3)

end

end A052935.P6620544243475931125

namespace A052935

/-- `xor(2^n+1, n²%3)` -/
def P6620544243475931125.Spec : Prop :=
  ∀ n, (P6620544243475931125.a n : ℤ) = A052935 n

end A052935

/-! ## A052935.P12309648136969491556

`∑[A010892(4*n)+ceil(2^(n-1))]`
-/

namespace A052935.P12309648136969491556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (4 * n) + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052935.P12309648136969491556

namespace A052935

/-- `∑[A010892(4*n)+ceil(2^(n-1))]` -/
def P12309648136969491556.Spec : Prop :=
  ∀ n, P12309648136969491556.a n = A052935 n

end A052935

/-! ## A052935.P7592896696292504675

`A228693(A047254(n+1))`
-/

namespace A052935.P7592896696292504675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 (A047254 (n + 1)).toNat

end

end A052935.P7592896696292504675

namespace A052935

/-- `A228693(A047254(n+1))` -/
def P7592896696292504675.Spec : Prop :=
  ∀ n, P7592896696292504675.a n = A052935 n

end A052935

/-! ## A052935.P12595731630484896313

`xor(A000051(n), A011655(n))`
-/

namespace A052935.P12595731630484896313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000051 n) (A011655 n)

end

end A052935.P12595731630484896313

namespace A052935

/-- `xor(A000051(n), A011655(n))` -/
def P12595731630484896313.Spec : Prop :=
  ∀ n, P12595731630484896313.a n = A052935 n

end A052935

/-! ## A052935.P375713739275650496

`xor(A079978(n), A171559(n))`
-/

namespace A052935.P375713739275650496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A079978 n) (A171559 n)

end

end A052935.P375713739275650496

namespace A052935

/-- `xor(A079978(n), A171559(n))` -/
def P375713739275650496.Spec : Prop :=
  ∀ n, P375713739275650496.a n = A052935 n

end A052935

/-! ## A052935.P7209855868387756638

`∑[A049347(n)+A011782(n)]`
-/

namespace A052935.P7209855868387756638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n + A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052935.P7209855868387756638

namespace A052935

/-- `∑[A049347(n)+A011782(n)]` -/
def P7209855868387756638.Spec : Prop :=
  ∀ n, P7209855868387756638.a n = A052935 n

end A052935

/-! ## A052935.P17746092562071540760

`∑[A011782(n)+A010892(4*n)]`
-/

namespace A052935.P17746092562071540760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A010892 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052935.P17746092562071540760

namespace A052935

/-- `∑[A011782(n)+A010892(4*n)]` -/
def P17746092562071540760.Spec : Prop :=
  ∀ n, P17746092562071540760.a n = A052935 n

end A052935

/-! ## A052935.P16879990237579971782

`xor((∑[2*n]+A000217(9*n)/9)%3, A000051(n))`
-/

namespace A052935.P16879990237579971782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A000217 (9 * n) : ℚ) / 9)) 3) (A000051 n)

end

end A052935.P16879990237579971782

namespace A052935

/-- `xor((∑[2*n]+A000217(9*n)/9)%3, A000051(n))` -/
def P16879990237579971782.Spec : Prop :=
  ∀ n, P16879990237579971782.a n = A052935 n

end A052935

/-! ## A052935.P13580835031704487059

`xor((∑[2*n]+A000217(3*n)-n)%3, A000051(n))`
-/

namespace A052935.P13580835031704487059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A000217 (3 * n) - (n : ℤ))) 3) (A000051 n)

end

end A052935.P13580835031704487059

namespace A052935

/-- `xor((∑[2*n]+A000217(3*n)-n)%3, A000051(n))` -/
def P13580835031704487059.Spec : Prop :=
  ∀ n, P13580835031704487059.a n = A052935 n

end A052935

/-! ## A052935.P11770146474431341333

`Δ[or(2^n, ceil(n/3))]`
-/

namespace A052935.P11770146474431341333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n : ℤ) ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052935.P11770146474431341333

namespace A052935

/-- `Δ[or(2^n, ceil(n/3))]` -/
def P11770146474431341333.Spec : Prop :=
  ∀ n, P11770146474431341333.a n = A052935 n

end A052935

/-! ## A052935.P4609357956248498330

`Δ[A000079(n)+ceil(n/3)]`
-/

namespace A052935.P4609357956248498330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052935.P4609357956248498330

namespace A052935

/-- `Δ[A000079(n)+ceil(n/3)]` -/
def P4609357956248498330.Spec : Prop :=
  ∀ n, P4609357956248498330.a n = A052935 n

end A052935

/-! ## A052935.P9635920674760745721

`Δ[∑[char[A016777(n)]]+2^n]`
-/

namespace A052935.P9635920674760745721
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A052935.P9635920674760745721

namespace A052935

/-- `Δ[∑[char[A016777(n)]]+2^n]` -/
def P9635920674760745721.Spec : Prop :=
  ∀ n, P9635920674760745721.a n = A052935 n

end A052935

/-! ## A052935.P4685327861620094200

`Δ[A086161(n+1)+A062709(n)]`
-/

namespace A052935.P4685327861620094200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086161 (n + 1) + A062709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052935.P4685327861620094200

namespace A052935

/-- `Δ[A086161(n+1)+A062709(n)]` -/
def P4685327861620094200.Spec : Prop :=
  ∀ n, P4685327861620094200.a n = A052935 n

end A052935

/-! ## A052935.P2513914523739021248

`Δ[A168616(n)+A086161(n+1)]`
-/

namespace A052935.P2513914523739021248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168616 n + A086161 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052935.P2513914523739021248

namespace A052935

/-- `Δ[A168616(n)+A086161(n+1)]` -/
def P2513914523739021248.Spec : Prop :=
  ∀ n, P2513914523739021248.a n = A052935 n

end A052935

/-! ## A052935.P5954840050751292758

`Δ[A002264(n+2)+A000079(n)]`
-/

namespace A052935.P5954840050751292758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (n + 2) + A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052935.P5954840050751292758

namespace A052935

/-- `Δ[A002264(n+2)+A000079(n)]` -/
def P5954840050751292758.Spec : Prop :=
  ∀ n, P5954840050751292758.a n = A052935 n

end A052935

/-! ## A052935.P17340549785702761086

`round((∑[A049347(n)+A000079(n)+1]-n)/2)`
-/

namespace A052935.P17340549785702761086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n + (A000079 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) : ℤ) : ℚ) / 2)

end

end A052935.P17340549785702761086

namespace A052935

/-- `round((∑[A049347(n)+A000079(n)+1]-n)/2)` -/
def P17340549785702761086.Spec : Prop :=
  ∀ n, P17340549785702761086.a n = A052935 n

end A052935

/-!
# A052936: Expansion of (1-x)*(1-2*x)/(1-5*x+5*x^2).

The programs for A052936, the canonical program `A052936.P6051842264916163521` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052936 has offset 0).

The definition of A052936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x+2x^2)/(1-5x+5x^2))` (program `A052936.P6051842264916163521`, by `A052936.P6051842264916163521.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052936.P6051842264916163521

`ogf((1-3x+2x^2)/(1-5x+5x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052936

/-- `ogf((1-3x+2x^2)/(1-5x+5x^2))` -/
def P6051842264916163521.Spec : Prop :=
  ∀ n, P6051842264916163521.a n = A052936 n

theorem P6051842264916163521.correct : P6051842264916163521.Spec := by
  intro n
  simp only [A052936]

end A052936

/-! ## A052936.P14840662549147806522

`5*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A052936.P14840662549147806522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  5 * (a (n - 1) - a (n - 2))

end

end A052936.P14840662549147806522

namespace A052936

/-- `5*(a(n-1)-a(n-2))` -/
def P14840662549147806522.Spec : Prop :=
  ∀ n, P14840662549147806522.a n = A052936 n

/-- Found by the tactic `generating_function`. -/
theorem P14840662549147806522.correct : P14840662549147806522.Spec := by
  sequence_tactic Tactics.generating_function [A052936] [A052936.P14840662549147806522.a, A052936.P6051842264916163521.a] [] {numerator := [1, -3, 2], denominator := [1, -5, 5], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052936

/-! ## A052936.P17243071647576621735

`Δ[A206947(n)+A001906(n)]`
-/

namespace A052936.P17243071647576621735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206947 n + A001906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052936.P17243071647576621735

namespace A052936

/-- `Δ[A206947(n)+A001906(n)]` -/
def P17243071647576621735.Spec : Prop :=
  ∀ n, P17243071647576621735.a n = A052936 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17243071647576621735.correct : P17243071647576621735.Spec := by
  sequence_tactic Tactics.common_recurrence [A052936] [A052936.P17243071647576621735.f1, A052936.P17243071647576621735.a, A052936.P6051842264916163521.a] [A001906, A001906.P15149022156944616941.a, A206947, A206947.P4565945519058978.a] {expansion := "canonical", numerator := [1, -3, 2], denominator := [1, -5, 5], common := [1, -8, 21, -20, 5], part := [1, -8, 21, -20, 5], cofactor := [1, -3, 1], base := 5, partial_sum := 0, terms := [[[0, 0], [1, -3, 1], [1, -5, 5], 0, 0, [2, 1, 2]], [[0, 0], [1, -3, 1], [1, -5, 5], 1, 0, [2, 1, 2]], [[0, 0, 0, 0, 0], [1, -8, 21, -20, 5], [1], 0, 0, [5, 1, 2, 3, 4]], [[0, 0, 0, 0, 0], [1, -8, 21, -20, 5], [1], 1, 0, [5, 1, 2, 3, 4]]]}

end A052936

/-! ## A052936.P6820129823988810722

`A088305(n)+Δ[A208736(n+1)]`
-/

namespace A052936.P6820129823988810722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n + (f1 (n + 1) - f1 n)

end

end A052936.P6820129823988810722

namespace A052936

/-- `A088305(n)+Δ[A208736(n+1)]` -/
def P6820129823988810722.Spec : Prop :=
  ∀ n, P6820129823988810722.a n = A052936 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6820129823988810722.correct : P6820129823988810722.Spec := by
  sequence_tactic Tactics.common_recurrence [A052936] [A052936.P6820129823988810722.f1, A052936.P6820129823988810722.a, A052936.P6051842264916163521.a] [A088305, A088305.P15158109030213123408.a, A208736, A208736.P12298099279390497602.a] {expansion := "canonical", numerator := [1, -3, 2], denominator := [1, -5, 5], common := [1, -8, 21, -20, 5], part := [1, -8, 21, -20, 5], cofactor := [1, -3, 1], base := 5, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 1], [1, -5, 5], 0, 0, [3, 1, 2]], [[0, 0, 0, 0, 0, 0], [1, -8, 21, -20, 5], [1], 1, 0, [6, 1, 2, 3, 4]], [[0, 0, 0, 0, 0, 0], [1, -8, 21, -20, 5], [1], 2, 0, [6, 1, 2, 3, 4]]]}

end A052936

/-! ## A052936.P16697547394444010192

`Δ[A178381(A004273(n))+A057427(n)]`
-/

namespace A052936.P16697547394444010192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178381 (A004273 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052936.P16697547394444010192

namespace A052936

/-- `Δ[A178381(A004273(n))+A057427(n)]` -/
def P16697547394444010192.Spec : Prop :=
  ∀ n, P16697547394444010192.a n = A052936 n

end A052936

/-! ## A052936.P10084847030981600510

`A081567(n)-(A206947(n)+A001906(n))`
-/

namespace A052936.P10084847030981600510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081567 n - (A206947 n + A001906 n)

end

end A052936.P10084847030981600510

namespace A052936

/-- `A081567(n)-(A206947(n)+A001906(n))` -/
def P10084847030981600510.Spec : Prop :=
  ∀ n, P10084847030981600510.a n = A052936 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10084847030981600510.correct : P10084847030981600510.Spec := by
  sequence_tactic Tactics.common_recurrence [A052936] [A052936.P10084847030981600510.a, A052936.P6051842264916163521.a] [A001906, A001906.P15149022156944616941.a, A081567, A081567.P17864537435507841872.a, A206947, A206947.P4565945519058978.a] {expansion := "canonical", numerator := [1, -3, 2], denominator := [1, -5, 5], common := [1, -8, 21, -20, 5], part := [1, -8, 21, -20, 5], cofactor := [1, -3, 1], base := 5, partial_sum := 0, terms := [[[0, 0], [1, -3, 1], [1, -5, 5], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 5], [1, -3, 1], 0, 0, [2, 1, 2]], [[0, 0, 0, 0, 0], [1, -8, 21, -20, 5], [1], 0, 0, [5, 1, 2, 3, 4]]]}

end A052936

/-! ## A052936.P14831193509251042159

`Δ[floor(A020876(n)/5)]`
-/

namespace A052936.P14831193509251042159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A020876 n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052936.P14831193509251042159

namespace A052936

/-- `Δ[floor(A020876(n)/5)]` -/
def P14831193509251042159.Spec : Prop :=
  ∀ n, P14831193509251042159.a n = A052936 n

end A052936

/-! ## A052936.P5196003938947532676

`ceil(A081567(n+1)/5)`
-/

namespace A052936.P5196003938947532676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081567 (n + 1) : ℚ) / 5⌉

end

end A052936.P5196003938947532676

namespace A052936

/-- `ceil(A081567(n+1)/5)` -/
def P5196003938947532676.Spec : Prop :=
  ∀ n, P5196003938947532676.a n = A052936 n

end A052936

/-! ## A052936.P633706329976820312

`2*A136775(n+1)-∑[A136775(n+1)]`
-/

namespace A052936.P633706329976820312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136775 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136775 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052936.P633706329976820312

namespace A052936

/-- `2*A136775(n+1)-∑[A136775(n+1)]` -/
def P633706329976820312.Spec : Prop :=
  ∀ n, P633706329976820312.a n = A052936 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P633706329976820312.correct : P633706329976820312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052936] [A052936.P633706329976820312.f1, A052936.P633706329976820312.a, A052936.P6051842264916163521.a] [A136775, A136775.P1216090559687480111.a]

end A052936

/-! ## A052936.P16888202883491879560

`A214582(A132209(n))`
-/

namespace A052936.P16888202883491879560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214582 (A132209 n).toNat

end

end A052936.P16888202883491879560

namespace A052936

/-- `A214582(A132209(n))` -/
def P16888202883491879560.Spec : Prop :=
  ∀ n, P16888202883491879560.a n = A052936 n

end A052936

/-!
# A052937: Expansion of (2-3*x-x^2)/((1-x)*(1-2*x-x^2)).

The programs for A052937, the canonical program `A052937.P9796831318337354493` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052937 has offset 0).

The definition of A052937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-3x-x^2)/(1-3x+x^2+x^3))` (program `A052937.P9796831318337354493`, by `A052937.P9796831318337354493.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052937.P9796831318337354493

`ogf((2-3x-x^2)/(1-3x+x^2+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052937

/-- `ogf((2-3x-x^2)/(1-3x+x^2+x^3))` -/
def P9796831318337354493.Spec : Prop :=
  ∀ n, P9796831318337354493.a n = A052937 n

theorem P9796831318337354493.correct : P9796831318337354493.Spec := by
  intro n
  simp only [A052937]

end A052937

/-! ## A052937.P3011131998201863016

`2*a(n-1)+a(n-2)-2` with `a(0)=2, a(1)=3`
-/

namespace A052937.P3011131998201863016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  2 * a (n - 1) + a (n - 2) - 2

end

end A052937.P3011131998201863016

namespace A052937

/-- `2*a(n-1)+a(n-2)-2` -/
def P3011131998201863016.Spec : Prop :=
  ∀ n, P3011131998201863016.a n = A052937 n

/-- Found by the tactic `generating_function`. -/
theorem P3011131998201863016.correct : P3011131998201863016.Spec := by
  sequence_tactic Tactics.generating_function [A052937] [A052937.P3011131998201863016.a, A052937.P9796831318337354493.a] [] {numerator := [2, -3, -1], denominator := [1, -3, 1, 1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052937

/-! ## A052937.P16637160800383818745

`A000129(n+1)+1`
-/

namespace A052937.P16637160800383818745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + 1

end

end A052937.P16637160800383818745

namespace A052937

/-- `A000129(n+1)+1` -/
def P16637160800383818745.Spec : Prop :=
  ∀ n, P16637160800383818745.a n = A052937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16637160800383818745.correct : P16637160800383818745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052937] [A052937.P16637160800383818745.a, A052937.P9796831318337354493.a] [A000129, A000129.P3563729298025900801.a]

end A052937

/-! ## A052937.P9259400565891840953

`∑[ogf((-2+3x+x^2)/(-1+2x+x^2))]`
-/

namespace A052937.P9259400565891840953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -1] [1, -2, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052937.P9259400565891840953

namespace A052937

/-- `∑[ogf((-2+3x+x^2)/(-1+2x+x^2))]` -/
def P9259400565891840953.Spec : Prop :=
  ∀ n, P9259400565891840953.a n = A052937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9259400565891840953.correct : P9259400565891840953.Spec := by
  sequence_tactic Tactics.common_recurrence [A052937] [A052937.P9259400565891840953.f1, A052937.P9259400565891840953.a, A052937.P9796831318337354493.a] [] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, 1, 1], common := [1, -3, 1, 1], part := [1, -2, -1], cofactor := [1], base := 3, partial_sum := 1, terms := [[[2, -3, -1], [1, -2, -1], [1], 0, 0, []]]}

end A052937

/-! ## A052937.P17521549761818396985

`a(n-2)+2*(a(n-1)-1)` with `a(0)=2, a(1)=3`
-/

namespace A052937.P17521549761818396985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 2) + 2 * (a (n - 1) - 1)

end

end A052937.P17521549761818396985

namespace A052937

/-- `a(n-2)+2*(a(n-1)-1)` -/
def P17521549761818396985.Spec : Prop :=
  ∀ n, P17521549761818396985.a n = A052937 n

/-- Found by the tactic `generating_function`. -/
theorem P17521549761818396985.correct : P17521549761818396985.Spec := by
  sequence_tactic Tactics.generating_function [A052937] [A052937.P17521549761818396985.a, A052937.P9796831318337354493.a] [] {numerator := [2, -3, -1], denominator := [1, -3, 1, 1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052937

/-! ## A052937.P7982577920753803086

`a(n-2)-2*(1-a(n-1))` with `a(0)=2, a(1)=3`
-/

namespace A052937.P7982577920753803086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 2) - 2 * (1 - a (n - 1))

end

end A052937.P7982577920753803086

namespace A052937

/-- `a(n-2)-2*(1-a(n-1))` -/
def P7982577920753803086.Spec : Prop :=
  ∀ n, P7982577920753803086.a n = A052937 n

/-- Found by the tactic `generating_function`. -/
theorem P7982577920753803086.correct : P7982577920753803086.Spec := by
  sequence_tactic Tactics.generating_function [A052937] [A052937.P7982577920753803086.a, A052937.P9796831318337354493.a] [] {numerator := [2, -3, -1], denominator := [1, -3, 1, 1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052937

/-! ## A052937.P1565745250782336870

`a(n-1)-2+a(n-1)+a(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A052937.P1565745250782336870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - 2 + (a (n - 1) + a (n - 2))

end

end A052937.P1565745250782336870

namespace A052937

/-- `a(n-1)-2+a(n-1)+a(n-2)` -/
def P1565745250782336870.Spec : Prop :=
  ∀ n, P1565745250782336870.a n = A052937 n

/-- Found by the tactic `generating_function`. -/
theorem P1565745250782336870.correct : P1565745250782336870.Spec := by
  sequence_tactic Tactics.generating_function [A052937] [A052937.P1565745250782336870.a, A052937.P9796831318337354493.a] [] {numerator := [2, -3, -1], denominator := [1, -3, 1, 1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052937

/-! ## A052937.P8022779717341635191

`a(n-1)-(2-a(n-1)-a(n-2))` with `a(0)=2, a(1)=3`
-/

namespace A052937.P8022779717341635191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - (2 - a (n - 1) - a (n - 2))

end

end A052937.P8022779717341635191

namespace A052937

/-- `a(n-1)-(2-a(n-1)-a(n-2))` -/
def P8022779717341635191.Spec : Prop :=
  ∀ n, P8022779717341635191.a n = A052937 n

/-- Found by the tactic `generating_function`. -/
theorem P8022779717341635191.correct : P8022779717341635191.Spec := by
  sequence_tactic Tactics.generating_function [A052937] [A052937.P8022779717341635191.a, A052937.P9796831318337354493.a] [] {numerator := [2, -3, -1], denominator := [1, -3, 1, 1], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052937

/-! ## A052937.P1539430089290608842

`A174191(n+1)`
-/

namespace A052937.P1539430089290608842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174191 (n + 1)

end

end A052937.P1539430089290608842

namespace A052937

/-- `A174191(n+1)` -/
def P1539430089290608842.Spec : Prop :=
  ∀ n, P1539430089290608842.a n = A052937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1539430089290608842.correct : P1539430089290608842.Spec := by
  sequence_tactic Tactics.common_recurrence [A052937] [A052937.P1539430089290608842.a, A052937.P9796831318337354493.a] [A174191, A174191.P2126176400558335772.a] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, 1, 1], common := [1, -3, 1, 1], part := [1, -3, 1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -1, -2], [1, -3, 1, 1], [1], 1, 0, []]]}

end A052937

/-! ## A052937.P9235471231510898352

`xor(1, A114647(n))`
-/

namespace A052937.P9235471231510898352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A114647 n)

end

end A052937.P9235471231510898352

namespace A052937

/-- `xor(1, A114647(n))` -/
def P9235471231510898352.Spec : Prop :=
  ∀ n, P9235471231510898352.a n = A052937 n

end A052937

/-! ## A052937.P7135806713761465471

`abs(A077985(n))+1`
-/

namespace A052937.P7135806713761465471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A077985 n| + 1

end

end A052937.P7135806713761465471

namespace A052937

/-- `abs(A077985(n))+1` -/
def P7135806713761465471.Spec : Prop :=
  ∀ n, P7135806713761465471.a n = A052937 n

end A052937

/-! ## A052937.P14727850207649631485

`∑[A001333(n)]+1`
-/

namespace A052937.P14727850207649631485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052937.P14727850207649631485

namespace A052937

/-- `∑[A001333(n)]+1` -/
def P14727850207649631485.Spec : Prop :=
  ∀ n, P14727850207649631485.a n = A052937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14727850207649631485.correct : P14727850207649631485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052937] [A052937.P14727850207649631485.f1, A052937.P14727850207649631485.a, A052937.P9796831318337354493.a] [A001333, A001333.P7655660048620087713.a]

end A052937

/-! ## A052937.P15935588094626857858

`A215928(n+1)+1`
-/

namespace A052937.P15935588094626857858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 1) + 1

end

end A052937.P15935588094626857858

namespace A052937

/-- `A215928(n+1)+1` -/
def P15935588094626857858.Spec : Prop :=
  ∀ n, P15935588094626857858.a n = A052937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15935588094626857858.correct : P15935588094626857858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052937] [A052937.P15935588094626857858.a, A052937.P9796831318337354493.a] [A215928, A215928.P9292469542158918024.a]

end A052937

/-! ## A052937.P1027904516637826738

`1-A176981(n+2)`
-/

namespace A052937.P1027904516637826738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A176981 (n + 2)

end

end A052937.P1027904516637826738

namespace A052937

/-- `1-A176981(n+2)` -/
def P1027904516637826738.Spec : Prop :=
  ∀ n, P1027904516637826738.a n = A052937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1027904516637826738.correct : P1027904516637826738.Spec := by
  sequence_tactic Tactics.common_recurrence [A052937] [A052937.P1027904516637826738.a, A052937.P9796831318337354493.a] [A176981, A176981.P6976193817335462170.a] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, 1, 1], common := [1, -3, 1, 1], part := [1, -3, 1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2, -2], [1, -2, -1], [1, -1], 2, 0, []]]}

end A052937

/-! ## A052937.P11945289974102867055

`A209971(n+1)-n`
-/

namespace A052937.P11945289974102867055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209971 (n + 1) - (n : ℤ)

end

end A052937.P11945289974102867055

namespace A052937

/-- `A209971(n+1)-n` -/
def P11945289974102867055.Spec : Prop :=
  ∀ n, P11945289974102867055.a n = A052937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11945289974102867055.correct : P11945289974102867055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052937] [A052937.P11945289974102867055.a, A052937.P9796831318337354493.a] [A209971, A209971.P2063977723074773376.a, A000129, A000129.P3563729298025900801.a]

end A052937

/-! ## A052937.P11161622189420201138

`2*A307465(n)+n`
-/

namespace A052937.P11161622189420201138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A307465 n + (n : ℤ)

end

end A052937.P11161622189420201138

namespace A052937

/-- `2*A307465(n)+n` -/
def P11161622189420201138.Spec : Prop :=
  ∀ n, P11161622189420201138.a n = A052937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11161622189420201138.correct : P11161622189420201138.Spec := by
  sequence_tactic Tactics.common_recurrence [A052937] [A052937.P11161622189420201138.a, A052937.P9796831318337354493.a] [A307465, A307465.P5722048788360815158.a] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, 1, 1], common := [1, -7, 17, -15, -1, 7, -1, -1], part := [1, -7, 17, -15, -1, 7, -1, -1], cofactor := [1, -4, 4, 0, -1], base := 7, partial_sum := 0, terms := [[[1, -3, 2, 1], [1, -4, 4, 0, -1], [1, -3, 1, 1], 0, 0, []]]}

end A052937

/-! ## A052937.P1303023856757862927

`2*A100131(n)-n`
-/

namespace A052937.P1303023856757862927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100131 n - (n : ℤ)

end

end A052937.P1303023856757862927

namespace A052937

/-- `2*A100131(n)-n` -/
def P1303023856757862927.Spec : Prop :=
  ∀ n, P1303023856757862927.a n = A052937 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1303023856757862927.correct : P1303023856757862927.Spec := by
  sequence_tactic Tactics.common_recurrence [A052937] [A052937.P1303023856757862927.a, A052937.P9796831318337354493.a] [A100131, A100131.P2554973005229394950.a] {expansion := "canonical", numerator := [2, -3, -1], denominator := [1, -3, 1, 1], common := [1, -7, 17, -15, -1, 7, -1, -1], part := [1, -7, 17, -15, -1, 7, -1, -1], cofactor := [1, -4, 4, 0, -1], base := 7, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -4, 4, 0, -1], [1, -3, 1, 1], 0, 0, [4, 1, 2, 4]]]}

end A052937

/-! ## A052937.P6244613944280133133

`∑[abs(A123335(n))]+1`
-/

namespace A052937.P6244613944280133133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123335 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052937.P6244613944280133133

namespace A052937

/-- `∑[abs(A123335(n))]+1` -/
def P6244613944280133133.Spec : Prop :=
  ∀ n, P6244613944280133133.a n = A052937 n

end A052937

/-! ## A052937.P10765891637497977243

`record[A174191(abs(1-n))]`
-/

namespace A052937.P10765891637497977243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174191 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052937.P10765891637497977243

namespace A052937

/-- `record[A174191(abs(1-n))]` -/
def P10765891637497977243.Spec : Prop :=
  ∀ n, P10765891637497977243.a n = A052937 n

end A052937

/-! ## A052937.P16302323122430044151

`A002965(2*(n+1))+1`
-/

namespace A052937.P16302323122430044151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (2 * (n + 1)) + 1

end

end A052937.P16302323122430044151

namespace A052937

/-- `A002965(2*(n+1))+1` -/
def P16302323122430044151.Spec : Prop :=
  ∀ n, P16302323122430044151.a n = A052937 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16302323122430044151.correct : P16302323122430044151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052937] [A052937.P16302323122430044151.a, A052937.P9796831318337354493.a] [A002965, A002965.P15097078351005189053.a]

end A052937

/-!
# A052938: Expansion of (1 + 2*x - 2*x^2)/( (1+x)*(1-x)^2 ).

The programs for A052938, the canonical program `A052938.P15385682642359846143` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052938 has offset 0).

The definition of A052938 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-2x^2)/(1-x-x^2+x^3))` (program `A052938.P15385682642359846143`, by `A052938.P15385682642359846143.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052938.P15385682642359846143

`ogf((1+2x-2x^2)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052938

/-- `ogf((1+2x-2x^2)/(1-x-x^2+x^3))` -/
def P15385682642359846143.Spec : Prop :=
  ∀ n, P15385682642359846143.a n = A052938 n

theorem P15385682642359846143.correct : P15385682642359846143.Spec := by
  intro n
  simp only [A052938]

end A052938

/-! ## A052938.P9718911551015459087

`(2*n+7-3*(-1)^n)/4`
-/

namespace A052938.P9718911551015459087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 7 : ℤ) - 3 * (-1) ^ n : ℚ) / 4

end

end A052938.P9718911551015459087

namespace A052938

/-- `(2*n+7-3*(-1)^n)/4` -/
def P9718911551015459087.Spec : Prop :=
  ∀ n, P9718911551015459087.a n = (A052938 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9718911551015459087.correct : P9718911551015459087.Spec := by
  sequence_tactic Tactics.generating_function [A052938] [A052938.P9718911551015459087.a, A052938.P15385682642359846143.a] [] {numerator := [1, 2, -2], denominator := [1, -1, -1, 1], expansion := "canonical", features := []}

end A052938

/-! ## A052938.P17146244666717471882

`A060762(n+1)-1`
-/

namespace A052938.P17146244666717471882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060762 (n + 1) - 1

end

end A052938.P17146244666717471882

namespace A052938

/-- `A060762(n+1)-1` -/
def P17146244666717471882.Spec : Prop :=
  ∀ n, P17146244666717471882.a n = A052938 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17146244666717471882.correct : P17146244666717471882.Spec := by
  sequence_tactic Tactics.common_recurrence [A052938] [A052938.P17146244666717471882.a, A052938.P15385682642359846143.a] [A060762, A060762.P1628905812398900479.a] {expansion := "canonical", numerator := [1, 2, -2], denominator := [1, -1, -1, 1], common := [1, -1, -1, 1], part := [1, -1, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -1, -1, 1], [1], 1, 1, [3, 1, 2, 3]]]}

end A052938

/-! ## A052938.P17346374168618834955

`A109613(n+2)-A084964(n)`
-/

namespace A052938.P17346374168618834955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (n + 2) - A084964 n

end

end A052938.P17346374168618834955

namespace A052938

/-- `A109613(n+2)-A084964(n)` -/
def P17346374168618834955.Spec : Prop :=
  ∀ n, P17346374168618834955.a n = A052938 n

end A052938

/-! ## A052938.P3156502007619956031

`A035106(n+3)-A035106(n+2)`
-/

namespace A052938.P3156502007619956031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035106 (n + 3) - A035106 (n + 2)

end

end A052938.P3156502007619956031

namespace A052938

/-- `A035106(n+3)-A035106(n+2)` -/
def P3156502007619956031.Spec : Prop :=
  ∀ n, P3156502007619956031.a n = A052938 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3156502007619956031.correct : P3156502007619956031.Spec := by
  sequence_tactic Tactics.common_recurrence [A052938] [A052938.P3156502007619956031.a, A052938.P15385682642359846143.a] [A035106, A035106.P14055912743405885915.a] {expansion := "canonical", numerator := [1, 2, -2], denominator := [1, -1, -1, 1], common := [1, -3, 1, 5, -5, -1, 3, -1], part := [1, -3, 1, 5, -5, -1, 3, -1], cofactor := [1, -2, 0, 2, -1], base := 7, partial_sum := 0, terms := [[[1, 0, -1, 2, -1], [1, -2, 0, 2, -1], [1, -1, -1, 1], 2, 1, []], [[1, 0, -1, 2, -1], [1, -2, 0, 2, -1], [1, -1, -1, 1], 3, 1, []]]}

end A052938

/-! ## A052938.P13911649186398485253

`1+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A052938.P13911649186398485253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 + a (n - 2)

end

end A052938.P13911649186398485253

namespace A052938

/-- `1+a(n-2)` -/
def P13911649186398485253.Spec : Prop :=
  ∀ n, (P13911649186398485253.a n : ℤ) = A052938 n

/-- Found by the tactic `generating_function`. -/
theorem P13911649186398485253.correct : P13911649186398485253.Spec := by
  sequence_tactic Tactics.generating_function [A052938] [A052938.P13911649186398485253.a, A052938.P15385682642359846143.a] [] {numerator := [1, 2, -2], denominator := [1, -1, -1, 1], expansion := "canonical", seeds := 2, shifts := [2], features := []}

end A052938

/-! ## A052938.P6572079288807866111

`ceil(xor(1, n+3)/2)`
-/

namespace A052938.P6572079288807866111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (n + 3) : ℚ) / 2⌉

end

end A052938.P6572079288807866111

namespace A052938

/-- `ceil(xor(1, n+3)/2)` -/
def P6572079288807866111.Spec : Prop :=
  ∀ n, P6572079288807866111.a n = A052938 n

end A052938

/-! ## A052938.P2274929702320636343

`round(xor(1, n+3)/2)`
-/

namespace A052938.P2274929702320636343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (n + 3) : ℚ) / 2)

end

end A052938.P2274929702320636343

namespace A052938

/-- `round(xor(1, n+3)/2)` -/
def P2274929702320636343.Spec : Prop :=
  ∀ n, P2274929702320636343.a n = A052938 n

end A052938

/-! ## A052938.P8173488348674589410

`∑[gcd(2, n)]-xor(1, n)`
-/

namespace A052938.P8173488348674589410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.xor 1 n : ℤ)

end

end A052938.P8173488348674589410

namespace A052938

/-- `∑[gcd(2, n)]-xor(1, n)` -/
def P8173488348674589410.Spec : Prop :=
  ∀ n, P8173488348674589410.a n = A052938 n

end A052938

/-! ## A052938.P1943643100220326746

`round(cosh(log(xor(1, n+3))))`
-/

namespace A052938.P1943643100220326746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (Nat.xor 1 (n + 3) : ℝ)))

end

end A052938.P1943643100220326746

namespace A052938

/-- `round(cosh(log(xor(1, n+3))))` -/
def P1943643100220326746.Spec : Prop :=
  ∀ n, P1943643100220326746.a n = A052938 n

end A052938

/-! ## A052938.P6164741472442109146

`ceil(sinh(log(xor(1, n+3))))`
-/

namespace A052938.P6164741472442109146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sinh (Real.log (Nat.xor 1 (n + 3) : ℝ))⌉

end

end A052938.P6164741472442109146

namespace A052938

/-- `ceil(sinh(log(xor(1, n+3))))` -/
def P6164741472442109146.Spec : Prop :=
  ∀ n, P6164741472442109146.a n = A052938 n

end A052938

/-! ## A052938.P5262034776949531629

`∑[1-a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A052938.P5262034776949531629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052938.P5262034776949531629

namespace A052938

/-- `∑[1-a(n-1)]` -/
def P5262034776949531629.Spec : Prop :=
  ∀ n, P5262034776949531629.a n = A052938 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5262034776949531629.correct : P5262034776949531629.Spec := by
  sequence_tactic Tactics.keepers_merged [A052938] [A052938.P5262034776949531629.f1, A052938.P5262034776949531629.a, A052938.P15385682642359846143.a] []

end A052938

/-! ## A052938.P3155948557088151172

`3-(a(n-1)-n)` with `a(0)=1`
-/

namespace A052938.P3155948557088151172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 - (a (n - 1) - (n : ℤ))

end

end A052938.P3155948557088151172

namespace A052938

/-- `3-(a(n-1)-n)` -/
def P3155948557088151172.Spec : Prop :=
  ∀ n, P3155948557088151172.a n = A052938 n

/-- Found by the tactic `generating_function`. -/
theorem P3155948557088151172.correct : P3155948557088151172.Spec := by
  sequence_tactic Tactics.generating_function [A052938] [A052938.P3155948557088151172.a, A052938.P15385682642359846143.a] [] {numerator := [1, 2, -2], denominator := [1, -1, -1, 1], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A052938

/-! ## A052938.P6606265890796466253

`ceil(∑[n+1]/or(1, n))`
-/

namespace A052938.P6606265890796466253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Nat.lor 1 n : ℚ)⌉

end

end A052938.P6606265890796466253

namespace A052938

/-- `ceil(∑[n+1]/or(1, n))` -/
def P6606265890796466253.Spec : Prop :=
  ∀ n, P6606265890796466253.a n = A052938 n

end A052938

/-! ## A052938.P13959381651117652501

`∑[∑[ogf((1+2x-2x^2)/(1+x))]]`
-/

namespace A052938.P13959381651117652501
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052938.P13959381651117652501

namespace A052938

/-- `∑[∑[ogf((1+2x-2x^2)/(1+x))]]` -/
def P13959381651117652501.Spec : Prop :=
  ∀ n, P13959381651117652501.a n = A052938 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13959381651117652501.correct : P13959381651117652501.Spec := by
  sequence_tactic Tactics.keepers_merged [A052938] [A052938.P13959381651117652501.f2, A052938.P13959381651117652501.f1, A052938.P13959381651117652501.a, A052938.P15385682642359846143.a] []

end A052938

/-! ## A052938.P6557657697344181652

`floor((xor(1, n+1)+3)/2)`
-/

namespace A052938.P6557657697344181652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (n + 1) + 3 : ℚ) / 2⌋

end

end A052938.P6557657697344181652

namespace A052938

/-- `floor((xor(1, n+1)+3)/2)` -/
def P6557657697344181652.Spec : Prop :=
  ∀ n, P6557657697344181652.a n = A052938 n

end A052938

/-! ## A052938.P7625554351708798082

`∑[3*n%2-1]+2`
-/

namespace A052938.P7625554351708798082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * (n % 2) : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A052938.P7625554351708798082

namespace A052938

/-- `∑[3*n%2-1]+2` -/
def P7625554351708798082.Spec : Prop :=
  ∀ n, P7625554351708798082.a n = A052938 n

/-- Found by the tactic `generating_function`. -/
theorem P7625554351708798082.correct : P7625554351708798082.Spec := by
  sequence_tactic Tactics.generating_function [A052938] [A052938.P7625554351708798082.f1, A052938.P7625554351708798082.a, A052938.P15385682642359846143.a] [] {numerator := [1, 2, -2], denominator := [1, -1, -1, 1], expansion := "canonical", features := ["sum"]}

end A052938

/-! ## A052938.P12320245986796643143

`lcm(2, Δ[lcm(2, n+3)])/2`
-/

namespace A052938.P12320245986796643143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 2

end

end A052938.P12320245986796643143

namespace A052938

/-- `lcm(2, Δ[lcm(2, n+3)])/2` -/
def P12320245986796643143.Spec : Prop :=
  ∀ n, P12320245986796643143.a n = (A052938 n : ℚ)

end A052938

/-! ## A052938.P5779547873582492135

`or(1, n+1)-floor(n/2)`
-/

namespace A052938.P5779547873582492135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) : ℤ) - ⌊(n : ℚ) / 2⌋

end

end A052938.P5779547873582492135

namespace A052938

/-- `or(1, n+1)-floor(n/2)` -/
def P5779547873582492135.Spec : Prop :=
  ∀ n, P5779547873582492135.a n = A052938 n

end A052938

/-! ## A052938.P8482529823193151059

`ceil(and(1, n)+(n+2)/2)`
-/

namespace A052938.P8482529823193151059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 1 n : ℚ) + (n + 2 : ℚ) / 2⌉

end

end A052938.P8482529823193151059

namespace A052938

/-- `ceil(and(1, n)+(n+2)/2)` -/
def P8482529823193151059.Spec : Prop :=
  ∀ n, P8482529823193151059.a n = A052938 n

end A052938

/-!
# A052939: Expansion of (1-x)*(1+x)/(1-3*x-x^2+2*x^3).

The programs for A052939, the canonical program `A052939.P13017272327102901285` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052939 has offset 0).

The definition of A052939 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-3x-x^2+2x^3))` (program `A052939.P13017272327102901285`, by `A052939.P13017272327102901285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052939.P13017272327102901285

`ogf((1-x^2)/(1-3x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052939

/-- `ogf((1-x^2)/(1-3x-x^2+2x^3))` -/
def P13017272327102901285.Spec : Prop :=
  ∀ n, P13017272327102901285.a n = A052939 n

theorem P13017272327102901285.correct : P13017272327102901285.Spec := by
  intro n
  simp only [A052939]

end A052939

/-! ## A052939.P13340369242629346479

`3*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A052939.P13340369242629346479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  3 * a (n - 1) + a (n - 2) - 2 * a (n - 3)

end

end A052939.P13340369242629346479

namespace A052939

/-- `3*a(n-1)+a(n-2)-2*a(n-3)` -/
def P13340369242629346479.Spec : Prop :=
  ∀ n, P13340369242629346479.a n = A052939 n

/-- Found by the tactic `generating_function`. -/
theorem P13340369242629346479.correct : P13340369242629346479.Spec := by
  sequence_tactic Tactics.generating_function [A052939] [A052939.P13340369242629346479.a, A052939.P13017272327102901285.a] [] {numerator := [1, 0, -1], denominator := [1, -3, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052939

/-! ## A052939.P406462523887972991

`A019481(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A052939.P406462523887972991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019481 (n - 1) - a (n - 1)

end

end A052939.P406462523887972991

namespace A052939

/-- `A019481(n-1)-a(n-1)` -/
def P406462523887972991.Spec : Prop :=
  ∀ n, P406462523887972991.a n = A052939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P406462523887972991.correct : P406462523887972991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052939] [A052939.P406462523887972991.a, A052939.P13017272327102901285.a] [A019481, A019481.P15282223044704217942.a]

end A052939

/-! ## A052939.P449316800642866547

`(A100059(n+1)+A052550(n))/2`
-/

namespace A052939.P449316800642866547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100059 (n + 1) + A052550 n : ℚ) / 2

end

end A052939.P449316800642866547

namespace A052939

/-- `(A100059(n+1)+A052550(n))/2` -/
def P449316800642866547.Spec : Prop :=
  ∀ n, P449316800642866547.a n = (A052939 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P449316800642866547.correct : P449316800642866547.Spec := by
  sequence_tactic Tactics.common_recurrence [A052939] [A052939.P449316800642866547.a, A052939.P13017272327102901285.a] [A052550, A052550.P7304336276943108275.a, A100059, A100059.P1717465946971346680.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 0, 0, []], [[0, 0, 0], [1, -3, -1, 2], [1], 1, 1, [3, 1, 2, 3]]]}

end A052939

/-! ## A052939.P3093798701155475522

`(A019481(n)-A100058(n))/3`
-/

namespace A052939.P3093798701155475522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019481 n - A100058 n : ℚ) / 3

end

end A052939.P3093798701155475522

namespace A052939

/-- `(A019481(n)-A100058(n))/3` -/
def P3093798701155475522.Spec : Prop :=
  ∀ n, P3093798701155475522.a n = (A052939 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3093798701155475522.correct : P3093798701155475522.Spec := by
  sequence_tactic Tactics.common_recurrence [A052939] [A052939.P3093798701155475522.a, A052939.P13017272327102901285.a] [A019481, A019481.P15282223044704217942.a, A100058, A100058.P8347065271442415847.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, -1, 2], [1], 0, 0, [3, 1, 2, 3]], [[1], [1, -3, -1, 2], [1], 0, 0, []]]}

end A052939

/-! ## A052939.P9045818321943525840

`(A052550(n)+Δ[A052911(n)])/2`
-/

namespace A052939.P9045818321943525840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052550 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A052939.P9045818321943525840

namespace A052939

/-- `(A052550(n)+Δ[A052911(n)])/2` -/
def P9045818321943525840.Spec : Prop :=
  ∀ n, P9045818321943525840.a n = (A052939 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9045818321943525840.correct : P9045818321943525840.Spec := by
  sequence_tactic Tactics.common_recurrence [A052939] [A052939.P9045818321943525840.f1, A052939.P9045818321943525840.a, A052939.P13017272327102901285.a] [A052550, A052550.P7304336276943108275.a, A052911, A052911.P17183817005748457731.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -3, -1, 2], [1], 0, 0, []], [[1, -1], [1, -3, -1, 2], [1], 0, 0, []], [[1, -1], [1, -3, -1, 2], [1], 1, 0, []]]}

end A052939

/-! ## A052939.P172133461215243263

`A019481(n)-(A052911(n+1)+A052911(n))`
-/

namespace A052939.P172133461215243263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019481 n - (A052911 (n + 1) + A052911 n)

end

end A052939.P172133461215243263

namespace A052939

/-- `A019481(n)-(A052911(n+1)+A052911(n))` -/
def P172133461215243263.Spec : Prop :=
  ∀ n, P172133461215243263.a n = A052939 n

/-- Found by the tactic `common_recurrence`. -/
theorem P172133461215243263.correct : P172133461215243263.Spec := by
  sequence_tactic Tactics.common_recurrence [A052939] [A052939.P172133461215243263.a, A052939.P13017272327102901285.a] [A019481, A019481.P15282223044704217942.a, A052911, A052911.P17183817005748457731.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, -1, 2], [1], 0, 0, [3, 1, 2, 3]], [[1, -1], [1, -3, -1, 2], [1], 0, 0, []], [[1, -1], [1, -3, -1, 2], [1], 1, 0, []]]}

end A052939

/-! ## A052939.P9304106462944741162

`A052550(n+1)+A052550(n+2)-A019481(n)`
-/

namespace A052939.P9304106462944741162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052550 (n + 1) + (A052550 (n + 2) - A019481 n)

end

end A052939.P9304106462944741162

namespace A052939

/-- `A052550(n+1)+A052550(n+2)-A019481(n)` -/
def P9304106462944741162.Spec : Prop :=
  ∀ n, P9304106462944741162.a n = A052939 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9304106462944741162.correct : P9304106462944741162.Spec := by
  sequence_tactic Tactics.common_recurrence [A052939] [A052939.P9304106462944741162.a, A052939.P13017272327102901285.a] [A019481, A019481.P15282223044704217942.a, A052550, A052550.P7304336276943108275.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -3, -1, 2], common := [1, -3, -1, 2], part := [1, -3, -1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, -1, 2], [1], 0, 0, [3, 1, 2, 3]], [[1, -2], [1, -3, -1, 2], [1], 1, 0, []], [[1, -2], [1, -3, -1, 2], [1], 2, 0, []]]}

end A052939

/-!
# A052940: a(0) = 1; a(n) = 3*2^n - 1, for n > 0.

The programs for A052940, the canonical program `A052940.P7058618808239715527` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052940 has offset 0).

The definition of A052940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052940.P16256051577198382789

`ogf((1+2x-2x^2)/(1-3x+2x^2))`
-/

namespace A052940.P16256051577198382789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -3, 2] n

end

end A052940.P16256051577198382789

namespace A052940

/-- `ogf((1+2x-2x^2)/(1-3x+2x^2))` -/
def P16256051577198382789.Spec : Prop :=
  ∀ n, P16256051577198382789.a n = A052940 n

/-- Found by the tactic `generating_function`. -/
theorem P16256051577198382789.correct : P16256051577198382789.Spec := by
  sequence_tactic Tactics.generating_function [A052940] [A052940.P16256051577198382789.a, A052940.P7058618808239715527.a] [] {numerator := [1, 2, -2], denominator := [1, -3, 2], expansion := "program", seeds := 3, shifts := [1, 2], features := []}

end A052940

/-! ## A052940.P7058618808239715527

`3*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=5, a(2)=11`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052940

/-- `3*a(n-1)-2*a(n-2)` -/
def P7058618808239715527.Spec : Prop :=
  ∀ n, P7058618808239715527.a n = A052940 n

theorem P7058618808239715527.correct : P7058618808239715527.Spec := by
  intro n
  simp only [A052940]

end A052940

/-! ## A052940.P2570711643352150824

`or(1, 3*2^n-2)`
-/

namespace A052940.P2570711643352150824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((3 * 2 ^ n : ℤ) - 2)

end

end A052940.P2570711643352150824

namespace A052940

/-- `or(1, 3*2^n-2)` -/
def P2570711643352150824.Spec : Prop :=
  ∀ n, P2570711643352150824.a n = A052940 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P2570711643352150824.correct : P2570711643352150824.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052940] [A052940.P2570711643352150824.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P2284939000336434108

`or(1, lcm(3, 2^n))-2`
-/

namespace A052940.P2284939000336434108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (Nat.lcm 3 (2 ^ n)) : ℤ) - 2

end

end A052940.P2284939000336434108

namespace A052940

/-- `or(1, lcm(3, 2^n))-2` -/
def P2284939000336434108.Spec : Prop :=
  ∀ n, P2284939000336434108.a n = A052940 n

end A052940

/-! ## A052940.P1713488620025794231

`1+2*a(n-1)` with `a(0)=1, a(1)=5`
-/

namespace A052940.P1713488620025794231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  1 + 2 * a (n - 1)

end

end A052940.P1713488620025794231

namespace A052940

/-- `1+2*a(n-1)` -/
def P1713488620025794231.Spec : Prop :=
  ∀ n, (P1713488620025794231.a n : ℤ) = A052940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1713488620025794231.correct : P1713488620025794231.Spec := by
  sequence_tactic Tactics.keepers_merged [A052940] [A052940.P1713488620025794231.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P4106378106833482525

`lcm(2, a(n-1))+1` with `a(0)=1, a(1)=5`
-/

namespace A052940.P4106378106833482525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 1

end

end A052940.P4106378106833482525

namespace A052940

/-- `lcm(2, a(n-1))+1` -/
def P4106378106833482525.Spec : Prop :=
  ∀ n, (P4106378106833482525.a n : ℤ) = A052940 n

end A052940

/-! ## A052940.P652995745107445875

`xor(1, 2*a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A052940.P652995745107445875
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A052940.P652995745107445875

namespace A052940

/-- `xor(1, 2*a(n-1))` -/
def P652995745107445875.Spec : Prop :=
  ∀ n, (P652995745107445875.a n : ℤ) = A052940 n

end A052940

/-! ## A052940.P16099370763526070690

`∑[2*a(n-1)]` with `a(0)=1, a(1)=4, a(2)=6`
-/

namespace A052940.P16099370763526070690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 6] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052940.P16099370763526070690

namespace A052940

/-- `∑[2*a(n-1)]` -/
def P16099370763526070690.Spec : Prop :=
  ∀ n, (P16099370763526070690.a n : ℤ) = A052940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16099370763526070690.correct : P16099370763526070690.Spec := by
  sequence_tactic Tactics.keepers_merged [A052940] [A052940.P16099370763526070690.f1, A052940.P16099370763526070690.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P18037907155661185289

`3-2*(1-a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A052940.P18037907155661185289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  3 - 2 * (1 - a (n - 1))

end

end A052940.P18037907155661185289

namespace A052940

/-- `3-2*(1-a(n-1))` -/
def P18037907155661185289.Spec : Prop :=
  ∀ n, P18037907155661185289.a n = A052940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18037907155661185289.correct : P18037907155661185289.Spec := by
  sequence_tactic Tactics.keepers_merged [A052940] [A052940.P18037907155661185289.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P204697893845756202

`a(n-1)+1+a(n-1)` with `a(0)=1, a(1)=5`
-/

namespace A052940.P204697893845756202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) + (1 + a (n - 1))

end

end A052940.P204697893845756202

namespace A052940

/-- `a(n-1)+1+a(n-1)` -/
def P204697893845756202.Spec : Prop :=
  ∀ n, (P204697893845756202.a n : ℤ) = A052940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P204697893845756202.correct : P204697893845756202.Spec := by
  sequence_tactic Tactics.keepers_merged [A052940] [A052940.P204697893845756202.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P4561675001652188822

`2-floor(1-a(n-1)-a(n-1))` with `a(0)=1, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A052940.P4561675001652188822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 - (1 - a (n - 1) - a (n - 1))

end

end A052940.P4561675001652188822

namespace A052940

/-- `2-floor(1-a(n-1)-a(n-1))` -/
def P4561675001652188822.Spec : Prop :=
  ∀ n, P4561675001652188822.a n = A052940 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4561675001652188822.correct : P4561675001652188822.Spec := by
  sequence_tactic Tactics.keepers_merged [A052940] [A052940.P4561675001652188822.a, A052940.P7058618808239715527.a] []

end A052940

/-! ## A052940.P14844084135874082313

`3-(2%a(n-1)-a(n-1)-a(n-1))` with `a(0)=1`
-/

namespace A052940.P14844084135874082313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 - (Int.tmod 2 (a (n - 1)) - a (n - 1) - a (n - 1))

end

end A052940.P14844084135874082313

namespace A052940

/-- `3-(2%a(n-1)-a(n-1)-a(n-1))` -/
def P14844084135874082313.Spec : Prop :=
  ∀ n, P14844084135874082313.a n = A052940 n

end A052940

/-! ## A052940.P12127314274889192049

`∑[A058764(n)]-1`
-/

namespace A052940.P12127314274889192049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A052940.P12127314274889192049

namespace A052940

/-- `∑[A058764(n)]-1` -/
def P12127314274889192049.Spec : Prop :=
  ∀ n, P12127314274889192049.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12127314274889192049.correct : P12127314274889192049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P12127314274889192049.f1, A052940.P12127314274889192049.a, A052940.P7058618808239715527.a] [A058764, A058764.P7242570610008364563.a]

end A052940

/-! ## A052940.P11284683988440601253

`∑[A290114(n)]+n`
-/

namespace A052940.P11284683988440601253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290114 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A052940.P11284683988440601253

namespace A052940

/-- `∑[A290114(n)]+n` -/
def P11284683988440601253.Spec : Prop :=
  ∀ n, P11284683988440601253.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11284683988440601253.correct : P11284683988440601253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P11284683988440601253.f1, A052940.P11284683988440601253.a, A052940.P7058618808239715527.a] [A290114, A290114.P18261043994628863072.a]

end A052940

/-! ## A052940.P7460496923405705569

`A111286(n+2)-1`
-/

namespace A052940.P7460496923405705569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111286 (n + 2) - 1

end

end A052940.P7460496923405705569

namespace A052940

/-- `A111286(n+2)-1` -/
def P7460496923405705569.Spec : Prop :=
  ∀ n, P7460496923405705569.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7460496923405705569.correct : P7460496923405705569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P7460496923405705569.a, A052940.P7058618808239715527.a] [A111286, A111286.P3549598627187142190.a]

end A052940

/-! ## A052940.P4078961760256889949

`2*A055010(n)+1`
-/

namespace A052940.P4078961760256889949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055010 n + 1

end

end A052940.P4078961760256889949

namespace A052940

/-- `2*A055010(n)+1` -/
def P4078961760256889949.Spec : Prop :=
  ∀ n, P4078961760256889949.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4078961760256889949.correct : P4078961760256889949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P4078961760256889949.a, A052940.P7058618808239715527.a] [A055010, A055010.P5809687151668349460.a]

end A052940

/-! ## A052940.P10913897213830719587

`2*A003945(n)-1`
-/

namespace A052940.P10913897213830719587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003945 n - 1

end

end A052940.P10913897213830719587

namespace A052940

/-- `2*A003945(n)-1` -/
def P10913897213830719587.Spec : Prop :=
  ∀ n, P10913897213830719587.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10913897213830719587.correct : P10913897213830719587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P10913897213830719587.a, A052940.P7058618808239715527.a] [A003945, A003945.P12788170286662564492.a]

end A052940

/-! ## A052940.P11660359719366580851

`A385396(4*n+2)`
-/

namespace A052940.P11660359719366580851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (4 * n + 2)

end

end A052940.P11660359719366580851

namespace A052940

/-- `A385396(4*n+2)` -/
def P11660359719366580851.Spec : Prop :=
  ∀ n, P11660359719366580851.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11660359719366580851.correct : P11660359719366580851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P11660359719366580851.a, A052940.P7058618808239715527.a] [A385396, A385396.P3098394090964017503.a]

end A052940

/-! ## A052940.P10938517089021700902

`A146529(n+1)-7`
-/

namespace A052940.P10938517089021700902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146529 (n + 1) - 7

end

end A052940.P10938517089021700902

namespace A052940

/-- `A146529(n+1)-7` -/
def P10938517089021700902.Spec : Prop :=
  ∀ n, P10938517089021700902.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10938517089021700902.correct : P10938517089021700902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P10938517089021700902.a, A052940.P7058618808239715527.a] [A146529, A146529.P10986284262004877072.a]

end A052940

/-! ## A052940.P14718987047515110520

`A133095(n+1)+n`
-/

namespace A052940.P14718987047515110520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133095 (n + 1) + (n : ℤ)

end

end A052940.P14718987047515110520

namespace A052940

/-- `A133095(n+1)+n` -/
def P14718987047515110520.Spec : Prop :=
  ∀ n, P14718987047515110520.a n = A052940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14718987047515110520.correct : P14718987047515110520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052940] [A052940.P14718987047515110520.a, A052940.P7058618808239715527.a] [A133095, A133095.P8965919824065541320.a]

end A052940

/-!
# A052941: Expansion of (1-x)/(1 - 4*x + x^2 + x^3).

The programs for A052941, the canonical program `A052941.P10205586415082891971` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052941 has offset 0).

The definition of A052941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-4x+x^2+x^3))` (program `A052941.P10205586415082891971`, by `A052941.P10205586415082891971.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052941.P10205586415082891971

`ogf((1-x)/(1-4x+x^2+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052941

/-- `ogf((1-x)/(1-4x+x^2+x^3))` -/
def P10205586415082891971.Spec : Prop :=
  ∀ n, P10205586415082891971.a n = A052941 n

theorem P10205586415082891971.correct : P10205586415082891971.Spec := by
  intro n
  simp only [A052941]

end A052941

/-! ## A052941.P16408839296541795684

`4*a(n-1)-a(n-2)-a(n-3)` with `a(0)=1, a(1)=3, a(2)=11`
-/

namespace A052941.P16408839296541795684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 11] fun n a =>
  4 * a (n - 1) - a (n - 2) - a (n - 3)

end

end A052941.P16408839296541795684

namespace A052941

/-- `4*a(n-1)-a(n-2)-a(n-3)` -/
def P16408839296541795684.Spec : Prop :=
  ∀ n, P16408839296541795684.a n = A052941 n

/-- Found by the tactic `generating_function`. -/
theorem P16408839296541795684.correct : P16408839296541795684.Spec := by
  sequence_tactic Tactics.generating_function [A052941] [A052941.P16408839296541795684.a, A052941.P10205586415082891971.a] [] {numerator := [1, -1], denominator := [1, -4, 1, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052941

/-! ## A052941.P11323612953461297159

`Δ[Δ[A108146(1+n)]]`
-/

namespace A052941.P11323612953461297159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108146 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052941.P11323612953461297159

namespace A052941

/-- `Δ[Δ[A108146(1+n)]]` -/
def P11323612953461297159.Spec : Prop :=
  ∀ n, P11323612953461297159.a n = A052941 n

end A052941

/-! ## A052941.P7574454124447144350

`round(xor(1, a(n-1)²)/a(n-2))` with `a(0)=1, a(1)=3, a(2)=11`
-/

namespace A052941.P7574454124447144350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 11] fun n a =>
  SequenceMachineLib.roundAway ((Int.xor 1 (a (n - 1) ^ 2) : ℚ) / (a (n - 2) : ℚ))

end

end A052941.P7574454124447144350

namespace A052941

/-- `round(xor(1, a(n-1)²)/a(n-2))` -/
def P7574454124447144350.Spec : Prop :=
  ∀ n, P7574454124447144350.a n = A052941 n

end A052941

/-! ## A052941.P7088132566208405865

`A296221(n)-A152489(A047074(n))`
-/

namespace A052941.P7088132566208405865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296221 n - A152489 (A047074 n).toNat

end

end A052941.P7088132566208405865

namespace A052941

/-- `A296221(n)-A152489(A047074(n))` -/
def P7088132566208405865.Spec : Prop :=
  ∀ n, P7088132566208405865.a n = A052941 n

end A052941

/-!
# A052942: Expansion of 1/((1+x)*(1-2*x+2*x^2-2*x^3)).

The programs for A052942, the canonical program `A052942.P12836195327365290271` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052942 has offset 0).

The definition of A052942 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-2x^4))` (program `A052942.P12836195327365290271`, by `A052942.P12836195327365290271.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052942.P12836195327365290271

`ogf(1/(1-x-2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052942

/-- `ogf(1/(1-x-2x^4))` -/
def P12836195327365290271.Spec : Prop :=
  ∀ n, P12836195327365290271.a n = A052942 n

theorem P12836195327365290271.correct : P12836195327365290271.Spec := by
  intro n
  simp only [A052942]

end A052942

/-! ## A052942.P4468374649836157266

`a(n-1)+2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A052942.P4468374649836157266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  a (n - 1) + 2 * a (n - 4)

end

end A052942.P4468374649836157266

namespace A052942

/-- `a(n-1)+2*a(n-4)` -/
def P4468374649836157266.Spec : Prop :=
  ∀ n, (P4468374649836157266.a n : ℤ) = A052942 n

/-- Found by the tactic `generating_function`. -/
theorem P4468374649836157266.correct : P4468374649836157266.Spec := by
  sequence_tactic Tactics.generating_function [A052942] [A052942.P4468374649836157266.a, A052942.P12836195327365290271.a] [] {numerator := [1], denominator := [1, -1, 0, 0, -2], expansion := "canonical", seeds := 4, shifts := [1, 4], features := []}

end A052942

/-! ## A052942.P8962021409602652315

`a(n-1)+lcm(2, a(n-4))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A052942.P8962021409602652315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  a (n - 1) + Nat.lcm 2 (a (n - 4))

end

end A052942.P8962021409602652315

namespace A052942

/-- `a(n-1)+lcm(2, a(n-4))` -/
def P8962021409602652315.Spec : Prop :=
  ∀ n, (P8962021409602652315.a n : ℤ) = A052942 n

end A052942

/-! ## A052942.P17261681462583151511

`∑{#}[floor(n/4), 2^#*C(n-3*#, #)]`
-/

namespace A052942.P17261681462583151511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ k * Nat.choose ((n : ℤ) - (3 * k : ℤ)).toNat k

end

end A052942.P17261681462583151511

namespace A052942

/-- `∑{#}[floor(n/4), 2^#*C(n-3*#, #)]` -/
def P17261681462583151511.Spec : Prop :=
  ∀ n, (P17261681462583151511.a n : ℤ) = A052942 n

end A052942

/-! ## A052942.P6924063952844157694

`a(n-4)+a(n-1)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A052942.P6924063952844157694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  a (n - 4) + (a (n - 1) + a (n - 4))

end

end A052942.P6924063952844157694

namespace A052942

/-- `a(n-4)+a(n-1)+a(n-4)` -/
def P6924063952844157694.Spec : Prop :=
  ∀ n, (P6924063952844157694.a n : ℤ) = A052942 n

/-- Found by the tactic `generating_function`. -/
theorem P6924063952844157694.correct : P6924063952844157694.Spec := by
  sequence_tactic Tactics.generating_function [A052942] [A052942.P6924063952844157694.a, A052942.P12836195327365290271.a] [] {numerator := [1], denominator := [1, -1, 0, 0, -2], expansion := "canonical", seeds := 4, shifts := [1, 4], features := []}

end A052942

/-! ## A052942.P5134690315487494966

`A078003(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052942.P5134690315487494966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A078003 n + a (n - 2)

end

end A052942.P5134690315487494966

namespace A052942

/-- `A078003(n)+a(n-2)` -/
def P5134690315487494966.Spec : Prop :=
  ∀ n, P5134690315487494966.a n = A052942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5134690315487494966.correct : P5134690315487494966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052942] [A052942.P5134690315487494966.a, A052942.P12836195327365290271.a] [A078003, A078003.P1927851915364966778.a]

end A052942

/-! ## A052942.P9078222354961205435

`abs(∑[A077993(n)])`
-/

namespace A052942.P9078222354961205435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052942.P9078222354961205435

namespace A052942

/-- `abs(∑[A077993(n)])` -/
def P9078222354961205435.Spec : Prop :=
  ∀ n, P9078222354961205435.a n = A052942 n

end A052942

/-! ## A052942.P1485101051902360029

`A077943(n)-a(n-1)` with `a(0)=1`
-/

namespace A052942.P1485101051902360029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077943 n - a (n - 1)

end

end A052942.P1485101051902360029

namespace A052942

/-- `A077943(n)-a(n-1)` -/
def P1485101051902360029.Spec : Prop :=
  ∀ n, P1485101051902360029.a n = A052942 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1485101051902360029.correct : P1485101051902360029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052942] [A052942.P1485101051902360029.a, A052942.P12836195327365290271.a] [A077943, A077943.P10892086496653283819.a]

end A052942

/-! ## A052942.P8287676474686139602

`abs(∑[∑[A078003(n)]*A033999(n)])`
-/

namespace A052942.P8287676474686139602
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078003 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052942.P8287676474686139602

namespace A052942

/-- `abs(∑[∑[A078003(n)]*A033999(n)])` -/
def P8287676474686139602.Spec : Prop :=
  ∀ n, P8287676474686139602.a n = A052942 n

end A052942

/-! ## A052942.P18135159434518518965

`abs(∑[∑[A078071(n)]])`
-/

namespace A052942.P18135159434518518965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078071 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052942.P18135159434518518965

namespace A052942

/-- `abs(∑[∑[A078071(n)]])` -/
def P18135159434518518965.Spec : Prop :=
  ∀ n, P18135159434518518965.a n = A052942 n

end A052942

/-! ## A052942.P9377920173546138903

`A193516(A212342(n+1))`
-/

namespace A052942.P9377920173546138903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193516 (A212342 (n + 1)).toNat

end

end A052942.P9377920173546138903

namespace A052942

/-- `A193516(A212342(n+1))` -/
def P9377920173546138903.Spec : Prop :=
  ∀ n, P9377920173546138903.a n = A052942 n

end A052942

/-!
# A052943: Expansion of (1-x^2)/(1-2*x^2-x^3+x^5).

The programs for A052943, the canonical program `A052943.P12583392427629253588` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052943 has offset 0).

The definition of A052943 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-2x^2-x^3+x^5))` (program `A052943.P12583392427629253588`, by `A052943.P12583392427629253588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052943.P12583392427629253588

`ogf((1-x^2)/(1-2x^2-x^3+x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052943

/-- `ogf((1-x^2)/(1-2x^2-x^3+x^5))` -/
def P12583392427629253588.Spec : Prop :=
  ∀ n, P12583392427629253588.a n = A052943 n

theorem P12583392427629253588.correct : P12583392427629253588.Spec := by
  intro n
  simp only [A052943]

end A052943

/-! ## A052943.P6273773616810303083

`2*a(n-2)+a(n-3)-a(n-5)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=2`
-/

namespace A052943.P6273773616810303083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 1, 2] fun n a =>
  2 * a (n - 2) + a (n - 3) - a (n - 5)

end

end A052943.P6273773616810303083

namespace A052943

/-- `2*a(n-2)+a(n-3)-a(n-5)` -/
def P6273773616810303083.Spec : Prop :=
  ∀ n, P6273773616810303083.a n = A052943 n

/-- Found by the tactic `generating_function`. -/
theorem P6273773616810303083.correct : P6273773616810303083.Spec := by
  sequence_tactic Tactics.generating_function [A052943] [A052943.P6273773616810303083.a, A052943.P12583392427629253588.a] [] {numerator := [1, 0, -1], denominator := [1, 0, -2, -1, 0, 1], expansion := "canonical", seeds := 5, shifts := [2, 3, 5], features := []}

end A052943

/-!
# A052944: a(n) = 2^n + n - 1.

The programs for A052944, the canonical program `A052944.P8155758912192775135` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052944 has offset 0).

The definition of A052944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+n-1` (program `A052944.P8155758912192775135`, by `A052944.P8155758912192775135.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052944.P8155758912192775135

`2^n+n-1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052944

/-- `2^n+n-1` -/
def P8155758912192775135.Spec : Prop :=
  ∀ n, P8155758912192775135.a n = A052944 n

theorem P8155758912192775135.correct : P8155758912192775135.Spec := by
  intro n
  simp only [A052944]

end A052944

/-! ## A052944.P343815811943440287

`ogf((2x-3x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A052944.P343815811943440287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3] [1, -4, 5, -2] n

end

end A052944.P343815811943440287

namespace A052944

/-- `ogf((2x-3x^2)/(1-4x+5x^2-2x^3))` -/
def P343815811943440287.Spec : Prop :=
  ∀ n, P343815811943440287.a n = A052944 n

/-- Found by the tactic `generating_function`. -/
theorem P343815811943440287.correct : P343815811943440287.Spec := by
  sequence_tactic Tactics.generating_function [A052944] [A052944.P343815811943440287.a, A052944.P8155758912192775135.a] [] {numerator := [0, 2, -3], denominator := [1, -4, 5, -2], expansion := "program", features := []}

end A052944

/-! ## A052944.P13672257475264178811

`abs(1-or(2^n, n))`
-/

namespace A052944.P13672257475264178811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (Nat.lor (2 ^ n) n : ℤ)|

end

end A052944.P13672257475264178811

namespace A052944

/-- `abs(1-or(2^n, n))` -/
def P13672257475264178811.Spec : Prop :=
  ∀ n, P13672257475264178811.a n = A052944 n

end A052944

/-! ## A052944.P5802281160736664748

`abs(1-xor(2^n, n))`
-/

namespace A052944.P5802281160736664748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (Nat.xor (2 ^ n) n : ℤ)|

end

end A052944.P5802281160736664748

namespace A052944

/-- `abs(1-xor(2^n, n))` -/
def P5802281160736664748.Spec : Prop :=
  ∀ n, P5802281160736664748.a n = A052944 n

end A052944

/-! ## A052944.P17113002901147728527

`xor(-(2^n+n), -1)`
-/

namespace A052944.P17113002901147728527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 ^ n + n : ℤ)) (-1)

end

end A052944.P17113002901147728527

namespace A052944

/-- `xor(-(2^n+n), -1)` -/
def P17113002901147728527.Spec : Prop :=
  ∀ n, P17113002901147728527.a n = A052944 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P17113002901147728527.correct : P17113002901147728527.Spec := by
  sequence_tactic Tactics.bitwise_constants [A052944] [A052944.P17113002901147728527.a, A052944.P8155758912192775135.a] []

end A052944

/-! ## A052944.P17039631757965860256

`∑[ceil(xor(1, 2^n)/2)]`
-/

namespace A052944.P17039631757965860256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (2 ^ n) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052944.P17039631757965860256

namespace A052944

/-- `∑[ceil(xor(1, 2^n)/2)]` -/
def P17039631757965860256.Spec : Prop :=
  ∀ n, P17039631757965860256.a n = A052944 n

end A052944

/-! ## A052944.P17505648777180364004

`∑[ogf((2x-3x^2)/(1-3x+2x^2))]`
-/

namespace A052944.P17505648777180364004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052944.P17505648777180364004

namespace A052944

/-- `∑[ogf((2x-3x^2)/(1-3x+2x^2))]` -/
def P17505648777180364004.Spec : Prop :=
  ∀ n, P17505648777180364004.a n = A052944 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17505648777180364004.correct : P17505648777180364004.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052944] [A052944.P17505648777180364004.f1, A052944.P17505648777180364004.a, A052944.P8155758912192775135.a] []

end A052944

/-! ## A052944.P10578230251001997988

`∑[2*a(n-1)-1]` with `a(0)=0, a(1)=2`
-/

namespace A052944.P10578230251001997988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052944.P10578230251001997988

namespace A052944

/-- `∑[2*a(n-1)-1]` -/
def P10578230251001997988.Spec : Prop :=
  ∀ n, P10578230251001997988.a n = A052944 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10578230251001997988.correct : P10578230251001997988.Spec := by
  sequence_tactic Tactics.keepers_merged [A052944] [A052944.P10578230251001997988.f1, A052944.P10578230251001997988.a, A052944.P8155758912192775135.a] []

end A052944

/-! ## A052944.P12095751583204287864

`2*a(n-1)+3-n` with `a(0)=0`
-/

namespace A052944.P12095751583204287864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) + 3 - (n : ℤ)

end

end A052944.P12095751583204287864

namespace A052944

/-- `2*a(n-1)+3-n` -/
def P12095751583204287864.Spec : Prop :=
  ∀ n, P12095751583204287864.a n = A052944 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12095751583204287864.correct : P12095751583204287864.Spec := by
  sequence_tactic Tactics.recursion_induction [A052944] [A052944.P12095751583204287864.a, A052944.P8155758912192775135.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A052944

/-! ## A052944.P7333936491429281871

`3-(n-2*a(n-1))` with `a(0)=0`
-/

namespace A052944.P7333936491429281871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 - ((n : ℤ) - 2 * a (n - 1))

end

end A052944.P7333936491429281871

namespace A052944

/-- `3-(n-2*a(n-1))` -/
def P7333936491429281871.Spec : Prop :=
  ∀ n, P7333936491429281871.a n = A052944 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7333936491429281871.correct : P7333936491429281871.Spec := by
  sequence_tactic Tactics.recursion_induction [A052944] [A052944.P7333936491429281871.a, A052944.P8155758912192775135.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A052944

/-! ## A052944.P18209446441391005301

`∑[a(n-1)+a(n-1)-1]` with `a(0)=0, a(1)=2`
-/

namespace A052944.P18209446441391005301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052944.P18209446441391005301

namespace A052944

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P18209446441391005301.Spec : Prop :=
  ∀ n, P18209446441391005301.a n = A052944 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18209446441391005301.correct : P18209446441391005301.Spec := by
  sequence_tactic Tactics.keepers_merged [A052944] [A052944.P18209446441391005301.f1, A052944.P18209446441391005301.a, A052944.P8155758912192775135.a] []

end A052944

/-! ## A052944.P11871197422576269581

`∑[a(n-1)-(1-a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A052944.P11871197422576269581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052944.P11871197422576269581

namespace A052944

/-- `∑[a(n-1)-(1-a(n-1))]` -/
def P11871197422576269581.Spec : Prop :=
  ∀ n, P11871197422576269581.a n = A052944 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11871197422576269581.correct : P11871197422576269581.Spec := by
  sequence_tactic Tactics.keepers_merged [A052944] [A052944.P11871197422576269581.f1, A052944.P11871197422576269581.a, A052944.P8155758912192775135.a] []

end A052944

/-! ## A052944.P14850836353972699494

`3-(n-a(n-1)-a(n-1))` with `a(0)=0`
-/

namespace A052944.P14850836353972699494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 - ((n : ℤ) - a (n - 1) - a (n - 1))

end

end A052944.P14850836353972699494

namespace A052944

/-- `3-(n-a(n-1)-a(n-1))` -/
def P14850836353972699494.Spec : Prop :=
  ∀ n, P14850836353972699494.a n = A052944 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14850836353972699494.correct : P14850836353972699494.Spec := by
  sequence_tactic Tactics.recursion_induction [A052944] [A052944.P14850836353972699494.a, A052944.P8155758912192775135.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A052944

/-! ## A052944.P12286760947451699863

`A132736(n)%A001580(n)`
-/

namespace A052944.P12286760947451699863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132736 n) (A001580 n)

end

end A052944.P12286760947451699863

namespace A052944

/-- `A132736(n)%A001580(n)` -/
def P12286760947451699863.Spec : Prop :=
  ∀ n, P12286760947451699863.a n = A052944 n

end A052944

/-! ## A052944.P3684871175162611557

`and(A057428(n), A132736(n))`
-/

namespace A052944.P3684871175162611557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A132736 n)

end

end A052944.P3684871175162611557

namespace A052944

/-- `and(A057428(n), A132736(n))` -/
def P3684871175162611557.Spec : Prop :=
  ∀ n, P3684871175162611557.a n = A052944 n

end A052944

/-! ## A052944.P14208083949170048476

`Δ[lcm(2, a(n-1))+1]+n-1` with `a(0)=0`
-/

namespace A052944.P14208083949170048476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lcm 2 (f1 (n - 1)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1)

end

end A052944.P14208083949170048476

namespace A052944

/-- `Δ[lcm(2, a(n-1))+1]+n-1` -/
def P14208083949170048476.Spec : Prop :=
  ∀ n, P14208083949170048476.a n = A052944 n

end A052944

/-! ## A052944.P5413635731816153203

`(A131898(n)-1)/2`
-/

namespace A052944.P5413635731816153203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131898 n - 1 : ℚ) / 2

end

end A052944.P5413635731816153203

namespace A052944

/-- `(A131898(n)-1)/2` -/
def P5413635731816153203.Spec : Prop :=
  ∀ n, P5413635731816153203.a n = (A052944 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5413635731816153203.correct : P5413635731816153203.Spec := by
  sequence_tactic Tactics.unfold_references [A052944] [A052944.P5413635731816153203.a, A052944.P8155758912192775135.a] [A131898, A131898.P7373950692445578613.a] {features := ["zpow"]}

end A052944

/-! ## A052944.P15817246591034102898

`A131898(n)%A006127(n)`
-/

namespace A052944.P15817246591034102898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131898 n) (A006127 n)

end

end A052944.P15817246591034102898

namespace A052944

/-- `A131898(n)%A006127(n)` -/
def P15817246591034102898.Spec : Prop :=
  ∀ n, P15817246591034102898.a n = A052944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15817246591034102898.correct : P15817246591034102898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052944] [A052944.P15817246591034102898.a, A052944.P8155758912192775135.a] [A006127, A006127.P13800088188431216723.a, A131898, A131898.P7373950692445578613.a]

end A052944

/-! ## A052944.P2706084632352072150

`A131833(n)%A100314(n)`
-/

namespace A052944.P2706084632352072150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131833 n) (A100314 n)

end

end A052944.P2706084632352072150

namespace A052944

/-- `A131833(n)%A100314(n)` -/
def P2706084632352072150.Spec : Prop :=
  ∀ n, P2706084632352072150.a n = A052944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2706084632352072150.correct : P2706084632352072150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052944] [A052944.P2706084632352072150.a, A052944.P8155758912192775135.a] [A100314, A100314.P9525572227045906692.a, A131833, A131833.P15724065262485915370.a]

end A052944

/-! ## A052944.P18175880246611547728

`and(A055010(n), A132736(n))`
-/

namespace A052944.P18175880246611547728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055010 n) (A132736 n)

end

end A052944.P18175880246611547728

namespace A052944

/-- `and(A055010(n), A132736(n))` -/
def P18175880246611547728.Spec : Prop :=
  ∀ n, P18175880246611547728.a n = A052944 n

end A052944

/-!
# A052945: Number of compositions of n when each odd part can be of two kinds.

The programs for A052945, the canonical program `A052945.P3457878619843099141` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052945 has offset 0).

The definition of A052945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052945.P11746652694311610380

`ogf((1-x^2)/(1-2x-2x^2))`
-/

namespace A052945.P11746652694311610380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -2, -2] n

end

end A052945.P11746652694311610380

namespace A052945

/-- `ogf((1-x^2)/(1-2x-2x^2))` -/
def P11746652694311610380.Spec : Prop :=
  ∀ n, P11746652694311610380.a n = A052945 n

/-- Found by the tactic `generating_function`. -/
theorem P11746652694311610380.correct : P11746652694311610380.Spec := by
  sequence_tactic Tactics.generating_function [A052945] [A052945.P11746652694311610380.a, A052945.P3457878619843099141.a] [] {numerator := [1, 0, -1], denominator := [1, -2, -2], expansion := "program", seeds := 3, shifts := [1, 2], features := []}

end A052945

/-! ## A052945.P3457878619843099141

`2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052945

/-- `2*(a(n-1)+a(n-2))` -/
def P3457878619843099141.Spec : Prop :=
  ∀ n, (P3457878619843099141.a n : ℤ) = A052945 n

theorem P3457878619843099141.correct : P3457878619843099141.Spec := by
  intro n
  simp only [A052945]

end A052945

/-! ## A052945.P12444760184226430000

`round((1+sqrt(3))*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A052945.P12444760184226430000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.roundAway ((1 + Real.sqrt (3 : ℝ)) * (a (n - 1) : ℝ))

end

end A052945.P12444760184226430000

namespace A052945

/-- `round((1+sqrt(3))*a(n-1))` -/
def P12444760184226430000.Spec : Prop :=
  ∀ n, P12444760184226430000.a n = A052945 n

end A052945

/-! ## A052945.P7299552344653189216

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=1, a(1)=2, a(2)=5`

`ceil` is left out, it is the identity on integers.
-/

namespace A052945.P7299552344653189216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A052945.P7299552344653189216

namespace A052945

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P7299552344653189216.Spec : Prop :=
  ∀ n, P7299552344653189216.a n = A052945 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7299552344653189216.correct : P7299552344653189216.Spec := by
  sequence_tactic Tactics.keepers_merged [A052945] [A052945.P7299552344653189216.a, A052945.P3457878619843099141.a] []

end A052945

/-! ## A052945.P17921917538798046290

`2*(a(n-1)-(char[1]-a(n-2)))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052945.P17921917538798046290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  2 * (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A052945.P17921917538798046290

namespace A052945

/-- `2*(a(n-1)-(char[1]-a(n-2)))` -/
def P17921917538798046290.Spec : Prop :=
  ∀ n, P17921917538798046290.a n = A052945 n

end A052945

/-! ## A052945.P11836840405307296300

`(a(n-1)+a(n-2))/(1-1/2)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052945.P11836840405307296300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  (a (n - 1) + a (n - 2)) / (1 - (1 : ℚ) / 2)

end

end A052945.P11836840405307296300

namespace A052945

/-- `(a(n-1)+a(n-2))/(1-1/2)` -/
def P11836840405307296300.Spec : Prop :=
  ∀ n, P11836840405307296300.a n = (A052945 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11836840405307296300.correct : P11836840405307296300.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052945] [A052945.P11836840405307296300.a, A052945.P3457878619843099141.a] []

end A052945

/-! ## A052945.P4125490290616016926

`3*a(n-1)-a(n-1)%a(n-2)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052945.P4125490290616016926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  3 * a (n - 1) - Int.tmod (a (n - 1)) (a (n - 2))

end

end A052945.P4125490290616016926

namespace A052945

/-- `3*a(n-1)-a(n-1)%a(n-2)` -/
def P4125490290616016926.Spec : Prop :=
  ∀ n, P4125490290616016926.a n = A052945 n

end A052945

/-! ## A052945.P6643094217185136916

`a(n-1)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052945.P6643094217185136916
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A052945.P6643094217185136916

namespace A052945

/-- `a(n-1)+a(n-2)+a(n-1)+a(n-2)` -/
def P6643094217185136916.Spec : Prop :=
  ∀ n, (P6643094217185136916.a n : ℤ) = A052945 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6643094217185136916.correct : P6643094217185136916.Spec := by
  sequence_tactic Tactics.unfold_ring [A052945] [A052945.P6643094217185136916.a, A052945.P3457878619843099141.a] []

end A052945

/-! ## A052945.P12845560210086093574

`A121907(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052945.P12845560210086093574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A121907 (n - 1) + a (n - 1)

end

end A052945.P12845560210086093574

namespace A052945

/-- `A121907(n-1)+a(n-1)` -/
def P12845560210086093574.Spec : Prop :=
  ∀ n, P12845560210086093574.a n = A052945 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12845560210086093574.correct : P12845560210086093574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052945] [A052945.P12845560210086093574.a, A052945.P3457878619843099141.a] [A121907, A121907.P6444750775491400594.a]

end A052945

/-! ## A052945.P13624488736404936266

`A155020(n)+A002605(n)`
-/

namespace A052945.P13624488736404936266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n + A002605 n

end

end A052945.P13624488736404936266

namespace A052945

/-- `A155020(n)+A002605(n)` -/
def P13624488736404936266.Spec : Prop :=
  ∀ n, P13624488736404936266.a n = A052945 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13624488736404936266.correct : P13624488736404936266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052945] [A052945.P13624488736404936266.a, A052945.P3457878619843099141.a] [A002605, A002605.P4908228614026404610.a, A155020, A155020.P8513865519749884637.a]

end A052945

/-! ## A052945.P9031325355356400488

`A000007(n)+Δ[A155020(n)]`
-/

namespace A052945.P9031325355356400488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A052945.P9031325355356400488

namespace A052945

/-- `A000007(n)+Δ[A155020(n)]` -/
def P9031325355356400488.Spec : Prop :=
  ∀ n, P9031325355356400488.a n = A052945 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9031325355356400488.correct : P9031325355356400488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052945] [A052945.P9031325355356400488.f1, A052945.P9031325355356400488.a, A052945.P3457878619843099141.a] [A000007, A000007.P6599383543502402472.a, A155020, A155020.P8513865519749884637.a]

end A052945

/-! ## A052945.P12013960185673966641

`Δ[A155020(n)+A040000(n)]`
-/

namespace A052945.P12013960185673966641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052945.P12013960185673966641

namespace A052945

/-- `Δ[A155020(n)+A040000(n)]` -/
def P12013960185673966641.Spec : Prop :=
  ∀ n, P12013960185673966641.a n = A052945 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12013960185673966641.correct : P12013960185673966641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052945] [A052945.P12013960185673966641.f1, A052945.P12013960185673966641.a, A052945.P3457878619843099141.a] [A040000, A040000.P13981935369101830614.a, A155020, A155020.P8513865519749884637.a]

end A052945

/-! ## A052945.P4149540037539078404

`A094297(n+1)-A131577(n)`
-/

namespace A052945.P4149540037539078404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094297 (n + 1) - A131577 n

end

end A052945.P4149540037539078404

namespace A052945

/-- `A094297(n+1)-A131577(n)` -/
def P4149540037539078404.Spec : Prop :=
  ∀ n, P4149540037539078404.a n = A052945 n

end A052945

/-! ## A052945.P11526497102016075155

`A152035(n)+A293007(n)/2`
-/

namespace A052945.P11526497102016075155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152035 n : ℚ) + (A293007 n : ℚ) / 2

end

end A052945.P11526497102016075155

namespace A052945

/-- `A152035(n)+A293007(n)/2` -/
def P11526497102016075155.Spec : Prop :=
  ∀ n, P11526497102016075155.a n = (A052945 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11526497102016075155.correct : P11526497102016075155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052945] [A052945.P11526497102016075155.a, A052945.P3457878619843099141.a] [A152035, A152035.P4361442551587740597.a, A293007, A293007.P2874444190022530406.a]

end A052945

/-! ## A052945.P5377218552797615530

`A002605(abs(1-n))+Δ[A052948(n)]`
-/

namespace A052945.P5377218552797615530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 |1 - (n : ℤ)|.toNat + (f1 (n + 1) - f1 n)

end

end A052945.P5377218552797615530

namespace A052945

/-- `A002605(abs(1-n))+Δ[A052948(n)]` -/
def P5377218552797615530.Spec : Prop :=
  ∀ n, P5377218552797615530.a n = A052945 n

end A052945

/-! ## A052945.P6145513351290215008

`A002605(n)+ceil(∑[A026150(n)/2])`
-/

namespace A052945.P6145513351290215008
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026150 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n + ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A052945.P6145513351290215008

namespace A052945

/-- `A002605(n)+ceil(∑[A026150(n)/2])` -/
def P6145513351290215008.Spec : Prop :=
  ∀ n, P6145513351290215008.a n = A052945 n

end A052945

/-! ## A052945.P18196656369621031566

`A011782(n)+Δ[A155020(n)-A011782(n)]`
-/

namespace A052945.P18196656369621031566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n - A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + (f1 (n + 1) - f1 n)

end

end A052945.P18196656369621031566

namespace A052945

/-- `A011782(n)+Δ[A155020(n)-A011782(n)]` -/
def P18196656369621031566.Spec : Prop :=
  ∀ n, P18196656369621031566.a n = A052945 n

end A052945

/-! ## A052945.P6903048485428937863

`A002605(n+1)-A002605(A045991(n)%(n+1))`
-/

namespace A052945.P6903048485428937863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 (n + 1) - A002605 (Int.tmod (A045991 n) (n + 1 : ℤ)).toNat

end

end A052945.P6903048485428937863

namespace A052945

/-- `A002605(n+1)-A002605(A045991(n)%(n+1))` -/
def P6903048485428937863.Spec : Prop :=
  ∀ n, P6903048485428937863.a n = A052945 n

end A052945

/-! ## A052945.P16594305452612341580

`ceil(A026150(n+1)/2)`
-/

namespace A052945.P16594305452612341580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A026150 (n + 1) : ℚ) / 2⌉

end

end A052945.P16594305452612341580

namespace A052945

/-- `ceil(A026150(n+1)/2)` -/
def P16594305452612341580.Spec : Prop :=
  ∀ n, P16594305452612341580.a n = A052945 n

end A052945

/-! ## A052945.P13482969023844837027

`Δ[∑[lcm(2, A026150(n))]/2]`
-/

namespace A052945.P13482969023844837027
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A026150 n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052945.P13482969023844837027

namespace A052945

/-- `Δ[∑[lcm(2, A026150(n))]/2]` -/
def P13482969023844837027.Spec : Prop :=
  ∀ n, P13482969023844837027.a n = (A052945 n : ℚ)

end A052945

/-!
# A052946: Expansion of (1-x)^2/(1-3*x+2*x^3-x^4).

The programs for A052946, the canonical program `A052946.P12986880603829872869` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052946 has offset 0).

The definition of A052946 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+2x^3-x^4))` (program `A052946.P12986880603829872869`, by `A052946.P12986880603829872869.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052946.P12986880603829872869

`ogf((1-2x+x^2)/(1-3x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052946

/-- `ogf((1-2x+x^2)/(1-3x+2x^3-x^4))` -/
def P12986880603829872869.Spec : Prop :=
  ∀ n, P12986880603829872869.a n = A052946 n

theorem P12986880603829872869.correct : P12986880603829872869.Spec := by
  intro n
  simp only [A052946]

end A052946

/-! ## A052946.P12322653000443997366

`3*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=10`
-/

namespace A052946.P12322653000443997366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 10] fun n a =>
  3 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A052946.P12322653000443997366

namespace A052946

/-- `3*a(n-1)-2*a(n-3)+a(n-4)` -/
def P12322653000443997366.Spec : Prop :=
  ∀ n, P12322653000443997366.a n = A052946 n

/-- Found by the tactic `generating_function`. -/
theorem P12322653000443997366.correct : P12322653000443997366.Spec := by
  sequence_tactic Tactics.generating_function [A052946] [A052946.P12322653000443997366.a, A052946.P12986880603829872869.a] [] {numerator := [1, -2, 1], denominator := [1, -3, 0, 2, -1], expansion := "canonical", seeds := 4, shifts := [1, 3, 4], features := []}

end A052946

/-! ## A052946.P9388428804591170175

`∑{#}[n, (-1)^(n-#)*C(n, #)*A113436(#)]`
-/

namespace A052946.P9388428804591170175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A113436 k : ℚ)

end

end A052946.P9388428804591170175

namespace A052946

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A113436(#)]` -/
def P9388428804591170175.Spec : Prop :=
  ∀ n, P9388428804591170175.a n = (A052946 n : ℚ)

end A052946

/-! ## A052946.P11524389278918456153

`A187185(A124706(n))-n`
-/

namespace A052946.P11524389278918456153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187185 (A124706 n).toNat - (n : ℤ)

end

end A052946.P11524389278918456153

namespace A052946

/-- `A187185(A124706(n))-n` -/
def P11524389278918456153.Spec : Prop :=
  ∀ n, P11524389278918456153.a n = A052946 n

end A052946

/-!
# A052947: Expansion of 1/(1-x^2-2*x^3).

The programs for A052947, the canonical program `A052947.P463279837859997399` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052947 has offset 0).

The definition of A052947 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^2-2x^3))` (program `A052947.P463279837859997399`, by `A052947.P463279837859997399.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052947.P463279837859997399

`ogf(1/(1-x^2-2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052947

/-- `ogf(1/(1-x^2-2x^3))` -/
def P463279837859997399.Spec : Prop :=
  ∀ n, P463279837859997399.a n = A052947 n

theorem P463279837859997399.correct : P463279837859997399.Spec := by
  intro n
  simp only [A052947]

end A052947

/-! ## A052947.P12983132526005843930

`a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A052947.P12983132526005843930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  a (n - 2) + 2 * a (n - 3)

end

end A052947.P12983132526005843930

namespace A052947

/-- `a(n-2)+2*a(n-3)` -/
def P12983132526005843930.Spec : Prop :=
  ∀ n, (P12983132526005843930.a n : ℤ) = A052947 n

/-- Found by the tactic `generating_function`. -/
theorem P12983132526005843930.correct : P12983132526005843930.Spec := by
  sequence_tactic Tactics.generating_function [A052947] [A052947.P12983132526005843930.a, A052947.P463279837859997399.a] [] {numerator := [1], denominator := [1, 0, -1, -2], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052947

/-! ## A052947.P1756160529698518944

`∑{#}[floor(n/2), C(#, n-2*#)*2^(n-2*#)]`
-/

namespace A052947.P1756160529698518944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose k ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A052947.P1756160529698518944

namespace A052947

/-- `∑{#}[floor(n/2), C(#, n-2*#)*2^(n-2*#)]` -/
def P1756160529698518944.Spec : Prop :=
  ∀ n, P1756160529698518944.a n = (A052947 n : ℚ)

end A052947

/-! ## A052947.P7452963755676648973

`a(n-2)+a(n-3)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A052947.P7452963755676648973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  a (n - 2) + a (n - 3) + a (n - 3)

end

end A052947.P7452963755676648973

namespace A052947

/-- `a(n-2)+a(n-3)+a(n-3)` -/
def P7452963755676648973.Spec : Prop :=
  ∀ n, (P7452963755676648973.a n : ℤ) = A052947 n

/-- Found by the tactic `generating_function`. -/
theorem P7452963755676648973.correct : P7452963755676648973.Spec := by
  sequence_tactic Tactics.generating_function [A052947] [A052947.P7452963755676648973.a, A052947.P463279837859997399.a] [] {numerator := [1], denominator := [1, 0, -1, -2], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052947

/-! ## A052947.P14701955824163039009

`3*a(n-3)-(a(n-3)-a(n-2))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A052947.P14701955824163039009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  3 * a (n - 3) - (a (n - 3) - a (n - 2))

end

end A052947.P14701955824163039009

namespace A052947

/-- `3*a(n-3)-(a(n-3)-a(n-2))` -/
def P14701955824163039009.Spec : Prop :=
  ∀ n, P14701955824163039009.a n = A052947 n

/-- Found by the tactic `generating_function`. -/
theorem P14701955824163039009.correct : P14701955824163039009.Spec := by
  sequence_tactic Tactics.generating_function [A052947] [A052947.P14701955824163039009.a, A052947.P463279837859997399.a] [] {numerator := [1], denominator := [1, 0, -1, -2], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052947

/-! ## A052947.P12053146526100771407

`∑[A078026(n)]`
-/

namespace A052947.P12053146526100771407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078026 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052947.P12053146526100771407

namespace A052947

/-- `∑[A078026(n)]` -/
def P12053146526100771407.Spec : Prop :=
  ∀ n, P12053146526100771407.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12053146526100771407.correct : P12053146526100771407.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P12053146526100771407.f1, A052947.P12053146526100771407.a, A052947.P463279837859997399.a] [A078026, A078026.P4277901288731029882.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, -1, -1, -1, 2], part := [1, 0, -1, -2], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -1], [1, 0, -1, -2], [1], 0, 0, []]]}

end A052947

/-! ## A052947.P12027688055108995085

`A159287(n+2)`
-/

namespace A052947.P12027688055108995085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159287 (n + 2)

end

end A052947.P12027688055108995085

namespace A052947

/-- `A159287(n+2)` -/
def P12027688055108995085.Spec : Prop :=
  ∀ n, P12027688055108995085.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12027688055108995085.correct : P12027688055108995085.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P12027688055108995085.a, A052947.P463279837859997399.a] [A159287, A159287.P14179672360523166998.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2], part := [1, 0, -1, -2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 1], [1, 0, -1, -2], [1], 2, 0, []]]}

end A052947

/-! ## A052947.P11692703659258741291

`∑[∑[A159286(n)]]`
-/

namespace A052947.P11692703659258741291
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052947.P11692703659258741291

namespace A052947

/-- `∑[∑[A159286(n)]]` -/
def P11692703659258741291.Spec : Prop :=
  ∀ n, P11692703659258741291.a n = A052947 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11692703659258741291.correct : P11692703659258741291.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052947] [A052947.P11692703659258741291.f2, A052947.P11692703659258741291.f1, A052947.P11692703659258741291.a, A052947.P463279837859997399.a] [A159286, A159286.P13616221186090484577.a]

end A052947

/-! ## A052947.P14627249336785330479

`A118831(n+3)+A107850(n+1)`
-/

namespace A052947.P14627249336785330479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118831 (n + 3) + A107850 (n + 1)

end

end A052947.P14627249336785330479

namespace A052947

/-- `A118831(n+3)+A107850(n+1)` -/
def P14627249336785330479.Spec : Prop :=
  ∀ n, P14627249336785330479.a n = A052947 n

end A052947

/-! ## A052947.P17709960221492437747

`A078026(n)-(A159287(n)-A159284(n))`
-/

namespace A052947.P17709960221492437747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078026 n - (A159287 n - A159284 n)

end

end A052947.P17709960221492437747

namespace A052947

/-- `A078026(n)-(A159287(n)-A159284(n))` -/
def P17709960221492437747.Spec : Prop :=
  ∀ n, P17709960221492437747.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17709960221492437747.correct : P17709960221492437747.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P17709960221492437747.a, A052947.P463279837859997399.a] [A078026, A078026.P4277901288731029882.a, A159284, A159284.P2807081445144999103.a, A159287, A159287.P14179672360523166998.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2], part := [1, 0, -1, -2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -1], [1, 0, -1, -2], [1], 0, 0, []], [[0, 1, 1], [1, 0, -1, -2], [1], 0, 0, []], [[0, 0, 1], [1, 0, -1, -2], [1], 0, 0, []]]}

end A052947

/-! ## A052947.P2657709630302961801

`abs(∑[A078028(n)])`
-/

namespace A052947.P2657709630302961801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078028 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A052947.P2657709630302961801

namespace A052947

/-- `abs(∑[A078028(n)])` -/
def P2657709630302961801.Spec : Prop :=
  ∀ n, P2657709630302961801.a n = A052947 n

end A052947

/-! ## A052947.P6036487479201141343

`A159284(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052947.P6036487479201141343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A159284 (n + 1) - a (n - 1)

end

end A052947.P6036487479201141343

namespace A052947

/-- `A159284(n+1)-a(n-1)` -/
def P6036487479201141343.Spec : Prop :=
  ∀ n, P6036487479201141343.a n = A052947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6036487479201141343.correct : P6036487479201141343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052947] [A052947.P6036487479201141343.a, A052947.P463279837859997399.a] [A159284, A159284.P2807081445144999103.a]

end A052947

/-! ## A052947.P14818386598010179262

`A159288(n)-A159284(n)`
-/

namespace A052947.P14818386598010179262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 n - A159284 n

end

end A052947.P14818386598010179262

namespace A052947

/-- `A159288(n)-A159284(n)` -/
def P14818386598010179262.Spec : Prop :=
  ∀ n, P14818386598010179262.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14818386598010179262.correct : P14818386598010179262.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P14818386598010179262.a, A052947.P463279837859997399.a] [A159284, A159284.P2807081445144999103.a, A159288, A159288.P10953740065741326280.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2], part := [1, 0, -1, -2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 1, 1], [1, 0, -1, -2], [1], 0, 0, []], [[1, 1, 1], [1, 0, -1, -2], [1], 0, 0, []]]}

end A052947

/-! ## A052947.P11226537202558298516

`Δ[A077882(n)]`
-/

namespace A052947.P11226537202558298516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077882 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052947.P11226537202558298516

namespace A052947

/-- `Δ[A077882(n)]` -/
def P11226537202558298516.Spec : Prop :=
  ∀ n, P11226537202558298516.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11226537202558298516.correct : P11226537202558298516.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P11226537202558298516.f1, A052947.P11226537202558298516.a, A052947.P463279837859997399.a] [A077882, A077882.P960026659132978998.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, -1, -2, -2, 5, 3, 0, -4], part := [1, -1, -2, -2, 5, 3, 0, -4], cofactor := [1, -1, -1, -1, 2], base := 7, partial_sum := 0, terms := [[[0, 1], [1, -1, -1, -1, 2], [1, 0, -1, -2], 0, 0, []], [[0, 1], [1, -1, -1, -1, 2], [1, 0, -1, -2], 1, 0, []]]}

end A052947

/-! ## A052947.P12472939344784113259

`A159285(n)-3*a(n-1)` with `a(0)=1`
-/

namespace A052947.P12472939344784113259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A159285 n - 3 * a (n - 1)

end

end A052947.P12472939344784113259

namespace A052947

/-- `A159285(n)-3*a(n-1)` -/
def P12472939344784113259.Spec : Prop :=
  ∀ n, P12472939344784113259.a n = A052947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12472939344784113259.correct : P12472939344784113259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052947] [A052947.P12472939344784113259.a, A052947.P463279837859997399.a] [A159285, A159285.P11372436055761556826.a]

end A052947

/-! ## A052947.P6415278485008753396

`A077882(n+1)-A077882(n)`
-/

namespace A052947.P6415278485008753396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077882 (n + 1) - A077882 n

end

end A052947.P6415278485008753396

namespace A052947

/-- `A077882(n+1)-A077882(n)` -/
def P6415278485008753396.Spec : Prop :=
  ∀ n, P6415278485008753396.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6415278485008753396.correct : P6415278485008753396.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P6415278485008753396.a, A052947.P463279837859997399.a] [A077882, A077882.P960026659132978998.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, -1, -2, -2, 5, 3, 0, -4], part := [1, -1, -2, -2, 5, 3, 0, -4], cofactor := [1, -1, -1, -1, 2], base := 7, partial_sum := 0, terms := [[[0, 1], [1, -1, -1, -1, 2], [1, 0, -1, -2], 0, 0, []], [[0, 1], [1, -1, -1, -1, 2], [1, 0, -1, -2], 1, 0, []]]}

end A052947

/-! ## A052947.P12473400432024249807

`A159285(n)+A159286(n)-A159288(n)`
-/

namespace A052947.P12473400432024249807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159285 n + (A159286 n - A159288 n)

end

end A052947.P12473400432024249807

namespace A052947

/-- `A159285(n)+A159286(n)-A159288(n)` -/
def P12473400432024249807.Spec : Prop :=
  ∀ n, P12473400432024249807.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12473400432024249807.correct : P12473400432024249807.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P12473400432024249807.a, A052947.P463279837859997399.a] [A159285, A159285.P11372436055761556826.a, A159286, A159286.P13616221186090484577.a, A159288, A159288.P10953740065741326280.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2], part := [1, 0, -1, -2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 3], [1, 0, -1, -2], [1], 0, 0, []], [[1, -2, 1], [1, 0, -1, -2], [1], 0, 0, []], [[1, 1, 1], [1, 0, -1, -2], [1], 0, 0, []]]}

end A052947

/-! ## A052947.P9499980000859154929

`A107852(n+1)+A014017(n)-A107849(n)`
-/

namespace A052947.P9499980000859154929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107852 (n + 1) + (A014017 n - A107849 n)

end

end A052947.P9499980000859154929

namespace A052947

/-- `A107852(n+1)+A014017(n)-A107849(n)` -/
def P9499980000859154929.Spec : Prop :=
  ∀ n, P9499980000859154929.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9499980000859154929.correct : P9499980000859154929.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P9499980000859154929.a, A052947.P463279837859997399.a] [A014017, A014017.P15686158458271042443.a, A107849, A107849.P13873441260614929916.a, A107852, A107852.P13280134071965113778.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2, 1, 0, -1, -2], part := [1, 0, -1, -2, 1, 0, -1, -2], cofactor := [1, 0, 0, 0, 1], base := 7, partial_sum := 0, terms := [[[1], [1, 0, 0, 0, 1], [1, 0, -1, -2], 0, 0, []], [[1, 2, 1], [1, 0, -1, -2, 1, 0, -1, -2], [1], 0, 0, []], [[0, 1, 2, 2, 2, 1], [1, 0, -1, -2, 1, 0, -1, -2], [1], 1, 0, []]]}

end A052947

/-! ## A052947.P11270478119054751226

`A014017(n)+A107849(n)-A107853(n+1)`
-/

namespace A052947.P11270478119054751226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 n + (A107849 n - A107853 (n + 1))

end

end A052947.P11270478119054751226

namespace A052947

/-- `A014017(n)+A107849(n)-A107853(n+1)` -/
def P11270478119054751226.Spec : Prop :=
  ∀ n, P11270478119054751226.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11270478119054751226.correct : P11270478119054751226.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P11270478119054751226.a, A052947.P463279837859997399.a] [A014017, A014017.P15686158458271042443.a, A107849, A107849.P13873441260614929916.a, A107853, A107853.P9293777139859504616.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2, 1, 0, -1, -2], part := [1, 0, -1, -2, 1, 0, -1, -2], cofactor := [1, 0, 0, 0, 1], base := 7, partial_sum := 0, terms := [[[1], [1, 0, 0, 0, 1], [1, 0, -1, -2], 0, 0, []], [[1, 2, 1], [1, 0, -1, -2, 1, 0, -1, -2], [1], 0, 0, []], [[0, 1, 2, 0, -2, -1], [1, 0, -1, -2, 1, 0, -1, -2], [1], 1, 0, []]]}

end A052947

/-! ## A052947.P9480776158839481553

`A239851(n+1)-A159288(n+1)`
-/

namespace A052947.P9480776158839481553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239851 (n + 1) - A159288 (n + 1)

end

end A052947.P9480776158839481553

namespace A052947

/-- `A239851(n+1)-A159288(n+1)` -/
def P9480776158839481553.Spec : Prop :=
  ∀ n, P9480776158839481553.a n = A052947 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9480776158839481553.correct : P9480776158839481553.Spec := by
  sequence_tactic Tactics.common_recurrence [A052947] [A052947.P9480776158839481553.a, A052947.P463279837859997399.a] [A159288, A159288.P10953740065741326280.a, A239851, A239851.P18317621940561289716.a] {expansion := "canonical", numerator := [1], denominator := [1, 0, -1, -2], common := [1, 0, -1, -2], part := [1, 0, -1, -2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 1, 1], [1, 0, -1, -2], [1], 1, 0, []], [[2, 2, 2], [1, 0, -1, -2], [1], 1, 1, []]]}

end A052947

/-!
# A052948: Expansion of g.f.: (1-2*x)/(1-3*x+2*x^3).

The programs for A052948, the canonical program `A052948.P9538583579706595128` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052948 has offset 0).

The definition of A052948 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-3x+2x^3))` (program `A052948.P9538583579706595128`, by `A052948.P9538583579706595128.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052948.P9538583579706595128

`ogf((1-2x)/(1-3x+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052948

/-- `ogf((1-2x)/(1-3x+2x^3))` -/
def P9538583579706595128.Spec : Prop :=
  ∀ n, P9538583579706595128.a n = A052948 n

theorem P9538583579706595128.correct : P9538583579706595128.Spec := by
  intro n
  simp only [A052948]

end A052948

/-! ## A052948.P17827999622045419821

`3*a(n-1)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A052948.P17827999622045419821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  3 * a (n - 1) - 2 * a (n - 3)

end

end A052948.P17827999622045419821

namespace A052948

/-- `3*a(n-1)-2*a(n-3)` -/
def P17827999622045419821.Spec : Prop :=
  ∀ n, P17827999622045419821.a n = A052948 n

/-- Found by the tactic `generating_function`. -/
theorem P17827999622045419821.correct : P17827999622045419821.Spec := by
  sequence_tactic Tactics.generating_function [A052948] [A052948.P17827999622045419821.a, A052948.P9538583579706595128.a] [] {numerator := [1, -2], denominator := [1, -3, 0, 2], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052948

/-! ## A052948.P12577641781533837759

`floor((sqrt(3)+1)*a(n-1))` with `a(0)=1, a(1)=1, a(2)=3, a(3)=7`
-/

namespace A052948.P12577641781533837759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 7] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 1) * (a (n - 1) : ℝ)⌋

end

end A052948.P12577641781533837759

namespace A052948

/-- `floor((sqrt(3)+1)*a(n-1))` -/
def P12577641781533837759.Spec : Prop :=
  ∀ n, P12577641781533837759.a n = A052948 n

end A052948

/-! ## A052948.P17376413510824557070

`∑[2*(a(n-1)+a(n-2))]` with `a(0)=1, a(1)=0`
-/

namespace A052948.P17376413510824557070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  2 * (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P17376413510824557070

namespace A052948

/-- `∑[2*(a(n-1)+a(n-2))]` -/
def P17376413510824557070.Spec : Prop :=
  ∀ n, (P17376413510824557070.a n : ℤ) = A052948 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17376413510824557070.correct : P17376413510824557070.Spec := by
  sequence_tactic Tactics.keepers_merged [A052948] [A052948.P17376413510824557070.f1, A052948.P17376413510824557070.a, A052948.P9538583579706595128.a] []

end A052948

/-! ## A052948.P5429867347089868305

`2*(a(n-1)+a(n-2))-1` with `a(0)=1, a(1)=1`
-/

namespace A052948.P5429867347089868305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - 1

end

end A052948.P5429867347089868305

namespace A052948

/-- `2*(a(n-1)+a(n-2))-1` -/
def P5429867347089868305.Spec : Prop :=
  ∀ n, P5429867347089868305.a n = A052948 n

/-- Found by the tactic `generating_function`. -/
theorem P5429867347089868305.correct : P5429867347089868305.Spec := by
  sequence_tactic Tactics.generating_function [A052948] [A052948.P5429867347089868305.a, A052948.P9538583579706595128.a] [] {numerator := [1, -2], denominator := [1, -3, 0, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052948

/-! ## A052948.P16717904915490111004

`lcm(2, a(n-1)+a(n-2)-1)+1` with `a(0)=1, a(1)=1`
-/

namespace A052948.P16717904915490111004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.lcm 2 ((a (n - 1) : ℤ) + ((a (n - 2) : ℤ) - 1)) + 1

end

end A052948.P16717904915490111004

namespace A052948

/-- `lcm(2, a(n-1)+a(n-2)-1)+1` -/
def P16717904915490111004.Spec : Prop :=
  ∀ n, (P16717904915490111004.a n : ℤ) = A052948 n

end A052948

/-! ## A052948.P18434968260839086641

`∑[a(n-1)+a(n-2)+a(n-1)+a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A052948.P18434968260839086641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + (f1 (n - 1) + f1 (n - 2)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P18434968260839086641

namespace A052948

/-- `∑[a(n-1)+a(n-2)+a(n-1)+a(n-2)]` -/
def P18434968260839086641.Spec : Prop :=
  ∀ n, (P18434968260839086641.a n : ℤ) = A052948 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18434968260839086641.correct : P18434968260839086641.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052948] [A052948.P18434968260839086641.f1, A052948.P18434968260839086641.a, A052948.P9538583579706595128.a] []

end A052948

/-! ## A052948.P7744326263512374957

`a(n-1)-1+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052948.P7744326263512374957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 1 + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A052948.P7744326263512374957

namespace A052948

/-- `a(n-1)-1+a(n-2)+a(n-1)+a(n-2)` -/
def P7744326263512374957.Spec : Prop :=
  ∀ n, P7744326263512374957.a n = A052948 n

/-- Found by the tactic `generating_function`. -/
theorem P7744326263512374957.correct : P7744326263512374957.Spec := by
  sequence_tactic Tactics.generating_function [A052948] [A052948.P7744326263512374957.a, A052948.P9538583579706595128.a] [] {numerator := [1, -2], denominator := [1, -3, 0, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052948

/-! ## A052948.P2091343345327273070

`a(n-1)-(1-a(n-1)-a(n-2)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A052948.P2091343345327273070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (1 - a (n - 1) - a (n - 2) - a (n - 2))

end

end A052948.P2091343345327273070

namespace A052948

/-- `a(n-1)-(1-a(n-1)-a(n-2)-a(n-2))` -/
def P2091343345327273070.Spec : Prop :=
  ∀ n, P2091343345327273070.a n = A052948 n

/-- Found by the tactic `generating_function`. -/
theorem P2091343345327273070.correct : P2091343345327273070.Spec := by
  sequence_tactic Tactics.generating_function [A052948] [A052948.P2091343345327273070.a, A052948.P9538583579706595128.a] [] {numerator := [1, -2], denominator := [1, -3, 0, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052948

/-! ## A052948.P6832511706247999487

`∑[A028860(n+1)]`
-/

namespace A052948.P6832511706247999487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028860 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P6832511706247999487

namespace A052948

/-- `∑[A028860(n+1)]` -/
def P6832511706247999487.Spec : Prop :=
  ∀ n, P6832511706247999487.a n = A052948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6832511706247999487.correct : P6832511706247999487.Spec := by
  sequence_tactic Tactics.common_recurrence [A052948] [A052948.P6832511706247999487.f1, A052948.P6832511706247999487.a, A052948.P9538583579706595128.a] [A028860, A028860.P5485938680263245250.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -3, 0, 2], common := [1, -3, 0, 2], part := [1, -2, -2], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 0], [1, -2, -2], [1], 1, 0, [2, 1, 2]]]}

end A052948

/-! ## A052948.P1842695692376496955

`∑[A293007(n)]+1`
-/

namespace A052948.P1842695692376496955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052948.P1842695692376496955

namespace A052948

/-- `∑[A293007(n)]+1` -/
def P1842695692376496955.Spec : Prop :=
  ∀ n, P1842695692376496955.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1842695692376496955.correct : P1842695692376496955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P1842695692376496955.f1, A052948.P1842695692376496955.a, A052948.P9538583579706595128.a] [A293007, A293007.P2874444190022530406.a]

end A052948

/-! ## A052948.P1630819739548378386

`A002605(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052948.P1630819739548378386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A002605 n + a (n - 2)

end

end A052948.P1630819739548378386

namespace A052948

/-- `A002605(n)+a(n-2)` -/
def P1630819739548378386.Spec : Prop :=
  ∀ n, P1630819739548378386.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1630819739548378386.correct : P1630819739548378386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P1630819739548378386.a, A052948.P9538583579706595128.a] [A002605, A002605.P4908228614026404610.a]

end A052948

/-! ## A052948.P15397663909986354295

`A152035(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A052948.P15397663909986354295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A152035 (n - 1) + a (n - 1)

end

end A052948.P15397663909986354295

namespace A052948

/-- `A152035(n-1)+a(n-1)` -/
def P15397663909986354295.Spec : Prop :=
  ∀ n, P15397663909986354295.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15397663909986354295.correct : P15397663909986354295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P15397663909986354295.a, A052948.P9538583579706595128.a] [A152035, A152035.P4361442551587740597.a]

end A052948

/-! ## A052948.P647569185418015502

`∑[A002605(n)-A028860(n)]`
-/

namespace A052948.P647569185418015502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n - A028860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P647569185418015502

namespace A052948

/-- `∑[A002605(n)-A028860(n)]` -/
def P647569185418015502.Spec : Prop :=
  ∀ n, P647569185418015502.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P647569185418015502.correct : P647569185418015502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P647569185418015502.f1, A052948.P647569185418015502.a, A052948.P9538583579706595128.a] [A002605, A002605.P4908228614026404610.a, A028860, A028860.P5485938680263245250.a]

end A052948

/-! ## A052948.P17259562355847136334

`ceil(A080040(n)/3)`
-/

namespace A052948.P17259562355847136334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A080040 n : ℚ) / 3⌉

end

end A052948.P17259562355847136334

namespace A052948

/-- `ceil(A080040(n)/3)` -/
def P17259562355847136334.Spec : Prop :=
  ∀ n, P17259562355847136334.a n = A052948 n

end A052948

/-! ## A052948.P1475545438152644185

`A057960(n)-A002605(n)`
-/

namespace A052948.P1475545438152644185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057960 n - A002605 n

end

end A052948.P1475545438152644185

namespace A052948

/-- `A057960(n)-A002605(n)` -/
def P1475545438152644185.Spec : Prop :=
  ∀ n, P1475545438152644185.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1475545438152644185.correct : P1475545438152644185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P1475545438152644185.a, A052948.P9538583579706595128.a] [A002605, A002605.P4908228614026404610.a, A057960, A057960.P10809419106970232820.a]

end A052948

/-! ## A052948.P2392225430756961641

`∑[A026150(n)-A002605(n)]`
-/

namespace A052948.P2392225430756961641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 n - A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P2392225430756961641

namespace A052948

/-- `∑[A026150(n)-A002605(n)]` -/
def P2392225430756961641.Spec : Prop :=
  ∀ n, P2392225430756961641.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2392225430756961641.correct : P2392225430756961641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P2392225430756961641.f1, A052948.P2392225430756961641.a, A052948.P9538583579706595128.a] [A002605, A002605.P4908228614026404610.a, A026150, A026150.P9924932656140297593.a]

end A052948

/-! ## A052948.P12184168265160606607

`∑[A028859(n)-A083337(n)]`
-/

namespace A052948.P12184168265160606607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 n - A083337 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P12184168265160606607

namespace A052948

/-- `∑[A028859(n)-A083337(n)]` -/
def P12184168265160606607.Spec : Prop :=
  ∀ n, P12184168265160606607.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12184168265160606607.correct : P12184168265160606607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P12184168265160606607.f1, A052948.P12184168265160606607.a, A052948.P9538583579706595128.a] [A028859, A028859.P2844454633362135006.a, A083337, A083337.P3424264278947881640.a]

end A052948

/-! ## A052948.P4046376880256210745

`∑[A080040(n)-∑[A026150(n)]]`
-/

namespace A052948.P4046376880256210745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P4046376880256210745

namespace A052948

/-- `∑[A080040(n)-∑[A026150(n)]]` -/
def P4046376880256210745.Spec : Prop :=
  ∀ n, P4046376880256210745.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4046376880256210745.correct : P4046376880256210745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P4046376880256210745.f2, A052948.P4046376880256210745.f1, A052948.P4046376880256210745.a, A052948.P9538583579706595128.a] [A026150, A026150.P9924932656140297593.a, A080040, A080040.P13554563392356567984.a]

end A052948

/-! ## A052948.P4811364391594957736

`A002605(n+1)-∑[A002605(n)]`
-/

namespace A052948.P4811364391594957736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052948.P4811364391594957736

namespace A052948

/-- `A002605(n+1)-∑[A002605(n)]` -/
def P4811364391594957736.Spec : Prop :=
  ∀ n, P4811364391594957736.a n = A052948 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4811364391594957736.correct : P4811364391594957736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052948] [A052948.P4811364391594957736.f1, A052948.P4811364391594957736.a, A052948.P9538583579706595128.a] [A002605, A002605.P4908228614026404610.a]

end A052948

/-!
# A052949: Expansion of (2-4*x+x^3)/((1-x)*(1-2*x-x^2+x^3)).

The programs for A052949, the canonical program `A052949.P8385732411221850163` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052949 has offset 0).

The definition of A052949 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-4x+x^3)/(1-3x+x^2+2x^3-x^4))` (program `A052949.P8385732411221850163`, by `A052949.P8385732411221850163.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052949.P8385732411221850163

`ogf((2-4x+x^3)/(1-3x+x^2+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052949

/-- `ogf((2-4x+x^3)/(1-3x+x^2+2x^3-x^4))` -/
def P8385732411221850163.Spec : Prop :=
  ∀ n, P8385732411221850163.a n = A052949 n

theorem P8385732411221850163.correct : P8385732411221850163.Spec := by
  intro n
  simp only [A052949]

end A052949

/-! ## A052949.P10592633672897750249

`2*a(n-1)+a(n-2)-a(n-3)-1` with `a(0)=2, a(1)=2, a(2)=4`
-/

namespace A052949.P10592633672897750249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 4] fun n a =>
  2 * a (n - 1) + a (n - 2) - a (n - 3) - 1

end

end A052949.P10592633672897750249

namespace A052949

/-- `2*a(n-1)+a(n-2)-a(n-3)-1` -/
def P10592633672897750249.Spec : Prop :=
  ∀ n, P10592633672897750249.a n = A052949 n

/-- Found by the tactic `generating_function`. -/
theorem P10592633672897750249.correct : P10592633672897750249.Spec := by
  sequence_tactic Tactics.generating_function [A052949] [A052949.P10592633672897750249.a, A052949.P8385732411221850163.a] [] {numerator := [2, -4, 0, 1], denominator := [1, -3, 1, 2, -1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052949

/-! ## A052949.P4781741044708201852

`A077998(n)+1`
-/

namespace A052949.P4781741044708201852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077998 n + 1

end

end A052949.P4781741044708201852

namespace A052949

/-- `A077998(n)+1` -/
def P4781741044708201852.Spec : Prop :=
  ∀ n, P4781741044708201852.a n = A052949 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4781741044708201852.correct : P4781741044708201852.Spec := by
  sequence_tactic Tactics.common_recurrence [A052949] [A052949.P4781741044708201852.a, A052949.P8385732411221850163.a] [A077998, A077998.P10353918802167166776.a] {expansion := "canonical", numerator := [2, -4, 0, 1], denominator := [1, -3, 1, 2, -1], common := [1, -3, 1, 2, -1], part := [1, -3, 1, 2, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, -1], [1, -2, -1, 1], [1, -1], 0, 0, []]]}

end A052949

/-! ## A052949.P14798224301728639301

`A106803(1+n)+1`
-/

namespace A052949.P14798224301728639301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106803 (1 + n) + 1

end

end A052949.P14798224301728639301

namespace A052949

/-- `A106803(1+n)+1` -/
def P14798224301728639301.Spec : Prop :=
  ∀ n, P14798224301728639301.a n = A052949 n

end A052949

/-! ## A052949.P9353089402508875316

`A038196(2*n)+1`
-/

namespace A052949.P9353089402508875316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038196 (2 * n) + 1

end

end A052949.P9353089402508875316

namespace A052949

/-- `A038196(2*n)+1` -/
def P9353089402508875316.Spec : Prop :=
  ∀ n, P9353089402508875316.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9353089402508875316.correct : P9353089402508875316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P9353089402508875316.a, A052949.P8385732411221850163.a] [A038196, A038196.P11643554112437182655.a]

end A052949

/-! ## A052949.P12061574114215869201

`A120771(3*n)+1`
-/

namespace A052949.P12061574114215869201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120771 (3 * n) + 1

end

end A052949.P12061574114215869201

namespace A052949

/-- `A120771(3*n)+1` -/
def P12061574114215869201.Spec : Prop :=
  ∀ n, P12061574114215869201.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12061574114215869201.correct : P12061574114215869201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P12061574114215869201.a, A052949.P8385732411221850163.a] [A120771, A120771.P16998238347490678419.a]

end A052949

/-! ## A052949.P4157780196656215423

`A187070(2*(n+1))+1`
-/

namespace A052949.P4157780196656215423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187070 (2 * (n + 1)) + 1

end

end A052949.P4157780196656215423

namespace A052949

/-- `A187070(2*(n+1))+1` -/
def P4157780196656215423.Spec : Prop :=
  ∀ n, P4157780196656215423.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4157780196656215423.correct : P4157780196656215423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P4157780196656215423.a, A052949.P8385732411221850163.a] [A187070, A187070.P4477383099436312150.a]

end A052949

/-! ## A052949.P4831226365090915956

`A187068(2*(n+2))+1`
-/

namespace A052949.P4831226365090915956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187068 (2 * (n + 2)) + 1

end

end A052949.P4831226365090915956

namespace A052949

/-- `A187068(2*(n+2))+1` -/
def P4831226365090915956.Spec : Prop :=
  ∀ n, P4831226365090915956.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4831226365090915956.correct : P4831226365090915956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P4831226365090915956.a, A052949.P8385732411221850163.a] [A187068, A187068.P6219689814955623179.a]

end A052949

/-! ## A052949.P2129672442092564353

`A219788(n-1)+a(n-1)` with `a(0)=2, a(1)=2`
-/

namespace A052949.P2129672442092564353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A219788 (n - 1) + a (n - 1)

end

end A052949.P2129672442092564353

namespace A052949

/-- `A219788(n-1)+a(n-1)` -/
def P2129672442092564353.Spec : Prop :=
  ∀ n, P2129672442092564353.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2129672442092564353.correct : P2129672442092564353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P2129672442092564353.a, A052949.P8385732411221850163.a] [A219788, A219788.P7710788993451539248.a]

end A052949

/-! ## A052949.P4534896863690565652

`A006356(A289207(n+1))+1`
-/

namespace A052949.P4534896863690565652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 (A289207 (n + 1)).toNat + 1

end

end A052949.P4534896863690565652

namespace A052949

/-- `A006356(A289207(n+1))+1` -/
def P4534896863690565652.Spec : Prop :=
  ∀ n, P4534896863690565652.a n = A052949 n

end A052949

/-! ## A052949.P11046276528479388656

`A006356(A004273(n)-n)+1`
-/

namespace A052949.P11046276528479388656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 (A004273 n - (n : ℤ)).toNat + 1

end

end A052949.P11046276528479388656

namespace A052949

/-- `A006356(A004273(n)-n)+1` -/
def P11046276528479388656.Spec : Prop :=
  ∀ n, P11046276528479388656.a n = A052949 n

end A052949

/-! ## A052949.P8518423632870873574

`A006054(n)+∑[A006054(n)]+2`
-/

namespace A052949.P8518423632870873574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 n + (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A052949.P8518423632870873574

namespace A052949

/-- `A006054(n)+∑[A006054(n)]+2` -/
def P8518423632870873574.Spec : Prop :=
  ∀ n, P8518423632870873574.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8518423632870873574.correct : P8518423632870873574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P8518423632870873574.f1, A052949.P8518423632870873574.a, A052949.P8385732411221850163.a] [A006054, A006054.P6995981439893481194.a]

end A052949

/-! ## A052949.P15355455827898956366

`A187069(2*n+1)+A187069(2*n)+1`
-/

namespace A052949.P15355455827898956366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187069 (2 * n + 1) + (A187069 (2 * n) + 1)

end

end A052949.P15355455827898956366

namespace A052949

/-- `A187069(2*n+1)+A187069(2*n)+1` -/
def P15355455827898956366.Spec : Prop :=
  ∀ n, P15355455827898956366.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15355455827898956366.correct : P15355455827898956366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P15355455827898956366.a, A052949.P8385732411221850163.a] [A187069, A187069.P13047079450201232051.a]

end A052949

/-! ## A052949.P11728784721632071233

`Δ[A006054(n+1)]+1`
-/

namespace A052949.P11728784721632071233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A052949.P11728784721632071233

namespace A052949

/-- `Δ[A006054(n+1)]+1` -/
def P11728784721632071233.Spec : Prop :=
  ∀ n, P11728784721632071233.a n = A052949 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11728784721632071233.correct : P11728784721632071233.Spec := by
  sequence_tactic Tactics.common_recurrence [A052949] [A052949.P11728784721632071233.f1, A052949.P11728784721632071233.a, A052949.P8385732411221850163.a] [A006054, A006054.P6995981439893481194.a] {expansion := "canonical", numerator := [2, -4, 0, 1], denominator := [1, -3, 1, 2, -1], common := [1, -3, 1, 2, -1], part := [1, -3, 1, 2, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1, -1], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1, -1], 2, 0, [3, 1, 2, 3]]]}

end A052949

/-! ## A052949.P13176594907431458373

`A052994(n+1)/2+1`
-/

namespace A052949.P13176594907431458373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052994 (n + 1) : ℚ) / 2 + 1

end

end A052949.P13176594907431458373

namespace A052949

/-- `A052994(n+1)/2+1` -/
def P13176594907431458373.Spec : Prop :=
  ∀ n, P13176594907431458373.a n = (A052949 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13176594907431458373.correct : P13176594907431458373.Spec := by
  sequence_tactic Tactics.common_recurrence [A052949] [A052949.P13176594907431458373.a, A052949.P8385732411221850163.a] [A052994, A052994.P13708226293346517540.a] {expansion := "canonical", numerator := [2, -4, 0, 1], denominator := [1, -3, 1, 2, -1], common := [1, -3, 1, 2, -1], part := [1, -3, 1, 2, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 2, -2], [1, -2, -1, 1], [1, -1], 1, 0, []]]}

end A052949

/-! ## A052949.P17196843690447343702

`A060827(2*n)/2+1`
-/

namespace A052949.P17196843690447343702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060827 (2 * n) : ℚ) / 2 + 1

end

end A052949.P17196843690447343702

namespace A052949

/-- `A060827(2*n)/2+1` -/
def P17196843690447343702.Spec : Prop :=
  ∀ n, P17196843690447343702.a n = (A052949 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17196843690447343702.correct : P17196843690447343702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P17196843690447343702.a, A052949.P8385732411221850163.a] [A060827, A060827.P15751382796492742172.a, A038196, A038196.P11643554112437182655.a]

end A052949

/-! ## A052949.P3469959784340849250

`A052534(n)+2-a(n-1)` with `a(0)=2`
-/

namespace A052949.P3469959784340849250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A052534 n + (2 - a (n - 1))

end

end A052949.P3469959784340849250

namespace A052949

/-- `A052534(n)+2-a(n-1)` -/
def P3469959784340849250.Spec : Prop :=
  ∀ n, P3469959784340849250.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3469959784340849250.correct : P3469959784340849250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P3469959784340849250.a, A052949.P8385732411221850163.a] [A052534, A052534.P16324848332930477974.a]

end A052949

/-! ## A052949.P9033364888679832183

`∑[abs(Δ[A199853(n)])]`
-/

namespace A052949.P9033364888679832183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199853 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052949.P9033364888679832183

namespace A052949

/-- `∑[abs(Δ[A199853(n)])]` -/
def P9033364888679832183.Spec : Prop :=
  ∀ n, P9033364888679832183.a n = A052949 n

end A052949

/-! ## A052949.P2753898692559417643

`1-A199853(n+1)`
-/

namespace A052949.P2753898692559417643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A199853 (n + 1)

end

end A052949.P2753898692559417643

namespace A052949

/-- `1-A199853(n+1)` -/
def P2753898692559417643.Spec : Prop :=
  ∀ n, P2753898692559417643.a n = A052949 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2753898692559417643.correct : P2753898692559417643.Spec := by
  sequence_tactic Tactics.common_recurrence [A052949] [A052949.P2753898692559417643.a, A052949.P8385732411221850163.a] [A199853, A199853.P10456544899544856937.a] {expansion := "canonical", numerator := [2, -4, 0, 1], denominator := [1, -3, 1, 2, -1], common := [1, -3, 1, 2, -1], part := [1, -3, 1, 2, -1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, -3, 0, 1], [1, -2, -1, 1], [1, -1], 1, 0, []]]}

end A052949

/-! ## A052949.P2122057816523260780

`Δ[Δ[A187069(2*n+1)]]+1`
-/

namespace A052949.P2122057816523260780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187069 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A052949.P2122057816523260780

namespace A052949

/-- `Δ[Δ[A187069(2*n+1)]]+1` -/
def P2122057816523260780.Spec : Prop :=
  ∀ n, P2122057816523260780.a n = A052949 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2122057816523260780.correct : P2122057816523260780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052949] [A052949.P2122057816523260780.f2, A052949.P2122057816523260780.f1, A052949.P2122057816523260780.a, A052949.P8385732411221850163.a] [A187069, A187069.P13047079450201232051.a]

end A052949

/-!
# A052950: Expansion of (2-3*x-x^2+x^3)/((1-x)*(1+x)*(1-2*x)).

The programs for A052950, the canonical program `A052950.P4577545658812118653` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052950 has offset 0).

The definition of A052950 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-3x-x^2+x^3)/(1-2x-x^2+2x^3))` (program `A052950.P4577545658812118653`, by `A052950.P4577545658812118653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052950.P4577545658812118653

`ogf((2-3x-x^2+x^3)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052950

/-- `ogf((2-3x-x^2+x^3)/(1-2x-x^2+2x^3))` -/
def P4577545658812118653.Spec : Prop :=
  ∀ n, P4577545658812118653.a n = A052950 n

theorem P4577545658812118653.correct : P4577545658812118653.Spec := by
  intro n
  simp only [A052950]

end A052950

/-! ## A052950.P3532944129336603946

`a(n-1)+2*a(n-2)-1` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A052950.P3532944129336603946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 1

end

end A052950.P3532944129336603946

namespace A052950

/-- `a(n-1)+2*a(n-2)-1` -/
def P3532944129336603946.Spec : Prop :=
  ∀ n, P3532944129336603946.a n = A052950 n

/-- Found by the tactic `generating_function`. -/
theorem P3532944129336603946.correct : P3532944129336603946.Spec := by
  sequence_tactic Tactics.generating_function [A052950] [A052950.P3532944129336603946.a, A052950.P4577545658812118653.a] [] {numerator := [2, -3, -1, 1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052950

/-! ## A052950.P3253114433770909970

`∑[ogf((-2+3x+x^2-x^3)/(-1+x+2x^2))]`
-/

namespace A052950.P3253114433770909970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -1, 1] [1, -1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052950.P3253114433770909970

namespace A052950

/-- `∑[ogf((-2+3x+x^2-x^3)/(-1+x+2x^2))]` -/
def P3253114433770909970.Spec : Prop :=
  ∀ n, P3253114433770909970.a n = A052950 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3253114433770909970.correct : P3253114433770909970.Spec := by
  sequence_tactic Tactics.common_recurrence [A052950] [A052950.P3253114433770909970.f1, A052950.P3253114433770909970.a, A052950.P4577545658812118653.a] [] {expansion := "canonical", numerator := [2, -3, -1, 1], denominator := [1, -2, -1, 2], common := [1, -2, -1, 2], part := [1, -1, -2], cofactor := [1], base := 4, partial_sum := 1, terms := [[[2, -3, -1, 1], [1, -1, -2], [1], 0, 0, []]]}

end A052950

/-! ## A052950.P4129147191543209797

`ceil(2^(n-1))+log2(gcd(2, n))`
-/

namespace A052950.P4129147191543209797
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A052950.P4129147191543209797

namespace A052950

/-- `ceil(2^(n-1))+log2(gcd(2, n))` -/
def P4129147191543209797.Spec : Prop :=
  ∀ n, P4129147191543209797.a n = (A052950 n : ℝ)

end A052950

/-! ## A052950.P449848160781837752

`char[2*n]+ceil(2^(n-1))`
-/

namespace A052950.P449848160781837752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A052950.P449848160781837752

namespace A052950

/-- `char[2*n]+ceil(2^(n-1))` -/
def P449848160781837752.Spec : Prop :=
  ∀ n, P449848160781837752.a n = A052950 n

end A052950

/-! ## A052950.P3548620042070333337

`ceil(2^(n-1)+(n+1)%2)`
-/

namespace A052950.P3548620042070333337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (((n + 1) % 2 : ℕ) : ℚ)⌉

end

end A052950.P3548620042070333337

namespace A052950

/-- `ceil(2^(n-1)+(n+1)%2)` -/
def P3548620042070333337.Spec : Prop :=
  ∀ n, P3548620042070333337.a n = A052950 n

end A052950

/-! ## A052950.P16881575882292876246

`ceil(and(1, n+1)+2^(n-1))`
-/

namespace A052950.P16881575882292876246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 1 (n + 1) : ℚ) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A052950.P16881575882292876246

namespace A052950

/-- `ceil(and(1, n+1)+2^(n-1))` -/
def P16881575882292876246.Spec : Prop :=
  ∀ n, P16881575882292876246.a n = A052950 n

end A052950

/-! ## A052950.P2396280011742419062

`round(and(1, n+1)+2^(n-1))`
-/

namespace A052950.P2396280011742419062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.land 1 (n + 1) : ℚ) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A052950.P2396280011742419062

namespace A052950

/-- `round(and(1, n+1)+2^(n-1))` -/
def P2396280011742419062.Spec : Prop :=
  ∀ n, P2396280011742419062.a n = A052950 n

end A052950

/-! ## A052950.P6087465353851468756

`abs(ceil(2^(n-1))+or(1, n)-n)`
-/

namespace A052950.P6087465353851468756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ + (Nat.lor 1 n : ℤ) - (n : ℤ)|

end

end A052950.P6087465353851468756

namespace A052950

/-- `abs(ceil(2^(n-1))+or(1, n)-n)` -/
def P6087465353851468756.Spec : Prop :=
  ∀ n, P6087465353851468756.a n = A052950 n

end A052950

/-! ## A052950.P11920002105362495983

`xor(1, 2*a(n-1)-n%2)` with `a(0)=2, a(1)=1`
-/

namespace A052950.P11920002105362495983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  Int.xor 1 (2 * a (n - 1) - ((n % 2 : ℕ) : ℤ))

end

end A052950.P11920002105362495983

namespace A052950

/-- `xor(1, 2*a(n-1)-n%2)` -/
def P11920002105362495983.Spec : Prop :=
  ∀ n, P11920002105362495983.a n = A052950 n

end A052950

/-! ## A052950.P8024431558655784792

`xor(1, 2*a(n-1)-and(1, n))` with `a(0)=2, a(1)=1`
-/

namespace A052950.P8024431558655784792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  Int.xor 1 (2 * a (n - 1) - (Nat.land 1 n : ℤ))

end

end A052950.P8024431558655784792

namespace A052950

/-- `xor(1, 2*a(n-1)-and(1, n))` -/
def P8024431558655784792.Spec : Prop :=
  ∀ n, P8024431558655784792.a n = A052950 n

end A052950

/-! ## A052950.P12401195706469106500

`a(n-2)+a(n-1)+a(n-2)-1` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A052950.P12401195706469106500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  a (n - 2) + a (n - 1) + a (n - 2) - 1

end

end A052950.P12401195706469106500

namespace A052950

/-- `a(n-2)+a(n-1)+a(n-2)-1` -/
def P12401195706469106500.Spec : Prop :=
  ∀ n, P12401195706469106500.a n = A052950 n

/-- Found by the tactic `generating_function`. -/
theorem P12401195706469106500.correct : P12401195706469106500.Spec := by
  sequence_tactic Tactics.generating_function [A052950] [A052950.P12401195706469106500.a, A052950.P4577545658812118653.a] [] {numerator := [2, -3, -1, 1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052950

/-! ## A052950.P13405328173180605313

`A103204(n)-a(n-1)` with `a(0)=2, a(1)=1`
-/

namespace A052950.P13405328173180605313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A103204 n - a (n - 1)

end

end A052950.P13405328173180605313

namespace A052950

/-- `A103204(n)-a(n-1)` -/
def P13405328173180605313.Spec : Prop :=
  ∀ n, P13405328173180605313.a n = A052950 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13405328173180605313.correct : P13405328173180605313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052950] [A052950.P13405328173180605313.a, A052950.P4577545658812118653.a] [A103204, A103204.P2797031779180736580.a]

end A052950

/-! ## A052950.P1879459833020161391

`ceil(char[2*n]+A000079(n)/2)`
-/

namespace A052950.P1879459833020161391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + (A000079 n : ℚ) / 2⌉

end

end A052950.P1879459833020161391

namespace A052950

/-- `ceil(char[2*n]+A000079(n)/2)` -/
def P1879459833020161391.Spec : Prop :=
  ∀ n, P1879459833020161391.a n = A052950 n

end A052950

/-! ## A052950.P12462608857413367957

`Δ[A131577(n)+A110654(n)]`
-/

namespace A052950.P12462608857413367957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A110654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052950.P12462608857413367957

namespace A052950

/-- `Δ[A131577(n)+A110654(n)]` -/
def P12462608857413367957.Spec : Prop :=
  ∀ n, P12462608857413367957.a n = A052950 n

end A052950

/-! ## A052950.P878556088032501948

`Δ[A094373(n)+Δ[A002620(n)]]`
-/

namespace A052950.P878556088032501948
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052950.P878556088032501948

namespace A052950

/-- `Δ[A094373(n)+Δ[A002620(n)]]` -/
def P878556088032501948.Spec : Prop :=
  ∀ n, P878556088032501948.a n = A052950 n

end A052950

/-! ## A052950.P18163564131814966056

`Δ[A110654(n)+Δ[A011782(n)]]`
-/

namespace A052950.P18163564131814966056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052950.P18163564131814966056

namespace A052950

/-- `Δ[A110654(n)+Δ[A011782(n)]]` -/
def P18163564131814966056.Spec : Prop :=
  ∀ n, P18163564131814966056.a n = A052950 n

end A052950

/-! ## A052950.P12227346269952001427

`ceil(Δ[A167167(2*n)/A167167(n+1)])`
-/

namespace A052950.P12227346269952001427
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167167 (2 * n) : ℚ) / (A167167 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A052950.P12227346269952001427

namespace A052950

/-- `ceil(Δ[A167167(2*n)/A167167(n+1)])` -/
def P12227346269952001427.Spec : Prop :=
  ∀ n, P12227346269952001427.a n = A052950 n

end A052950

/-! ## A052950.P7712547075525110154

`A099627(A084263(n)-n)`
-/

namespace A052950.P7712547075525110154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 (A084263 n - (n : ℤ)).toNat

end

end A052950.P7712547075525110154

namespace A052950

/-- `A099627(A084263(n)-n)` -/
def P7712547075525110154.Spec : Prop :=
  ∀ n, P7712547075525110154.a n = A052950 n

end A052950

/-! ## A052950.P6398064872719589684

`A131816(A125577(n))`
-/

namespace A052950.P6398064872719589684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131816 (A125577 n).toNat

end

end A052950.P6398064872719589684

namespace A052950

/-- `A131816(A125577(n))` -/
def P6398064872719589684.Spec : Prop :=
  ∀ n, P6398064872719589684.a n = A052950 n

end A052950

/-!
# A052951: Expansion of (1 + x - 2*x^2)/(1 - 2*x)^2.

The programs for A052951, the canonical program `A052951.P1560363449655335714` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052951 has offset 0).

The definition of A052951 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-2x^2)/(1-4x+4x^2))` (program `A052951.P1560363449655335714`, by `A052951.P1560363449655335714.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052951.P1560363449655335714

`ogf((1+x-2x^2)/(1-4x+4x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052951

/-- `ogf((1+x-2x^2)/(1-4x+4x^2))` -/
def P1560363449655335714.Spec : Prop :=
  ∀ n, P1560363449655335714.a n = A052951 n

theorem P1560363449655335714.correct : P1560363449655335714.Spec := by
  intro n
  simp only [A052951]

end A052951

/-! ## A052951.P10897564461950369460

`4*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=5, a(2)=14`
-/

namespace A052951.P10897564461950369460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 14] fun n a =>
  4 * (a (n - 1) - a (n - 2))

end

end A052951.P10897564461950369460

namespace A052951

/-- `4*(a(n-1)-a(n-2))` -/
def P10897564461950369460.Spec : Prop :=
  ∀ n, P10897564461950369460.a n = A052951 n

/-- Found by the tactic `generating_function`. -/
theorem P10897564461950369460.correct : P10897564461950369460.Spec := by
  sequence_tactic Tactics.generating_function [A052951] [A052951.P10897564461950369460.a, A052951.P1560363449655335714.a] [] {numerator := [1, 1, -2], denominator := [1, -4, 4], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052951

/-! ## A052951.P6555577597435111989

`floor((3/2+n)*2^n)`
-/

namespace A052951.P6555577597435111989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 : ℚ) / 2 + (n : ℚ)) * (2 ^ n : ℚ)⌋

end

end A052951.P6555577597435111989

namespace A052951

/-- `floor((3/2+n)*2^n)` -/
def P6555577597435111989.Spec : Prop :=
  ∀ n, P6555577597435111989.a n = A052951 n

end A052951

/-! ## A052951.P5264587818859078453

`2*a(n-1)+2^n` with `a(0)=1, a(1)=5`
-/

namespace A052951.P5264587818859078453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * a (n - 1) + 2 ^ n

end

end A052951.P5264587818859078453

namespace A052951

/-- `2*a(n-1)+2^n` -/
def P5264587818859078453.Spec : Prop :=
  ∀ n, (P5264587818859078453.a n : ℤ) = A052951 n

/-- Found by the tactic `generating_function`. -/
theorem P5264587818859078453.correct : P5264587818859078453.Spec := by
  sequence_tactic Tactics.generating_function [A052951] [A052951.P5264587818859078453.a, A052951.P1560363449655335714.a] [] {numerator := [1, 1, -2], denominator := [1, -4, 4], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052951

/-! ## A052951.P16936444976857937685

`2^(n-1)*record[xor(1, n+3)]`
-/

namespace A052951.P16936444976857937685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A052951.P16936444976857937685

namespace A052951

/-- `2^(n-1)*record[xor(1, n+3)]` -/
def P16936444976857937685.Spec : Prop :=
  ∀ n, P16936444976857937685.a n = (A052951 n : ℚ)

end A052951

/-! ## A052951.P17502561255366257457

`a(n-1)+a(n-1)+2^n` with `a(0)=1, a(1)=5`
-/

namespace A052951.P17502561255366257457
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 1) + (a (n - 1) + 2 ^ n)

end

end A052951.P17502561255366257457

namespace A052951

/-- `a(n-1)+a(n-1)+2^n` -/
def P17502561255366257457.Spec : Prop :=
  ∀ n, (P17502561255366257457.a n : ℤ) = A052951 n

/-- Found by the tactic `generating_function`. -/
theorem P17502561255366257457.correct : P17502561255366257457.Spec := by
  sequence_tactic Tactics.generating_function [A052951] [A052951.P17502561255366257457.a, A052951.P1560363449655335714.a] [] {numerator := [1, 1, -2], denominator := [1, -4, 4], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052951

/-! ## A052951.P9928728786485310727

`∑[A386270(n+1)]`
-/

namespace A052951.P9928728786485310727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386270 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052951.P9928728786485310727

namespace A052951

/-- `∑[A386270(n+1)]` -/
def P9928728786485310727.Spec : Prop :=
  ∀ n, P9928728786485310727.a n = A052951 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9928728786485310727.correct : P9928728786485310727.Spec := by
  sequence_tactic Tactics.common_recurrence [A052951] [A052951.P9928728786485310727.f1, A052951.P9928728786485310727.a, A052951.P1560363449655335714.a] [A386270, A386270.P12520224299471244233.a] {expansion := "canonical", numerator := [1, 1, -2], denominator := [1, -4, 4], common := [1, -5, 8, -4], part := [1, -4, 4], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[0, 1, 0, -3, 2], [1, -4, 4], [1], 1, 0, []]]}

end A052951

/-! ## A052951.P6188060444522821590

`2^(n-1)*A130773(n+1)`
-/

namespace A052951.P6188060444522821590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A130773 (n + 1) : ℚ)

end

end A052951.P6188060444522821590

namespace A052951

/-- `2^(n-1)*A130773(n+1)` -/
def P6188060444522821590.Spec : Prop :=
  ∀ n, P6188060444522821590.a n = (A052951 n : ℚ)

end A052951

/-! ## A052951.P7190831067506340865

`2^(n-1)*A140139(n+2)`
-/

namespace A052951.P7190831067506340865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A140139 (n + 2) : ℚ)

end

end A052951.P7190831067506340865

namespace A052951

/-- `2^(n-1)*A140139(n+2)` -/
def P7190831067506340865.Spec : Prop :=
  ∀ n, P7190831067506340865.a n = (A052951 n : ℚ)

end A052951

/-! ## A052951.P16381566578953815701

`2^(n-1)*A163985(n+2)`
-/

namespace A052951.P16381566578953815701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A163985 (n + 2) : ℚ)

end

end A052951.P16381566578953815701

namespace A052951

/-- `2^(n-1)*A163985(n+2)` -/
def P16381566578953815701.Spec : Prop :=
  ∀ n, P16381566578953815701.a n = (A052951 n : ℚ)

end A052951

/-! ## A052951.P4547360180385435223

`A036289(n)+A003945(n)`
-/

namespace A052951.P4547360180385435223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A003945 n

end

end A052951.P4547360180385435223

namespace A052951

/-- `A036289(n)+A003945(n)` -/
def P4547360180385435223.Spec : Prop :=
  ∀ n, P4547360180385435223.a n = A052951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4547360180385435223.correct : P4547360180385435223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052951] [A052951.P4547360180385435223.a, A052951.P1560363449655335714.a] [A003945, A003945.P12788170286662564492.a, A036289, A036289.P13525419631139213940.a]

end A052951

/-! ## A052951.P13348569435481211833

`A052549(n)+A000337(n)`
-/

namespace A052951.P13348569435481211833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052549 n + A000337 n

end

end A052951.P13348569435481211833

namespace A052951

/-- `A052549(n)+A000337(n)` -/
def P13348569435481211833.Spec : Prop :=
  ∀ n, P13348569435481211833.a n = A052951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13348569435481211833.correct : P13348569435481211833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052951] [A052951.P13348569435481211833.a, A052951.P1560363449655335714.a] [A000337, A000337.P10298485350018343423.a, A052549, A052549.P17972618579142578720.a]

end A052951

/-! ## A052951.P8737883521110388104

`A055010(n)+A002064(n)`
-/

namespace A052951.P8737883521110388104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n + A002064 n

end

end A052951.P8737883521110388104

namespace A052951

/-- `A055010(n)+A002064(n)` -/
def P8737883521110388104.Spec : Prop :=
  ∀ n, P8737883521110388104.a n = A052951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8737883521110388104.correct : P8737883521110388104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052951] [A052951.P8737883521110388104.a, A052951.P1560363449655335714.a] [A002064, A002064.P16424863031535762998.a, A055010, A055010.P5809687151668349460.a]

end A052951

/-! ## A052951.P17391909354380250407

`A094373(n)+A087323(n)`
-/

namespace A052951.P17391909354380250407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n + A087323 n

end

end A052951.P17391909354380250407

namespace A052951

/-- `A094373(n)+A087323(n)` -/
def P17391909354380250407.Spec : Prop :=
  ∀ n, P17391909354380250407.a n = A052951 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17391909354380250407.correct : P17391909354380250407.Spec := by
  sequence_tactic Tactics.common_recurrence [A052951] [A052951.P17391909354380250407.a, A052951.P1560363449655335714.a] [A087323, A087323.P14968093904984587548.a, A094373, A094373.P16878444854315470639.a] {expansion := "canonical", numerator := [1, 1, -2], denominator := [1, -4, 4], common := [1, -7, 18, -20, 8], part := [1, -7, 18, -20, 8], cofactor := [1, -3, 2], base := 5, partial_sum := 0, terms := [[[1, -1, -1], [1, -3, 2], [1, -4, 4], 0, 0, []]]}

end A052951

/-! ## A052951.P4975775237747201517

`A179744(n)+A069229(n)`
-/

namespace A052951.P4975775237747201517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179744 n + A069229 n

end

end A052951.P4975775237747201517

namespace A052951

/-- `A179744(n)+A069229(n)` -/
def P4975775237747201517.Spec : Prop :=
  ∀ n, P4975775237747201517.a n = A052951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4975775237747201517.correct : P4975775237747201517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052951] [A052951.P4975775237747201517.a, A052951.P1560363449655335714.a] [A069229, A069229.P9777305323734948243.a, A179744, A179744.P10369720739337931706.a]

end A052951

/-! ## A052951.P4926055917995652996

`A133086(n)+A129953(n)`
-/

namespace A052951.P4926055917995652996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133086 n + A129953 n

end

end A052951.P4926055917995652996

namespace A052951

/-- `A133086(n)+A129953(n)` -/
def P4926055917995652996.Spec : Prop :=
  ∀ n, P4926055917995652996.a n = A052951 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4926055917995652996.correct : P4926055917995652996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052951] [A052951.P4926055917995652996.a, A052951.P1560363449655335714.a] [A129953, A129953.P2036751280986642059.a, A133086, A133086.P13664748565593643039.a, A129952, A129952.P17553488655830504930.a]

end A052951

/-! ## A052951.P15457097913534439405

`A087447(n+1)+A001787(n)`
-/

namespace A052951.P15457097913534439405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087447 (n + 1) + A001787 n

end

end A052951.P15457097913534439405

namespace A052951

/-- `A087447(n+1)+A001787(n)` -/
def P15457097913534439405.Spec : Prop :=
  ∀ n, P15457097913534439405.a n = A052951 n

end A052951

/-! ## A052951.P955531403161931403

`A131577(n)+A001787(n+1)`
-/

namespace A052951.P955531403161931403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A001787 (n + 1)

end

end A052951.P955531403161931403

namespace A052951

/-- `A131577(n)+A001787(n+1)` -/
def P955531403161931403.Spec : Prop :=
  ∀ n, P955531403161931403.a n = A052951 n

end A052951

/-! ## A052951.P13378900094511216846

`A087323(n)+A131577(n)+1`
-/

namespace A052951.P13378900094511216846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087323 n + (A131577 n + 1)

end

end A052951.P13378900094511216846

namespace A052951

/-- `A087323(n)+A131577(n)+1` -/
def P13378900094511216846.Spec : Prop :=
  ∀ n, P13378900094511216846.a n = A052951 n

end A052951

/-! ## A052951.P16134523303391206655

`A155559(n)+A128135(n+1)`
-/

namespace A052951.P16134523303391206655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + A128135 (n + 1)

end

end A052951.P16134523303391206655

namespace A052951

/-- `A155559(n)+A128135(n+1)` -/
def P16134523303391206655.Spec : Prop :=
  ∀ n, P16134523303391206655.a n = A052951 n

end A052951

/-!
# A052952: a(n) = Fibonacci(n+2) - (1-(-1)^n)/2.

The programs for A052952, the canonical program `A052952.P14817173793348127008` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052952 has offset 0).

The definition of A052952 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+2)-(1-(-1)^n)/2` (program `A052952.P6829204182526995708`, by `A052952.P6829204182526995708.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052952.P4564117282508843716

`ogf(1/(1-x-2x^2+x^3+x^4))`
-/

namespace A052952.P4564117282508843716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -2, 1, 1] n

end

end A052952.P4564117282508843716

namespace A052952

/-- `ogf(1/(1-x-2x^2+x^3+x^4))` -/
def P4564117282508843716.Spec : Prop :=
  ∀ n, P4564117282508843716.a n = A052952 n

/-- Found by the tactic `generating_function`. -/
theorem P4564117282508843716.correct : P4564117282508843716.Spec := by
  sequence_tactic Tactics.generating_function [A052952] [A052952.P4564117282508843716.a, A052952.P14817173793348127008.a] [] {numerator := [1], denominator := [1, -1, -2, 1, 1], expansion := "program", seeds := 3, shifts := [2, 3], features := []}

end A052952

/-! ## A052952.P14817173793348127008

`2*a(n-2)+a(n-3)+1` with `a(0)=1, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052952

/-- `2*a(n-2)+a(n-3)+1` -/
def P14817173793348127008.Spec : Prop :=
  ∀ n, (P14817173793348127008.a n : ℤ) = A052952 n

theorem P14817173793348127008.correct : P14817173793348127008.Spec := by
  intro n
  simp only [A052952]

end A052952

/-! ## A052952.P15281083112939500022

`a(n-1)+a(n-2)+(1+(-1)^n)/2` with `a(0)=1, a(1)=1`
-/

namespace A052952.P15281083112939500022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + a (n - 2) + (1 + (-1) ^ n : ℚ) / 2

end

end A052952.P15281083112939500022

namespace A052952

/-- `a(n-1)+a(n-2)+(1+(-1)^n)/2` -/
def P15281083112939500022.Spec : Prop :=
  ∀ n, P15281083112939500022.a n = (A052952 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15281083112939500022.correct : P15281083112939500022.Spec := by
  sequence_tactic Tactics.keepers_merged [A052952] [A052952.P15281083112939500022.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P9681357559310891955

`A074331(n+1)`
-/

namespace A052952.P9681357559310891955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074331 (n + 1)

end

end A052952.P9681357559310891955

namespace A052952

/-- `A074331(n+1)` -/
def P9681357559310891955.Spec : Prop :=
  ∀ n, P9681357559310891955.a n = A052952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9681357559310891955.correct : P9681357559310891955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P9681357559310891955.a, A052952.P14817173793348127008.a] [A074331, A074331.P15331780069514350859.a]

end A052952

/-! ## A052952.P9478320384796349552

`A000045(n+2)-n%2`
-/

namespace A052952.P9478320384796349552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - ((n % 2 : ℕ) : ℤ)

end

end A052952.P9478320384796349552

namespace A052952

/-- `A000045(n+2)-n%2` -/
def P9478320384796349552.Spec : Prop :=
  ∀ n, P9478320384796349552.a n = A052952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9478320384796349552.correct : P9478320384796349552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P9478320384796349552.a, A052952.P14817173793348127008.a] [A000045, A000045.P1633355882836688186.a]

end A052952

/-! ## A052952.P1823025861478860377

`A000045(n+1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052952.P1823025861478860377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000045 (n + 1) + a (n - 2)

end

end A052952.P1823025861478860377

namespace A052952

/-- `A000045(n+1)+a(n-2)` -/
def P1823025861478860377.Spec : Prop :=
  ∀ n, P1823025861478860377.a n = A052952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1823025861478860377.correct : P1823025861478860377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P1823025861478860377.a, A052952.P14817173793348127008.a] [A000045, A000045.P1633355882836688186.a]

end A052952

/-! ## A052952.P6829204182526995708

`A000045(n+2)-(1-(-1)^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A052952.P6829204182526995708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 2) : ℚ) - (1 - (-1) ^ n : ℚ) / 2

end

end A052952.P6829204182526995708

namespace A052952

/-- `A000045(n+2)-(1-(-1)^n)/2` -/
def P6829204182526995708.Spec : Prop :=
  ∀ n, P6829204182526995708.a n = (A052952 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6829204182526995708.correct : P6829204182526995708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P6829204182526995708.a, A052952.P14817173793348127008.a] [A000045, A000045.P1633355882836688186.a]

end A052952

/-! ## A052952.P16840661215723475278

`(A001595(n+3)-A066983(n+5))/2`
-/

namespace A052952.P16840661215723475278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001595 (n + 3) - A066983 (n + 5) : ℚ) / 2

end

end A052952.P16840661215723475278

namespace A052952

/-- `(A001595(n+3)-A066983(n+5))/2` -/
def P16840661215723475278.Spec : Prop :=
  ∀ n, P16840661215723475278.a n = (A052952 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16840661215723475278.correct : P16840661215723475278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P16840661215723475278.a, A052952.P14817173793348127008.a] [A001595, A001595.P7415644279485961533.a, A066983, A066983.P9158293881669286122.a]

end A052952

/-! ## A052952.P17764650090635653248

`∑{#}[floor(n/2), C(n-#+1, #)]`
-/

namespace A052952.P17764650090635653248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ) + 1).toNat k

end

end A052952.P17764650090635653248

namespace A052952

/-- `∑{#}[floor(n/2), C(n-#+1, #)]` -/
def P17764650090635653248.Spec : Prop :=
  ∀ n, (P17764650090635653248.a n : ℤ) = A052952 n

end A052952

/-! ## A052952.P16524589968892661535

`∑[a(n-3)+2*a(n-2)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A052952.P16524589968892661535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  f1 (n - 3) + 2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P16524589968892661535

namespace A052952

/-- `∑[a(n-3)+2*a(n-2)]` -/
def P16524589968892661535.Spec : Prop :=
  ∀ n, (P16524589968892661535.a n : ℤ) = A052952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16524589968892661535.correct : P16524589968892661535.Spec := by
  sequence_tactic Tactics.keepers_merged [A052952] [A052952.P16524589968892661535.f1, A052952.P16524589968892661535.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P10817632860483806196

`∑[a(n-1)+a(n-2)+(-1)^n]` with `a(0)=1, a(1)=0`
-/

namespace A052952.P10817632860483806196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + (-1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P10817632860483806196

namespace A052952

/-- `∑[a(n-1)+a(n-2)+(-1)^n]` -/
def P10817632860483806196.Spec : Prop :=
  ∀ n, P10817632860483806196.a n = A052952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10817632860483806196.correct : P10817632860483806196.Spec := by
  sequence_tactic Tactics.keepers_merged [A052952] [A052952.P10817632860483806196.f1, A052952.P10817632860483806196.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P4484223511683891318

`(n+1)%2+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052952.P4484223511683891318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n + 1) % 2 + (a (n - 1) + a (n - 2))

end

end A052952.P4484223511683891318

namespace A052952

/-- `(n+1)%2+a(n-1)+a(n-2)` -/
def P4484223511683891318.Spec : Prop :=
  ∀ n, (P4484223511683891318.a n : ℤ) = A052952 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4484223511683891318.correct : P4484223511683891318.Spec := by
  sequence_tactic Tactics.keepers_merged [A052952] [A052952.P4484223511683891318.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P10803810153429539373

`gcd(2, n)-1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052952.P10803810153429539373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Nat.gcd 2 n : ℤ) - 1 + (a (n - 1) + a (n - 2))

end

end A052952.P10803810153429539373

namespace A052952

/-- `gcd(2, n)-1+a(n-1)+a(n-2)` -/
def P10803810153429539373.Spec : Prop :=
  ∀ n, P10803810153429539373.a n = A052952 n

end A052952

/-! ## A052952.P1312493287447643230

`and(1, n+1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052952.P1312493287447643230
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.land 1 (n + 1) + (a (n - 1) + a (n - 2))

end

end A052952.P1312493287447643230

namespace A052952

/-- `and(1, n+1)+a(n-1)+a(n-2)` -/
def P1312493287447643230.Spec : Prop :=
  ∀ n, (P1312493287447643230.a n : ℤ) = A052952 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P1312493287447643230.correct : P1312493287447643230.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052952] [A052952.P1312493287447643230.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P8032042826628223447

`a(n-2)+1+a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A052952.P8032042826628223447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 2) + 1 + (a (n - 2) + a (n - 3))

end

end A052952.P8032042826628223447

namespace A052952

/-- `a(n-2)+1+a(n-2)+a(n-3)` -/
def P8032042826628223447.Spec : Prop :=
  ∀ n, (P8032042826628223447.a n : ℤ) = A052952 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8032042826628223447.correct : P8032042826628223447.Spec := by
  sequence_tactic Tactics.unfold_ring [A052952] [A052952.P8032042826628223447.a, A052952.P14817173793348127008.a] []

end A052952

/-! ## A052952.P11820063079337952259

`∑[A008346(n)]`
-/

namespace A052952.P11820063079337952259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008346 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P11820063079337952259

namespace A052952

/-- `∑[A008346(n)]` -/
def P11820063079337952259.Spec : Prop :=
  ∀ n, P11820063079337952259.a n = A052952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11820063079337952259.correct : P11820063079337952259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P11820063079337952259.f1, A052952.P11820063079337952259.a, A052952.P14817173793348127008.a] [A008346, A008346.P8004040718753913505.a, A000045, A000045.P1633355882836688186.a]

end A052952

/-! ## A052952.P2961717438126682470

`∑[abs(A355020(n))]`
-/

namespace A052952.P2961717438126682470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355020 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P2961717438126682470

namespace A052952

/-- `∑[abs(A355020(n))]` -/
def P2961717438126682470.Spec : Prop :=
  ∀ n, P2961717438126682470.a n = A052952 n

end A052952

/-! ## A052952.P12896194237736697732

`∑[∑[A078024(n)]]`
-/

namespace A052952.P12896194237736697732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078024 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P12896194237736697732

namespace A052952

/-- `∑[∑[A078024(n)]]` -/
def P12896194237736697732.Spec : Prop :=
  ∀ n, P12896194237736697732.a n = A052952 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12896194237736697732.correct : P12896194237736697732.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052952] [A052952.P12896194237736697732.f2, A052952.P12896194237736697732.f1, A052952.P12896194237736697732.a, A052952.P14817173793348127008.a] [A078024, A078024.P4218849441744300319.a]

end A052952

/-! ## A052952.P8308323299011267666

`A127968(n+1)-1`
-/

namespace A052952.P8308323299011267666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 (n + 1) - 1

end

end A052952.P8308323299011267666

namespace A052952

/-- `A127968(n+1)-1` -/
def P8308323299011267666.Spec : Prop :=
  ∀ n, P8308323299011267666.a n = A052952 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8308323299011267666.correct : P8308323299011267666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052952] [A052952.P8308323299011267666.a, A052952.P14817173793348127008.a] [A127968, A127968.P16396371746639466905.a]

end A052952

/-! ## A052952.P13710467381546165333

`∑[abs(A119282(n+1))]`
-/

namespace A052952.P13710467381546165333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A119282 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052952.P13710467381546165333

namespace A052952

/-- `∑[abs(A119282(n+1))]` -/
def P13710467381546165333.Spec : Prop :=
  ∀ n, P13710467381546165333.a n = A052952 n

end A052952

/-!
# A052953: Expansion of 2*(1-x-x^2)/((1-x)*(1+x)*(1-2*x)).

The programs for A052953, the canonical program `A052953.P2091872417134132649` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052953 has offset 0).

The definition of A052953 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-2x-2x^2)/(1-2x-x^2+2x^3))` (program `A052953.P2091872417134132649`, by `A052953.P2091872417134132649.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052953.P2091872417134132649

`ogf((2-2x-2x^2)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052953

/-- `ogf((2-2x-2x^2)/(1-2x-x^2+2x^3))` -/
def P2091872417134132649.Spec : Prop :=
  ∀ n, P2091872417134132649.a n = A052953 n

theorem P2091872417134132649.correct : P2091872417134132649.Spec := by
  intro n
  simp only [A052953]

end A052953

/-! ## A052953.P3160330930403778723

`a(n-1)+2*a(n-2)-2` with `a(0)=2, a(1)=2`
-/

namespace A052953.P3160330930403778723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2

end

end A052953.P3160330930403778723

namespace A052953

/-- `a(n-1)+2*a(n-2)-2` -/
def P3160330930403778723.Spec : Prop :=
  ∀ n, P3160330930403778723.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P3160330930403778723.correct : P3160330930403778723.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P3160330930403778723.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052953

/-! ## A052953.P1559081905430281844

`2*A005578(n)`
-/

namespace A052953.P1559081905430281844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005578 n

end

end A052953.P1559081905430281844

namespace A052953

/-- `2*A005578(n)` -/
def P1559081905430281844.Spec : Prop :=
  ∀ n, P1559081905430281844.a n = A052953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1559081905430281844.correct : P1559081905430281844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052953] [A052953.P1559081905430281844.a, A052953.P2091872417134132649.a] [A005578, A005578.P2291364383458398663.a]

end A052953

/-! ## A052953.P7114024813379250668

`A001045(n+1)+1`
-/

namespace A052953.P7114024813379250668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + 1

end

end A052953.P7114024813379250668

namespace A052953

/-- `A001045(n+1)+1` -/
def P7114024813379250668.Spec : Prop :=
  ∀ n, P7114024813379250668.a n = A052953 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7114024813379250668.correct : P7114024813379250668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052953] [A052953.P7114024813379250668.a, A052953.P2091872417134132649.a] [A001045, A001045.P7867134490160464591.a]

end A052953

/-! ## A052953.P1954919934975634362

`(2^(n+1)+3+(-1)^n)/3`
-/

namespace A052953.P1954919934975634362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) + 3 : ℤ) + (-1) ^ n : ℚ) / 3

end

end A052953.P1954919934975634362

namespace A052953

/-- `(2^(n+1)+3+(-1)^n)/3` -/
def P1954919934975634362.Spec : Prop :=
  ∀ n, P1954919934975634362.a n = (A052953 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1954919934975634362.correct : P1954919934975634362.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P1954919934975634362.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", features := ["zpow"]}

end A052953

/-! ## A052953.P13664507656777172865

`∑[ogf((-2+2x+2x^2)/(-1+x+2x^2))]`
-/

namespace A052953.P13664507656777172865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, -2] [1, -1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052953.P13664507656777172865

namespace A052953

/-- `∑[ogf((-2+2x+2x^2)/(-1+x+2x^2))]` -/
def P13664507656777172865.Spec : Prop :=
  ∀ n, P13664507656777172865.a n = A052953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13664507656777172865.correct : P13664507656777172865.Spec := by
  sequence_tactic Tactics.common_recurrence [A052953] [A052953.P13664507656777172865.f1, A052953.P13664507656777172865.a, A052953.P2091872417134132649.a] [] {expansion := "canonical", numerator := [2, -2, -2], denominator := [1, -2, -1, 2], common := [1, -2, -1, 2], part := [1, -1, -2], cofactor := [1], base := 3, partial_sum := 1, terms := [[[2, -2, -2], [1, -1, -2], [1], 0, 0, []]]}

end A052953

/-! ## A052953.P1893846983265510087

`2^n+2-a(n-1)` with `a(0)=2`
-/

namespace A052953.P1893846983265510087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (2 ^ n : ℤ) + (2 - a (n - 1))

end

end A052953.P1893846983265510087

namespace A052953

/-- `2^n+2-a(n-1)` -/
def P1893846983265510087.Spec : Prop :=
  ∀ n, P1893846983265510087.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P1893846983265510087.correct : P1893846983265510087.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P1893846983265510087.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A052953

/-! ## A052953.P8825702505069468388

`2-(a(n-1)-2^n)` with `a(0)=2`
-/

namespace A052953.P8825702505069468388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 - (a (n - 1) - (2 ^ n : ℤ))

end

end A052953.P8825702505069468388

namespace A052953

/-- `2-(a(n-1)-2^n)` -/
def P8825702505069468388.Spec : Prop :=
  ∀ n, P8825702505069468388.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P8825702505069468388.correct : P8825702505069468388.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P8825702505069468388.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A052953

/-! ## A052953.P12766418437982139042

`2*(a(n-1)-n%2)` with `a(0)=2`
-/

namespace A052953.P12766418437982139042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (a (n - 1) - ((n % 2 : ℕ) : ℤ))

end

end A052953.P12766418437982139042

namespace A052953

/-- `2*(a(n-1)-n%2)` -/
def P12766418437982139042.Spec : Prop :=
  ∀ n, P12766418437982139042.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P12766418437982139042.correct : P12766418437982139042.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P12766418437982139042.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A052953

/-! ## A052953.P16939319500458375623

`2*(a(n-1)-and(1, n))` with `a(0)=2`
-/

namespace A052953.P16939319500458375623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * (a (n - 1) - (Nat.land 1 n : ℤ))

end

end A052953.P16939319500458375623

namespace A052953

/-- `2*(a(n-1)-and(1, n))` -/
def P16939319500458375623.Spec : Prop :=
  ∀ n, P16939319500458375623.a n = A052953 n

end A052953

/-! ## A052953.P6838809344808369726

`2*(gcd(2, n)+a(n-1)-2)` with `a(0)=2`
-/

namespace A052953.P6838809344808369726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * ((Nat.gcd 2 n : ℤ) + (a (n - 1) - 2))

end

end A052953.P6838809344808369726

namespace A052953

/-- `2*(gcd(2, n)+a(n-1)-2)` -/
def P6838809344808369726.Spec : Prop :=
  ∀ n, P6838809344808369726.a n = A052953 n

end A052953

/-! ## A052953.P13672216692809147579

`4*a(n-2)-gcd(4, 2*n)` with `a(0)=2, a(1)=2`
-/

namespace A052953.P13672216692809147579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  4 * a (n - 2) - (Nat.gcd 4 (2 * n) : ℤ)

end

end A052953.P13672216692809147579

namespace A052953

/-- `4*a(n-2)-gcd(4, 2*n)` -/
def P13672216692809147579.Spec : Prop :=
  ∀ n, P13672216692809147579.a n = A052953 n

end A052953

/-! ## A052953.P14775037428373960436

`or(3*a(n-2), a(n-2))` with `a(0)=2, a(1)=2, a(2)=4`
-/

namespace A052953.P14775037428373960436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 4] fun n a =>
  Nat.lor (3 * a (n - 2)) (a (n - 2))

end

end A052953.P14775037428373960436

namespace A052953

/-- `or(3*a(n-2), a(n-2))` -/
def P14775037428373960436.Spec : Prop :=
  ∀ n, (P14775037428373960436.a n : ℤ) = A052953 n

end A052953

/-! ## A052953.P15544286638909199510

`a(n-1)+2*(a(n-2)-1)` with `a(0)=2, a(1)=2`
-/

namespace A052953.P15544286638909199510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) + 2 * (a (n - 2) - 1)

end

end A052953.P15544286638909199510

namespace A052953

/-- `a(n-1)+2*(a(n-2)-1)` -/
def P15544286638909199510.Spec : Prop :=
  ∀ n, P15544286638909199510.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P15544286638909199510.correct : P15544286638909199510.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P15544286638909199510.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052953

/-! ## A052953.P7855063441737283429

`a(n-1)-2*(1-a(n-2))` with `a(0)=2, a(1)=2`
-/

namespace A052953.P7855063441737283429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) - 2 * (1 - a (n - 2))

end

end A052953.P7855063441737283429

namespace A052953

/-- `a(n-1)-2*(1-a(n-2))` -/
def P7855063441737283429.Spec : Prop :=
  ∀ n, P7855063441737283429.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P7855063441737283429.correct : P7855063441737283429.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P7855063441737283429.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052953

/-! ## A052953.P14535538546157720762

`a(n-1)+lcm(2, 1-a(n-2))` with `a(0)=2, a(1)=2`
-/

namespace A052953.P14535538546157720762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) + Int.lcm 2 (1 - (a (n - 2) : ℤ))

end

end A052953.P14535538546157720762

namespace A052953

/-- `a(n-1)+lcm(2, 1-a(n-2))` -/
def P14535538546157720762.Spec : Prop :=
  ∀ n, (P14535538546157720762.a n : ℤ) = A052953 n

end A052953

/-! ## A052953.P1068504592701515371

`a(n-2)+a(n-1)+a(n-2)-2` with `a(0)=2, a(1)=2`
-/

namespace A052953.P1068504592701515371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 2) + (a (n - 1) + a (n - 2) - 2)

end

end A052953.P1068504592701515371

namespace A052953

/-- `a(n-2)+a(n-1)+a(n-2)-2` -/
def P1068504592701515371.Spec : Prop :=
  ∀ n, P1068504592701515371.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P1068504592701515371.correct : P1068504592701515371.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P1068504592701515371.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052953

/-! ## A052953.P13416029675981108858

`a(n-1)-floor(2-a(n-2)-a(n-2))` with `a(0)=2, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A052953.P13416029675981108858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) - (2 - a (n - 2) - a (n - 2))

end

end A052953.P13416029675981108858

namespace A052953

/-- `a(n-1)-floor(2-a(n-2)-a(n-2))` -/
def P13416029675981108858.Spec : Prop :=
  ∀ n, P13416029675981108858.a n = A052953 n

/-- Found by the tactic `generating_function`. -/
theorem P13416029675981108858.correct : P13416029675981108858.Spec := by
  sequence_tactic Tactics.generating_function [A052953] [A052953.P13416029675981108858.a, A052953.P2091872417134132649.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052953

/-! ## A052953.P18064175485440884937

`a(n-1)-(2-a(n-1)-a(n-1)%4)` with `a(0)=2, a(1)=2`
-/

namespace A052953.P18064175485440884937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) - (2 - a (n - 1) - Int.tmod (a (n - 1)) 4)

end

end A052953.P18064175485440884937

namespace A052953

/-- `a(n-1)-(2-a(n-1)-a(n-1)%4)` -/
def P18064175485440884937.Spec : Prop :=
  ∀ n, P18064175485440884937.a n = A052953 n

end A052953

/-! ## A052953.P10217281051867718726

`A128209(1+n)`
-/

namespace A052953.P10217281051867718726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 (1 + n)

end

end A052953.P10217281051867718726

namespace A052953

/-- `A128209(1+n)` -/
def P10217281051867718726.Spec : Prop :=
  ∀ n, P10217281051867718726.a n = A052953 n

end A052953

/-!
# A052954: Expansion of (2-x-x^2-x^3)/((1-x)*(1-x^2-x^3)).

The programs for A052954, the canonical program `A052954.P2225336564007639036` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052954 has offset 0).

The definition of A052954 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-x-x^2-x^3)/(1-x-x^2+x^4))` (program `A052954.P2225336564007639036`, by `A052954.P2225336564007639036.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052954.P2225336564007639036

`ogf((2-x-x^2-x^3)/(1-x-x^2+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052954

/-- `ogf((2-x-x^2-x^3)/(1-x-x^2+x^4))` -/
def P2225336564007639036.Spec : Prop :=
  ∀ n, P2225336564007639036.a n = A052954 n

theorem P2225336564007639036.correct : P2225336564007639036.Spec := by
  intro n
  simp only [A052954]

end A052954

/-! ## A052954.P13798438796298029713

`a(n-2)+a(n-3)-1` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052954.P13798438796298029713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n a =>
  a (n - 2) + a (n - 3) - 1

end

end A052954.P13798438796298029713

namespace A052954

/-- `a(n-2)+a(n-3)-1` -/
def P13798438796298029713.Spec : Prop :=
  ∀ n, P13798438796298029713.a n = A052954 n

/-- Found by the tactic `generating_function`. -/
theorem P13798438796298029713.correct : P13798438796298029713.Spec := by
  sequence_tactic Tactics.generating_function [A052954] [A052954.P13798438796298029713.a, A052954.P2225336564007639036.a] [] {numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052954

/-! ## A052954.P16979764851510967012

`1+A000931(n+3)`
-/

namespace A052954.P16979764851510967012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000931 (n + 3)

end

end A052954.P16979764851510967012

namespace A052954

/-- `1+A000931(n+3)` -/
def P16979764851510967012.Spec : Prop :=
  ∀ n, P16979764851510967012.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16979764851510967012.correct : P16979764851510967012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P16979764851510967012.a, A052954.P2225336564007639036.a] [A000931, A000931.P8773435820604439870.a]

end A052954

/-! ## A052954.P12059547407950722383

`a(n-2)-1+a(n-3)` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052954.P12059547407950722383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n a =>
  a (n - 2) - 1 + a (n - 3)

end

end A052954.P12059547407950722383

namespace A052954

/-- `a(n-2)-1+a(n-3)` -/
def P12059547407950722383.Spec : Prop :=
  ∀ n, P12059547407950722383.a n = A052954 n

/-- Found by the tactic `generating_function`. -/
theorem P12059547407950722383.correct : P12059547407950722383.Spec := by
  sequence_tactic Tactics.generating_function [A052954] [A052954.P12059547407950722383.a, A052954.P2225336564007639036.a] [] {numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052954

/-! ## A052954.P6521669547364362652

`a(n-2)-(1-a(n-3))` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052954.P6521669547364362652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n a =>
  a (n - 2) - (1 - a (n - 3))

end

end A052954.P6521669547364362652

namespace A052954

/-- `a(n-2)-(1-a(n-3))` -/
def P6521669547364362652.Spec : Prop :=
  ∀ n, P6521669547364362652.a n = A052954 n

/-- Found by the tactic `generating_function`. -/
theorem P6521669547364362652.correct : P6521669547364362652.Spec := by
  sequence_tactic Tactics.generating_function [A052954] [A052954.P6521669547364362652.a, A052954.P2225336564007639036.a] [] {numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], expansion := "canonical", seeds := 3, shifts := [2, 3], features := []}

end A052954

/-! ## A052954.P13648200816742396746

`1+A182097(n)`
-/

namespace A052954.P13648200816742396746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A182097 n

end

end A052954.P13648200816742396746

namespace A052954

/-- `1+A182097(n)` -/
def P13648200816742396746.Spec : Prop :=
  ∀ n, P13648200816742396746.a n = A052954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13648200816742396746.correct : P13648200816742396746.Spec := by
  sequence_tactic Tactics.common_recurrence [A052954] [A052954.P13648200816742396746.a, A052954.P2225336564007639036.a] [A182097, A182097.P4426029162727447789.a] {expansion := "canonical", numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], common := [1, -1, -1, 0, 1], part := [1, -1, -1, 0, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1], [1, 0, -1, -1], [1, -1], 0, 0, []]]}

end A052954

/-! ## A052954.P9659426735745077579

`∑[A078027(n)]+1`
-/

namespace A052954.P9659426735745077579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052954.P9659426735745077579

namespace A052954

/-- `∑[A078027(n)]+1` -/
def P9659426735745077579.Spec : Prop :=
  ∀ n, P9659426735745077579.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9659426735745077579.correct : P9659426735745077579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P9659426735745077579.f1, A052954.P9659426735745077579.a, A052954.P2225336564007639036.a] [A078027, A078027.P18304454840992456444.a]

end A052954

/-! ## A052954.P6876803754310400598

`A133034(n+7)+1`
-/

namespace A052954.P6876803754310400598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (n + 7) + 1

end

end A052954.P6876803754310400598

namespace A052954

/-- `A133034(n+7)+1` -/
def P6876803754310400598.Spec : Prop :=
  ∀ n, P6876803754310400598.a n = A052954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6876803754310400598.correct : P6876803754310400598.Spec := by
  sequence_tactic Tactics.common_recurrence [A052954] [A052954.P6876803754310400598.a, A052954.P2225336564007639036.a] [A133034, A133034.P17997943347392917736.a] {expansion := "canonical", numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], common := [1, -1, -1, 0, 1], part := [1, -1, -1, 0, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0], [1, 0, -1, -1], [1, -1], 7, 0, [3, 2, 3]]]}

end A052954

/-! ## A052954.P7474439617263806522

`A114775(A168205(n+1))+1`
-/

namespace A052954.P7474439617263806522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A168205 (n + 1)).toNat + 1

end

end A052954.P7474439617263806522

namespace A052954

/-- `A114775(A168205(n+1))+1` -/
def P7474439617263806522.Spec : Prop :=
  ∀ n, P7474439617263806522.a n = A052954 n

end A052954

/-! ## A052954.P7339175540426078116

`A114775(A042963(n+2))+1`
-/

namespace A052954.P7339175540426078116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A042963 (n + 2)).toNat + 1

end

end A052954.P7339175540426078116

namespace A052954

/-- `A114775(A042963(n+2))+1` -/
def P7339175540426078116.Spec : Prop :=
  ∀ n, P7339175540426078116.a n = A052954 n

end A052954

/-! ## A052954.P17767591150693935307

`A114775(A047425(n+2))+1`
-/

namespace A052954.P17767591150693935307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A047425 (n + 2)).toNat + 1

end

end A052954.P17767591150693935307

namespace A052954

/-- `A114775(A047425(n+2))+1` -/
def P17767591150693935307.Spec : Prop :=
  ∀ n, P17767591150693935307.a n = A052954 n

end A052954

/-! ## A052954.P4733908766096707223

`A114775(A047431(n+2))+1`
-/

namespace A052954.P4733908766096707223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A047431 (n + 2)).toNat + 1

end

end A052954.P4733908766096707223

namespace A052954

/-- `A114775(A047431(n+2))+1` -/
def P4733908766096707223.Spec : Prop :=
  ∀ n, P4733908766096707223.a n = A052954 n

end A052954

/-! ## A052954.P7767853197782767025

`A114775(A074231(n+2))+1`
-/

namespace A052954.P7767853197782767025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A074231 (n + 2)).toNat + 1

end

end A052954.P7767853197782767025

namespace A052954

/-- `A114775(A074231(n+2))+1` -/
def P7767853197782767025.Spec : Prop :=
  ∀ n, P7767853197782767025.a n = A052954 n

end A052954

/-! ## A052954.P17943116200727746306

`A114775(A154708(n+2))+1`
-/

namespace A052954.P17943116200727746306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A154708 (n + 2)).toNat + 1

end

end A052954.P17943116200727746306

namespace A052954

/-- `A114775(A154708(n+2))+1` -/
def P17943116200727746306.Spec : Prop :=
  ∀ n, P17943116200727746306.a n = A052954 n

end A052954

/-! ## A052954.P8980692351777131527

`A114775(A338062(n+2))+1`
-/

namespace A052954.P8980692351777131527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114775 (A338062 (n + 2)).toNat + 1

end

end A052954.P8980692351777131527

namespace A052954

/-- `A114775(A338062(n+2))+1` -/
def P8980692351777131527.Spec : Prop :=
  ∀ n, P8980692351777131527.a n = A052954 n

end A052954

/-! ## A052954.P3810859298156380380

`A127682(2*(n+1))+1-A127682(2*n+1)`
-/

namespace A052954.P3810859298156380380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * (n + 1)) + (1 - A127682 (2 * n + 1))

end

end A052954.P3810859298156380380

namespace A052954

/-- `A127682(2*(n+1))+1-A127682(2*n+1)` -/
def P3810859298156380380.Spec : Prop :=
  ∀ n, P3810859298156380380.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3810859298156380380.correct : P3810859298156380380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P3810859298156380380.a, A052954.P2225336564007639036.a] [A127682, A127682.P2283335698202892744.a]

end A052954

/-! ## A052954.P12362063554313894153

`A134816(n+1)+A134816(n+2)-A023434(n)`
-/

namespace A052954.P12362063554313894153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 1) + (A134816 (n + 2) - A023434 n)

end

end A052954.P12362063554313894153

namespace A052954

/-- `A134816(n+1)+A134816(n+2)-A023434(n)` -/
def P12362063554313894153.Spec : Prop :=
  ∀ n, P12362063554313894153.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12362063554313894153.correct : P12362063554313894153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P12362063554313894153.a, A052954.P2225336564007639036.a] [A023434, A023434.P18426791889283594592.a, A134816, A134816.P8825365697420007670.a]

end A052954

/-! ## A052954.P10860282383455222026

`Δ[A023434(n)]+1`
-/

namespace A052954.P10860282383455222026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A052954.P10860282383455222026

namespace A052954

/-- `Δ[A023434(n)]+1` -/
def P10860282383455222026.Spec : Prop :=
  ∀ n, P10860282383455222026.a n = A052954 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10860282383455222026.correct : P10860282383455222026.Spec := by
  sequence_tactic Tactics.common_recurrence [A052954] [A052954.P10860282383455222026.f1, A052954.P10860282383455222026.a, A052954.P2225336564007639036.a] [A023434, A023434.P18426791889283594592.a] {expansion := "canonical", numerator := [2, -1, -1, -1], denominator := [1, -1, -1, 0, 1], common := [1, -1, -1, 0, 1], part := [1, -1, -1, 0, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -1, 0, 1], [1], 0, 0, [4, 1, 2, 4]], [[0, 0, 0, 0], [1, -1, -1, 0, 1], [1], 1, 0, [4, 1, 2, 4]]]}

end A052954

/-! ## A052954.P3132888620635611411

`Δ[A228361(n+2)]+1`
-/

namespace A052954.P3132888620635611411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A052954.P3132888620635611411

namespace A052954

/-- `Δ[A228361(n+2)]+1` -/
def P3132888620635611411.Spec : Prop :=
  ∀ n, P3132888620635611411.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3132888620635611411.correct : P3132888620635611411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P3132888620635611411.f1, A052954.P3132888620635611411.a, A052954.P2225336564007639036.a] [A228361, A228361.P1439323994946294722.a]

end A052954

/-! ## A052954.P6600285713853251444

`Δ[A134816(n+3)]+1`
-/

namespace A052954.P6600285713853251444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A052954.P6600285713853251444

namespace A052954

/-- `Δ[A134816(n+3)]+1` -/
def P6600285713853251444.Spec : Prop :=
  ∀ n, P6600285713853251444.a n = A052954 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6600285713853251444.correct : P6600285713853251444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052954] [A052954.P6600285713853251444.f1, A052954.P6600285713853251444.a, A052954.P2225336564007639036.a] [A134816, A134816.P8825365697420007670.a]

end A052954

/-!
# A052955: a(2n) = 2*2^n - 1, a(2n+1) = 3*2^n - 1.

The programs for A052955, the canonical program `A052955.P5313474801376957548` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052955 has offset 0).

The definition of A052955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052955.P10594760523975487900

`ogf((1+x-x^2)/(1-x-2x^2+2x^3))`
-/

namespace A052955.P10594760523975487900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -1, -2, 2] n

end

end A052955.P10594760523975487900

namespace A052955

/-- `ogf((1+x-x^2)/(1-x-2x^2+2x^3))` -/
def P10594760523975487900.Spec : Prop :=
  ∀ n, P10594760523975487900.a n = A052955 n

/-- Found by the tactic `generating_function`. -/
theorem P10594760523975487900.correct : P10594760523975487900.Spec := by
  sequence_tactic Tactics.generating_function [A052955] [A052955.P10594760523975487900.a, A052955.P5313474801376957548.a] [] {numerator := [1, 1, -1], denominator := [1, -1, -2, 2], expansion := "program", seeds := 2, shifts := [2], features := []}

end A052955

/-! ## A052955.P5313474801376957548

`2*a(n-2)+1` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052955

/-- `2*a(n-2)+1` -/
def P5313474801376957548.Spec : Prop :=
  ∀ n, (P5313474801376957548.a n : ℤ) = A052955 n

theorem P5313474801376957548.correct : P5313474801376957548.Spec := by
  intro n
  simp only [A052955]

end A052955

/-! ## A052955.P18042352714136480713

`2^ceil(n/2)+2^floor(n/2)-1`
-/

namespace A052955.P18042352714136480713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ) + (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) - 1

end

end A052955.P18042352714136480713

namespace A052955

/-- `2^ceil(n/2)+2^floor(n/2)-1` -/
def P18042352714136480713.Spec : Prop :=
  ∀ n, P18042352714136480713.a n = (A052955 n : ℚ)

end A052955

/-! ## A052955.P18382556097056897565

`A027383(n+1)/2`
-/

namespace A052955.P18382556097056897565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027383 (n + 1) : ℚ) / 2

end

end A052955.P18382556097056897565

namespace A052955

/-- `A027383(n+1)/2` -/
def P18382556097056897565.Spec : Prop :=
  ∀ n, P18382556097056897565.a n = (A052955 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18382556097056897565.correct : P18382556097056897565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052955] [A052955.P18382556097056897565.a, A052955.P5313474801376957548.a] [A027383, A027383.P10469167402787846246.a]

end A052955

/-! ## A052955.P5135915422397053296

`record[1+2*T(n-1,k-1)]` with `a(0)=1, a(1)=2`
-/

namespace A052955.P5135915422397053296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  1 + 2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052955.P5135915422397053296

namespace A052955

/-- `record[1+2*T(n-1,k-1)]` -/
def P5135915422397053296.Spec : Prop :=
  ∀ n, (P5135915422397053296.a n : ℤ) = A052955 n

end A052955

/-! ## A052955.P4294642589051966317

`record[1+2*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A052955.P4294642589051966317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  1 + 2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052955.P4294642589051966317

namespace A052955

/-- `record[1+2*T(n-1,k)]` -/
def P4294642589051966317.Spec : Prop :=
  ∀ n, (P4294642589051966317.a n : ℤ) = A052955 n

end A052955

/-! ## A052955.P18360218874352027278

`∑[ogf((1+x-x^2)/(1-2x^2))]`
-/

namespace A052955.P18360218874352027278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P18360218874352027278

namespace A052955

/-- `∑[ogf((1+x-x^2)/(1-2x^2))]` -/
def P18360218874352027278.Spec : Prop :=
  ∀ n, P18360218874352027278.a n = A052955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18360218874352027278.correct : P18360218874352027278.Spec := by
  sequence_tactic Tactics.keepers_merged [A052955] [A052955.P18360218874352027278.f1, A052955.P18360218874352027278.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P11584755109417791991

`or(1, 2*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A052955.P11584755109417791991
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lor 1 (2 * a (n - 2))

end

end A052955.P11584755109417791991

namespace A052955

/-- `or(1, 2*a(n-2))` -/
def P11584755109417791991.Spec : Prop :=
  ∀ n, (P11584755109417791991.a n : ℤ) = A052955 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P11584755109417791991.correct : P11584755109417791991.Spec := by
  sequence_tactic Tactics.bitwise_constants [A052955] [A052955.P11584755109417791991.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P2456086371974271852

`xor(1, 2*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A052955.P2456086371974271852
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.xor 1 (2 * a (n - 2))

end

end A052955.P2456086371974271852

namespace A052955

/-- `xor(1, 2*a(n-2))` -/
def P2456086371974271852.Spec : Prop :=
  ∀ n, (P2456086371974271852.a n : ℤ) = A052955 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P2456086371974271852.correct : P2456086371974271852.Spec := by
  sequence_tactic Tactics.bitwise_constants [A052955] [A052955.P2456086371974271852.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P14483758585845290484

`∑[2*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A052955.P14483758585845290484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P14483758585845290484

namespace A052955

/-- `∑[2*a(n-2)]` -/
def P14483758585845290484.Spec : Prop :=
  ∀ n, (P14483758585845290484.a n : ℤ) = A052955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14483758585845290484.correct : P14483758585845290484.Spec := by
  sequence_tactic Tactics.keepers_merged [A052955] [A052955.P14483758585845290484.f1, A052955.P14483758585845290484.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P2769428489689084010

`∑[∏[3-a(n-1)]]` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A052955.P2769428489689084010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P2769428489689084010

namespace A052955

/-- `∑[∏[3-a(n-1)]]` -/
def P2769428489689084010.Spec : Prop :=
  ∀ n, P2769428489689084010.a n = A052955 n

end A052955

/-! ## A052955.P9444245023881658094

`3-2*(1-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A052955.P9444245023881658094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 - 2 * (1 - a (n - 2))

end

end A052955.P9444245023881658094

namespace A052955

/-- `3-2*(1-a(n-2))` -/
def P9444245023881658094.Spec : Prop :=
  ∀ n, P9444245023881658094.a n = A052955 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9444245023881658094.correct : P9444245023881658094.Spec := by
  sequence_tactic Tactics.keepers_merged [A052955] [A052955.P9444245023881658094.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P3978650305395777080

`∑[2^∑[1-a(n-1)]]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A052955.P3978650305395777080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P3978650305395777080

namespace A052955

/-- `∑[2^∑[1-a(n-1)]]` -/
def P3978650305395777080.Spec : Prop :=
  ∀ n, P3978650305395777080.a n = (A052955 n : ℚ)

end A052955

/-! ## A052955.P8796878611528369823

`a(n-2)+a(n-2)+1` with `a(0)=1, a(1)=2`
-/

namespace A052955.P8796878611528369823
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (a (n - 2) + 1)

end

end A052955.P8796878611528369823

namespace A052955

/-- `a(n-2)+a(n-2)+1` -/
def P8796878611528369823.Spec : Prop :=
  ∀ n, (P8796878611528369823.a n : ℤ) = A052955 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8796878611528369823.correct : P8796878611528369823.Spec := by
  sequence_tactic Tactics.unfold_ring [A052955] [A052955.P8796878611528369823.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P10620196975830798079

`1-a(n-2)/(1/2-1)` with `a(0)=1, a(1)=2`
-/

namespace A052955.P10620196975830798079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  1 - a (n - 2) / ((1 : ℚ) / 2 - 1)

end

end A052955.P10620196975830798079

namespace A052955

/-- `1-a(n-2)/(1/2-1)` -/
def P10620196975830798079.Spec : Prop :=
  ∀ n, P10620196975830798079.a n = (A052955 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10620196975830798079.correct : P10620196975830798079.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052955] [A052955.P10620196975830798079.a, A052955.P5313474801376957548.a] []

end A052955

/-! ## A052955.P362908451152650444

`∑[abs(A117575(n))]`
-/

namespace A052955.P362908451152650444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117575 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P362908451152650444

namespace A052955

/-- `∑[abs(A117575(n))]` -/
def P362908451152650444.Spec : Prop :=
  ∀ n, P362908451152650444.a n = A052955 n

end A052955

/-! ## A052955.P1440116278394018778

`∑[A158780(n+1)]`
-/

namespace A052955.P1440116278394018778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P1440116278394018778

namespace A052955

/-- `∑[A158780(n+1)]` -/
def P1440116278394018778.Spec : Prop :=
  ∀ n, P1440116278394018778.a n = A052955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1440116278394018778.correct : P1440116278394018778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052955] [A052955.P1440116278394018778.f1, A052955.P1440116278394018778.a, A052955.P5313474801376957548.a] [A158780, A158780.P14805444417345533651.a]

end A052955

/-! ## A052955.P2917888417948727299

`∑[A016116(abs(1-n))]`
-/

namespace A052955.P2917888417948727299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P2917888417948727299

namespace A052955

/-- `∑[A016116(abs(1-n))]` -/
def P2917888417948727299.Spec : Prop :=
  ∀ n, P2917888417948727299.a n = A052955 n

end A052955

/-! ## A052955.P16236658645616826546

`∑[2^A140106(n+1)]`
-/

namespace A052955.P16236658645616826546
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A140106 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052955.P16236658645616826546

namespace A052955

/-- `∑[2^A140106(n+1)]` -/
def P16236658645616826546.Spec : Prop :=
  ∀ n, P16236658645616826546.a n = (A052955 n : ℚ)

end A052955

/-! ## A052955.P13702244461616149197

`A385396(A004278(n+2))`
-/

namespace A052955.P13702244461616149197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (A004278 (n + 2)).toNat

end

end A052955.P13702244461616149197

namespace A052955

/-- `A385396(A004278(n+2))` -/
def P13702244461616149197.Spec : Prop :=
  ∀ n, P13702244461616149197.a n = A052955 n

end A052955

/-!
# A052956: a(n) = 2^n + Fibonacci(n+1).

The programs for A052956, the canonical program `A052956.P1299835803407177782` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052956 has offset 0).

The definition of A052956 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+A000045(n+1)` (program `A052956.P1299835803407177782`, by `A052956.P1299835803407177782.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052956.P3898256888380250237

`ogf((2-3x-x^2)/(1-3x+x^2+2x^3))`
-/

namespace A052956.P3898256888380250237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, -1] [1, -3, 1, 2] n

end

end A052956.P3898256888380250237

namespace A052956

/-- `ogf((2-3x-x^2)/(1-3x+x^2+2x^3))` -/
def P3898256888380250237.Spec : Prop :=
  ∀ n, P3898256888380250237.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3898256888380250237.correct : P3898256888380250237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P3898256888380250237.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a]

end A052956

/-! ## A052956.P1299835803407177782

`2^n+A000045(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A052956

/-- `2^n+A000045(n+1)` -/
def P1299835803407177782.Spec : Prop :=
  ∀ n, P1299835803407177782.a n = A052956 n

theorem P1299835803407177782.correct : P1299835803407177782.Spec := by
  intro n
  simp only [A052956]

end A052956

/-! ## A052956.P17297946195592474541

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=2, a(1)=3, a(2)=6`
-/

namespace A052956.P17297946195592474541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 6] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * a (n - 3)

end

end A052956.P17297946195592474541

namespace A052956

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P17297946195592474541.Spec : Prop :=
  ∀ n, P17297946195592474541.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17297946195592474541.correct : P17297946195592474541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P17297946195592474541.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a]

end A052956

/-! ## A052956.P13940730770007990889

`∑[a(n-1)+a(n-2)]+2^n` with `a(0)=1, a(1)=0`
-/

namespace A052956.P13940730770007990889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 ^ n

end

end A052956.P13940730770007990889

namespace A052956

/-- `∑[a(n-1)+a(n-2)]+2^n` -/
def P13940730770007990889.Spec : Prop :=
  ∀ n, (P13940730770007990889.a n : ℤ) = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13940730770007990889.correct : P13940730770007990889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P13940730770007990889.f1, A052956.P13940730770007990889.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a]

end A052956

/-! ## A052956.P11033944658684496846

`a(n-1)+a(n-2)+2^(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A052956.P11033944658684496846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + a (n - 2) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A052956.P11033944658684496846

namespace A052956

/-- `a(n-1)+a(n-2)+2^(n-2)` -/
def P11033944658684496846.Spec : Prop :=
  ∀ n, P11033944658684496846.a n = (A052956 n : ℚ)

end A052956

/-! ## A052956.P284651875398300671

`∑[A401342(n+1)]+1`
-/

namespace A052956.P284651875398300671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052956.P284651875398300671

namespace A052956

/-- `∑[A401342(n+1)]+1` -/
def P284651875398300671.Spec : Prop :=
  ∀ n, P284651875398300671.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P284651875398300671.correct : P284651875398300671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P284651875398300671.f1, A052956.P284651875398300671.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A401342, A401342.P18093636600124100267.a]

end A052956

/-! ## A052956.P7730803795722797039

`A212804(n+2)+2^n`
-/

namespace A052956.P7730803795722797039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + (2 ^ n : ℤ)

end

end A052956.P7730803795722797039

namespace A052956

/-- `A212804(n+2)+2^n` -/
def P7730803795722797039.Spec : Prop :=
  ∀ n, P7730803795722797039.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7730803795722797039.correct : P7730803795722797039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P7730803795722797039.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A212804, A212804.P11720252403142705008.a]

end A052956

/-! ## A052956.P17763556740937599600

`A324969(n+2)+2^n`
-/

namespace A052956.P17763556740937599600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 2) + (2 ^ n : ℤ)

end

end A052956.P17763556740937599600

namespace A052956

/-- `A324969(n+2)+2^n` -/
def P17763556740937599600.Spec : Prop :=
  ∀ n, P17763556740937599600.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17763556740937599600.correct : P17763556740937599600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P17763556740937599600.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A324969, A324969.P8796886275033153302.a]

end A052956

/-! ## A052956.P2798599107574842606

`2^n-A152163(n+3)`
-/

namespace A052956.P2798599107574842606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A152163 (n + 3)

end

end A052956.P2798599107574842606

namespace A052956

/-- `2^n-A152163(n+3)` -/
def P2798599107574842606.Spec : Prop :=
  ∀ n, P2798599107574842606.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2798599107574842606.correct : P2798599107574842606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P2798599107574842606.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A152163, A152163.P15912959983015136417.a]

end A052956

/-! ## A052956.P3639524481027702969

`4*a(n-2)-A000032(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A052956.P3639524481027702969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  4 * a (n - 2) - A000032 (n - 2)

end

end A052956.P3639524481027702969

namespace A052956

/-- `4*a(n-2)-A000032(n-2)` -/
def P3639524481027702969.Spec : Prop :=
  ∀ n, P3639524481027702969.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3639524481027702969.correct : P3639524481027702969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P3639524481027702969.a, A052956.P1299835803407177782.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P1633355882836688186.a]

end A052956

/-! ## A052956.P13707341786807305136

`A020695(n)+A008466(n)`
-/

namespace A052956.P13707341786807305136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n + A008466 n

end

end A052956.P13707341786807305136

namespace A052956

/-- `A020695(n)+A008466(n)` -/
def P13707341786807305136.Spec : Prop :=
  ∀ n, P13707341786807305136.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13707341786807305136.correct : P13707341786807305136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P13707341786807305136.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A008466, A008466.P13225017953189168160.a, A020695, A020695.P5292720263086745780.a]

end A052956

/-! ## A052956.P7927405270301342814

`A081659(n)+A000325(n)`
-/

namespace A052956.P7927405270301342814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081659 n + A000325 n

end

end A052956.P7927405270301342814

namespace A052956

/-- `A081659(n)+A000325(n)` -/
def P7927405270301342814.Spec : Prop :=
  ∀ n, P7927405270301342814.a n = A052956 n

/-- Found by the tactic `unfold_references`. -/
theorem P7927405270301342814.correct : P7927405270301342814.Spec := by
  sequence_tactic Tactics.unfold_references [A052956] [A052956.P7927405270301342814.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A000325, A000325.P17729744711211405807.a, A081659, A081659.P2520138309410164665.a] {features := []}

end A052956

/-! ## A052956.P6258968900401234396

`A074331(n)+A052531(n)`
-/

namespace A052956.P6258968900401234396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074331 n + A052531 n

end

end A052956.P6258968900401234396

namespace A052956

/-- `A074331(n)+A052531(n)` -/
def P6258968900401234396.Spec : Prop :=
  ∀ n, P6258968900401234396.a n = A052956 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6258968900401234396.correct : P6258968900401234396.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052956] [A052956.P6258968900401234396.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A052531, A052531.P18426066918128371194.a, A074331, A074331.P15331780069514350859.a]

end A052956

/-! ## A052956.P9378102489220278719

`A127968(n)+A051049(n)`
-/

namespace A052956.P9378102489220278719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 n + A051049 n

end

end A052956.P9378102489220278719

namespace A052956

/-- `A127968(n)+A051049(n)` -/
def P9378102489220278719.Spec : Prop :=
  ∀ n, P9378102489220278719.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9378102489220278719.correct : P9378102489220278719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P9378102489220278719.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A051049, A051049.P4107407933189927976.a, A127968, A127968.P16396371746639466905.a]

end A052956

/-! ## A052956.P3677900819060049881

`A115008(n)+A100455(n)`
-/

namespace A052956.P3677900819060049881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115008 n + A100455 n

end

end A052956.P3677900819060049881

namespace A052956

/-- `A115008(n)+A100455(n)` -/
def P3677900819060049881.Spec : Prop :=
  ∀ n, P3677900819060049881.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3677900819060049881.correct : P3677900819060049881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P3677900819060049881.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A100455, A100455.P9517607947655080592.a, A115008, A115008.P17428194644534167228.a]

end A052956

/-! ## A052956.P18083170949409851710

`A166920(n)+A052959(n)`
-/

namespace A052956.P18083170949409851710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166920 n + A052959 n

end

end A052956.P18083170949409851710

namespace A052956

/-- `A166920(n)+A052959(n)` -/
def P18083170949409851710.Spec : Prop :=
  ∀ n, P18083170949409851710.a n = A052956 n

end A052956

/-! ## A052956.P2063506486280057340

`A377628(n)+A119587(n)`
-/

namespace A052956.P2063506486280057340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377628 n + A119587 n

end

end A052956.P2063506486280057340

namespace A052956

/-- `A377628(n)+A119587(n)` -/
def P2063506486280057340.Spec : Prop :=
  ∀ n, P2063506486280057340.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2063506486280057340.correct : P2063506486280057340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P2063506486280057340.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A119587, A119587.P10188096917335011002.a, A377628, A377628.P5901676351159437754.a]

end A052956

/-! ## A052956.P13446587721840852555

`A088859(n)-A212804(n)`
-/

namespace A052956.P13446587721840852555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088859 n - A212804 n

end

end A052956.P13446587721840852555

namespace A052956

/-- `A088859(n)-A212804(n)` -/
def P13446587721840852555.Spec : Prop :=
  ∀ n, P13446587721840852555.a n = A052956 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13446587721840852555.correct : P13446587721840852555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052956] [A052956.P13446587721840852555.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A088859, A088859.P599114576272960011.a, A212804, A212804.P11720252403142705008.a]

end A052956

/-! ## A052956.P13244051434374623551

`∑[A212804(n)+A011782(n)]`
-/

namespace A052956.P13244051434374623551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052956.P13244051434374623551

namespace A052956

/-- `∑[A212804(n)+A011782(n)]` -/
def P13244051434374623551.Spec : Prop :=
  ∀ n, P13244051434374623551.a n = A052956 n

end A052956

/-! ## A052956.P4200235969931533506

`A000071(n+1)+A000051(n)`
-/

namespace A052956.P4200235969931533506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + A000051 n

end

end A052956.P4200235969931533506

namespace A052956

/-- `A000071(n+1)+A000051(n)` -/
def P4200235969931533506.Spec : Prop :=
  ∀ n, P4200235969931533506.a n = A052956 n

/-- Found by the tactic `unfold_references`. -/
theorem P4200235969931533506.correct : P4200235969931533506.Spec := by
  sequence_tactic Tactics.unfold_references [A052956] [A052956.P4200235969931533506.a, A052956.P1299835803407177782.a] [A000045, A000045.P1633355882836688186.a, A000051, A000051.P14067217022188782580.a, A000071, A000071.P17543778731970887199.a] {features := []}

end A052956

/-!
# A052957: Expansion of 2*(1-x-x^2)/((1-2*x)*(1-2*x^2)).

The programs for A052957, the canonical program `A052957.P12415846010166955522` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052957 has offset 0).

The definition of A052957 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-2x-2x^2)/(1-2x-2x^2+4x^3))` (program `A052957.P12415846010166955522`, by `A052957.P12415846010166955522.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052957.P12415846010166955522

`ogf((2-2x-2x^2)/(1-2x-2x^2+4x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052957

/-- `ogf((2-2x-2x^2)/(1-2x-2x^2+4x^3))` -/
def P12415846010166955522.Spec : Prop :=
  ∀ n, P12415846010166955522.a n = A052957 n

theorem P12415846010166955522.correct : P12415846010166955522.Spec := by
  intro n
  simp only [A052957]

end A052957

/-! ## A052957.P872616434336003848

`2^n+2^((n-1)/2)*(1+(-1)^n)/sqrt(2)`
-/

namespace A052957.P872616434336003848
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℝ) + (2 : ℝ) ^ (((n : ℤ) - 1 : ℚ) / 2 : ℝ) * (1 + (-1) ^ n : ℝ) / Real.sqrt (2 : ℝ)

end

end A052957.P872616434336003848

namespace A052957

/-- `2^n+2^((n-1)/2)*(1+(-1)^n)/sqrt(2)` -/
def P872616434336003848.Spec : Prop :=
  ∀ n, P872616434336003848.a n = (A052957 n : ℝ)

end A052957

/-! ## A052957.P3939584844140272210

`2*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=2, a(1)=2, a(2)=6`
-/

namespace A052957.P3939584844140272210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 6] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3)

end

end A052957.P3939584844140272210

namespace A052957

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P3939584844140272210.Spec : Prop :=
  ∀ n, P3939584844140272210.a n = A052957 n

/-- Found by the tactic `generating_function`. -/
theorem P3939584844140272210.correct : P3939584844140272210.Spec := by
  sequence_tactic Tactics.generating_function [A052957] [A052957.P3939584844140272210.a, A052957.P12415846010166955522.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -2, 4], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052957

/-! ## A052957.P18167388811763707503

`2^(n-1)+2*a(n-2)` with `a(0)=2, a(1)=2`
-/

namespace A052957.P18167388811763707503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 2] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 2 * a (n - 2)

end

end A052957.P18167388811763707503

namespace A052957

/-- `2^(n-1)+2*a(n-2)` -/
def P18167388811763707503.Spec : Prop :=
  ∀ n, P18167388811763707503.a n = (A052957 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18167388811763707503.correct : P18167388811763707503.Spec := by
  sequence_tactic Tactics.generating_function [A052957] [A052957.P18167388811763707503.a, A052957.P12415846010166955522.a] [] {numerator := [2, -2, -2], denominator := [1, -2, -2, 4], expansion := "canonical", seeds := 2, shifts := [2], features := ["zpow"]}

end A052957

/-! ## A052957.P2915472139970255746

`∑[2*A113979(n)]`
-/

namespace A052957.P2915472139970255746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A113979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052957.P2915472139970255746

namespace A052957

/-- `∑[2*A113979(n)]` -/
def P2915472139970255746.Spec : Prop :=
  ∀ n, P2915472139970255746.a n = A052957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2915472139970255746.correct : P2915472139970255746.Spec := by
  sequence_tactic Tactics.common_recurrence [A052957] [A052957.P2915472139970255746.f1, A052957.P2915472139970255746.a, A052957.P12415846010166955522.a] [A113979, A113979.P6023642388106884257.a] {expansion := "canonical", numerator := [2, -2, -2], denominator := [1, -2, -2, 4], common := [1, -3, 0, 6, -4], part := [1, -2, -2, 4], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -2, 0, 1], [1, -2, -2, 4], [1], 0, 0, []]]}

end A052957

/-! ## A052957.P10893805095679671416

`2*Δ[A005418(n+1)]`
-/

namespace A052957.P10893805095679671416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A052957.P10893805095679671416

namespace A052957

/-- `2*Δ[A005418(n+1)]` -/
def P10893805095679671416.Spec : Prop :=
  ∀ n, P10893805095679671416.a n = A052957 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10893805095679671416.correct : P10893805095679671416.Spec := by
  sequence_tactic Tactics.common_recurrence [A052957] [A052957.P10893805095679671416.f1, A052957.P10893805095679671416.a, A052957.P12415846010166955522.a] [A005418, A005418.P8346751238457652040.a] {expansion := "canonical", numerator := [2, -2, -2], denominator := [1, -2, -2, 4], common := [1, -2, -2, 4], part := [1, -2, -2, 4], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 0, -3], [1, -2, -2, 4], [1], 1, 1, []], [[1, 0, -3], [1, -2, -2, 4], [1], 2, 1, []]]}

end A052957

/-! ## A052957.P17209336103936758005

`2*Δ[A056326(n+1)]`
-/

namespace A052957.P17209336103936758005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A052957.P17209336103936758005

namespace A052957

/-- `2*Δ[A056326(n+1)]` -/
def P17209336103936758005.Spec : Prop :=
  ∀ n, P17209336103936758005.a n = A052957 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17209336103936758005.correct : P17209336103936758005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052957] [A052957.P17209336103936758005.f1, A052957.P17209336103936758005.a, A052957.P12415846010166955522.a] [A056326, A056326.P13285734018320765165.a, A005418, A005418.P8346751238457652040.a]

end A052957

/-! ## A052957.P17037553200476251684

`A045674(A042964(n+1))`
-/

namespace A052957.P17037553200476251684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045674 (A042964 (n + 1)).toNat

end

end A052957.P17037553200476251684

namespace A052957

/-- `A045674(A042964(n+1))` -/
def P17037553200476251684.Spec : Prop :=
  ∀ n, P17037553200476251684.a n = A052957 n

end A052957

/-! ## A052957.P484349049615735046

`xor(A077957(n), A171559(n))`
-/

namespace A052957.P484349049615735046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077957 n) (A171559 n)

end

end A052957.P484349049615735046

namespace A052957

/-- `xor(A077957(n), A171559(n))` -/
def P484349049615735046.Spec : Prop :=
  ∀ n, P484349049615735046.a n = A052957 n

end A052957

/-! ## A052957.P17663601956483427385

`A000079(n)/A017912(n)*A136417(n)`
-/

namespace A052957.P17663601956483427385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A017912 n : ℚ) * (A136417 n : ℚ)

end

end A052957.P17663601956483427385

namespace A052957

/-- `A000079(n)/A017912(n)*A136417(n)` -/
def P17663601956483427385.Spec : Prop :=
  ∀ n, P17663601956483427385.a n = (A052957 n : ℚ)

end A052957

/-!
# A052958: Expansion of g.f.: (1-x)/(1-3*x-2*x^3+2*x^4).

The programs for A052958, the canonical program `A052958.P528274782460061342` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052958 has offset 0).

The definition of A052958 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x-2x^3+2x^4))` (program `A052958.P528274782460061342`, by `A052958.P528274782460061342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052958.P528274782460061342

`ogf((1-x)/(1-3x-2x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052958

/-- `ogf((1-x)/(1-3x-2x^3+2x^4))` -/
def P528274782460061342.Spec : Prop :=
  ∀ n, P528274782460061342.a n = A052958 n

theorem P528274782460061342.correct : P528274782460061342.Spec := by
  intro n
  simp only [A052958]

end A052958

/-! ## A052958.P8649386953948943494

`3*a(n-1)+2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=20`
-/

namespace A052958.P8649386953948943494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6, 20] fun n a =>
  3 * a (n - 1) + 2 * a (n - 3) - 2 * a (n - 4)

end

end A052958.P8649386953948943494

namespace A052958

/-- `3*a(n-1)+2*a(n-3)-2*a(n-4)` -/
def P8649386953948943494.Spec : Prop :=
  ∀ n, P8649386953948943494.a n = A052958 n

/-- Found by the tactic `generating_function`. -/
theorem P8649386953948943494.correct : P8649386953948943494.Spec := by
  sequence_tactic Tactics.generating_function [A052958] [A052958.P8649386953948943494.a, A052958.P528274782460061342.a] [] {numerator := [1, -1], denominator := [1, -3, 0, -2, 2], expansion := "canonical", seeds := 4, shifts := [1, 3, 4], features := []}

end A052958

/-! ## A052958.P14917319664243665282

`A187187(2*(A022020(n)-1))`
-/

namespace A052958.P14917319664243665282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187187 (2 * (A022020 n - 1)).toNat

end

end A052958.P14917319664243665282

namespace A052958

/-- `A187187(2*(A022020(n)-1))` -/
def P14917319664243665282.Spec : Prop :=
  ∀ n, P14917319664243665282.a n = A052958 n

end A052958

/-!
# A052959: a(2n) = a(2n-1)+a(2n-2), a(2n+1) = a(2n)+a(2n-1)-1, a(0)=2, a(1)=1.

The programs for A052959, the canonical program `A052959.P4550285908170391056` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052959 has offset 0).

The definition of A052959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052959.P15588313954811934779

`ogf((2-x-2x^2)/(1-x-2x^2+x^3+x^4))`
-/

namespace A052959.P15588313954811934779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -2] [1, -1, -2, 1, 1] n

end

end A052959.P15588313954811934779

namespace A052959

/-- `ogf((2-x-2x^2)/(1-x-2x^2+x^3+x^4))` -/
def P15588313954811934779.Spec : Prop :=
  ∀ n, P15588313954811934779.a n = A052959 n

/-- Found by the tactic `generating_function`. -/
theorem P15588313954811934779.correct : P15588313954811934779.Spec := by
  sequence_tactic Tactics.generating_function [A052959] [A052959.P15588313954811934779.a, A052959.P4550285908170391056.a] [] {numerator := [2, -1, -2], denominator := [1, -1, -2, 1, 1], expansion := "program", seeds := 3, shifts := [2, 3], features := []}

end A052959

/-! ## A052959.P4550285908170391056

`2*a(n-2)+a(n-3)-1` with `a(0)=2, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052959

/-- `2*a(n-2)+a(n-3)-1` -/
def P4550285908170391056.Spec : Prop :=
  ∀ n, P4550285908170391056.a n = A052959 n

theorem P4550285908170391056.correct : P4550285908170391056.Spec := by
  intro n
  simp only [A052959]

end A052959

/-! ## A052959.P14796177898797966849

`A000045(n+1)+(1+(-1)^n)/2`
-/

namespace A052959.P14796177898797966849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) + (1 + (-1) ^ n : ℚ) / 2

end

end A052959.P14796177898797966849

namespace A052959

/-- `A000045(n+1)+(1+(-1)^n)/2` -/
def P14796177898797966849.Spec : Prop :=
  ∀ n, P14796177898797966849.a n = (A052959 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14796177898797966849.correct : P14796177898797966849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P14796177898797966849.a, A052959.P4550285908170391056.a] [A000045, A000045.P1633355882836688186.a]

end A052959

/-! ## A052959.P9071478058014501832

`∑{#}[n, C(#, n-#)+(-1)^(n-#)]`
-/

namespace A052959.P9071478058014501832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((Nat.choose k ((n : ℤ) - (k : ℤ)).toNat : ℚ) + (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ))

end

end A052959.P9071478058014501832

namespace A052959

/-- `∑{#}[n, C(#, n-#)+(-1)^(n-#)]` -/
def P9071478058014501832.Spec : Prop :=
  ∀ n, P9071478058014501832.a n = (A052959 n : ℚ)

end A052959

/-! ## A052959.P3004972828757670193

`∑[ogf((-2+x+2x^2)/(-1+2x^2+x^3))]`
-/

namespace A052959.P3004972828757670193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, -2] [1, 0, -2, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052959.P3004972828757670193

namespace A052959

/-- `∑[ogf((-2+x+2x^2)/(-1+2x^2+x^3))]` -/
def P3004972828757670193.Spec : Prop :=
  ∀ n, P3004972828757670193.a n = A052959 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3004972828757670193.correct : P3004972828757670193.Spec := by
  sequence_tactic Tactics.keepers_merged [A052959] [A052959.P3004972828757670193.f1, A052959.P3004972828757670193.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P16015223461873682798

`a(n-1)+a(n-2)-n%2` with `a(0)=2, a(1)=1`
-/

namespace A052959.P16015223461873682798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (n - 1) + (a (n - 2) - ((n % 2 : ℕ) : ℤ))

end

end A052959.P16015223461873682798

namespace A052959

/-- `a(n-1)+a(n-2)-n%2` -/
def P16015223461873682798.Spec : Prop :=
  ∀ n, P16015223461873682798.a n = A052959 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16015223461873682798.correct : P16015223461873682798.Spec := by
  sequence_tactic Tactics.keepers_merged [A052959] [A052959.P16015223461873682798.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P1900095164104163943

`a(n-1)+a(n-2)-and(1, n)` with `a(0)=2, a(1)=1`
-/

namespace A052959.P1900095164104163943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (n - 1) + (a (n - 2) - (Nat.land 1 n : ℤ))

end

end A052959.P1900095164104163943

namespace A052959

/-- `a(n-1)+a(n-2)-and(1, n)` -/
def P1900095164104163943.Spec : Prop :=
  ∀ n, P1900095164104163943.a n = A052959 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P1900095164104163943.correct : P1900095164104163943.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052959] [A052959.P1900095164104163943.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P3155012826296750596

`a(n-1)-(and(1, n)-a(n-2))` with `a(0)=2, a(1)=1`
-/

namespace A052959.P3155012826296750596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (n - 1) - ((Nat.land 1 n : ℤ) - a (n - 2))

end

end A052959.P3155012826296750596

namespace A052959

/-- `a(n-1)-(and(1, n)-a(n-2))` -/
def P3155012826296750596.Spec : Prop :=
  ∀ n, P3155012826296750596.a n = A052959 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P3155012826296750596.correct : P3155012826296750596.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052959] [A052959.P3155012826296750596.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P4831283486062874479

`2*a(n-2)-(1-a(n-3))` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A052959.P4831283486062874479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  2 * a (n - 2) - (1 - a (n - 3))

end

end A052959.P4831283486062874479

namespace A052959

/-- `2*a(n-2)-(1-a(n-3))` -/
def P4831283486062874479.Spec : Prop :=
  ∀ n, P4831283486062874479.a n = A052959 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4831283486062874479.correct : P4831283486062874479.Spec := by
  sequence_tactic Tactics.unfold_ring [A052959] [A052959.P4831283486062874479.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P15107443800674471779

`gcd(2, n)-2+a(n-1)+a(n-2)` with `a(0)=2, a(1)=1`
-/

namespace A052959.P15107443800674471779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  (Nat.gcd 2 n : ℤ) - 2 + (a (n - 1) + a (n - 2))

end

end A052959.P15107443800674471779

namespace A052959

/-- `gcd(2, n)-2+a(n-1)+a(n-2)` -/
def P15107443800674471779.Spec : Prop :=
  ∀ n, P15107443800674471779.a n = A052959 n

end A052959

/-! ## A052959.P50730698361476495

`a(n-2)-1+a(n-2)+a(n-3)` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A052959.P50730698361476495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  a (n - 2) - 1 + (a (n - 2) + a (n - 3))

end

end A052959.P50730698361476495

namespace A052959

/-- `a(n-2)-1+a(n-2)+a(n-3)` -/
def P50730698361476495.Spec : Prop :=
  ∀ n, P50730698361476495.a n = A052959 n

/-- Found by the tactic `unfold_ring`. -/
theorem P50730698361476495.correct : P50730698361476495.Spec := by
  sequence_tactic Tactics.unfold_ring [A052959] [A052959.P50730698361476495.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P14874854891977082648

`a(n-2)-(1-a(n-2)-a(n-3))` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A052959.P14874854891977082648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3] fun n a =>
  a (n - 2) - (1 - a (n - 2) - a (n - 3))

end

end A052959.P14874854891977082648

namespace A052959

/-- `a(n-2)-(1-a(n-2)-a(n-3))` -/
def P14874854891977082648.Spec : Prop :=
  ∀ n, P14874854891977082648.a n = A052959 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14874854891977082648.correct : P14874854891977082648.Spec := by
  sequence_tactic Tactics.unfold_ring [A052959] [A052959.P14874854891977082648.a, A052959.P4550285908170391056.a] []

end A052959

/-! ## A052959.P14073715488391903986

`A109522(1+n)`
-/

namespace A052959.P14073715488391903986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109522 (1 + n)

end

end A052959.P14073715488391903986

namespace A052959

/-- `A109522(1+n)` -/
def P14073715488391903986.Spec : Prop :=
  ∀ n, P14073715488391903986.a n = A052959 n

end A052959

/-! ## A052959.P17439939243779875822

`A000071(n+1)+gcd(2, n)`
-/

namespace A052959.P17439939243779875822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (Nat.gcd 2 n : ℤ)

end

end A052959.P17439939243779875822

namespace A052959

/-- `A000071(n+1)+gcd(2, n)` -/
def P17439939243779875822.Spec : Prop :=
  ∀ n, P17439939243779875822.a n = A052959 n

end A052959

/-! ## A052959.P5722017768158325438

`∑[A000045(n)-a(n-1)]` with `a(0)=2`
-/

namespace A052959.P5722017768158325438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A000045 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052959.P5722017768158325438

namespace A052959

/-- `∑[A000045(n)-a(n-1)]` -/
def P5722017768158325438.Spec : Prop :=
  ∀ n, P5722017768158325438.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5722017768158325438.correct : P5722017768158325438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P5722017768158325438.f1, A052959.P5722017768158325438.a, A052959.P4550285908170391056.a] [A000045, A000045.P1633355882836688186.a]

end A052959

/-! ## A052959.P11711888689492182420

`(n+1)%2+A000045(n+1)`
-/

namespace A052959.P11711888689492182420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) + A000045 (n + 1)

end

end A052959.P11711888689492182420

namespace A052959

/-- `(n+1)%2+A000045(n+1)` -/
def P11711888689492182420.Spec : Prop :=
  ∀ n, P11711888689492182420.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11711888689492182420.correct : P11711888689492182420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P11711888689492182420.a, A052959.P4550285908170391056.a] [A000045, A000045.P1633355882836688186.a]

end A052959

/-! ## A052959.P13303308858362232162

`A000032(n-1)+a(n-4)` with `a(0)=2, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A052959.P13303308858362232162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 3, 3] fun n a =>
  A000032 (n - 1) + a (n - 4)

end

end A052959.P13303308858362232162

namespace A052959

/-- `A000032(n-1)+a(n-4)` -/
def P13303308858362232162.Spec : Prop :=
  ∀ n, P13303308858362232162.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13303308858362232162.correct : P13303308858362232162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P13303308858362232162.a, A052959.P4550285908170391056.a] [A000032, A000032.P8352177345629330861.a]

end A052959

/-! ## A052959.P17474382731555969527

`A127968(n)+A033999(n)`
-/

namespace A052959.P17474382731555969527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 n + A033999 n

end

end A052959.P17474382731555969527

namespace A052959

/-- `A127968(n)+A033999(n)` -/
def P17474382731555969527.Spec : Prop :=
  ∀ n, P17474382731555969527.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17474382731555969527.correct : P17474382731555969527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P17474382731555969527.a, A052959.P4550285908170391056.a] [A033999, A033999.P17703899380244199787.a, A127968, A127968.P16396371746639466905.a]

end A052959

/-! ## A052959.P7509821088694160780

`∑[A212804(n)+A033999(n)]`
-/

namespace A052959.P7509821088694160780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052959.P7509821088694160780

namespace A052959

/-- `∑[A212804(n)+A033999(n)]` -/
def P7509821088694160780.Spec : Prop :=
  ∀ n, P7509821088694160780.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7509821088694160780.correct : P7509821088694160780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P7509821088694160780.f1, A052959.P7509821088694160780.a, A052959.P4550285908170391056.a] [A033999, A033999.P17703899380244199787.a, A212804, A212804.P11720252403142705008.a]

end A052959

/-! ## A052959.P5568173326360206716

`A007492(n+1)+A000035(n)`
-/

namespace A052959.P5568173326360206716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007492 (n + 1) + A000035 n

end

end A052959.P5568173326360206716

namespace A052959

/-- `A007492(n+1)+A000035(n)` -/
def P5568173326360206716.Spec : Prop :=
  ∀ n, P5568173326360206716.a n = A052959 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5568173326360206716.correct : P5568173326360206716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052959] [A052959.P5568173326360206716.a, A052959.P4550285908170391056.a] [A000035, A000035.P2023072528413494694.a, A007492, A007492.P3468359899504453901.a, A000045, A000045.P1633355882836688186.a]

end A052959

/-!
# A052960: Expansion of ( 1-x-x^2 ) / ( 1-2*x-2*x^2+x^3+x^4 ).

The programs for A052960, the canonical program `A052960.P13713803081637027407` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052960 has offset 0).

The definition of A052960 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^2)/(1-2x-2x^2+x^3+x^4))` (program `A052960.P13713803081637027407`, by `A052960.P13713803081637027407.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052960.P13713803081637027407

`ogf((1-x-x^2)/(1-2x-2x^2+x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052960

/-- `ogf((1-x-x^2)/(1-2x-2x^2+x^3+x^4))` -/
def P13713803081637027407.Spec : Prop :=
  ∀ n, P13713803081637027407.a n = A052960 n

theorem P13713803081637027407.correct : P13713803081637027407.Spec := by
  intro n
  simp only [A052960]

end A052960

/-! ## A052960.P7719077476513072896

`2*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=7`
-/

namespace A052960.P7719077476513072896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 7] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - a (n - 3) - a (n - 4)

end

end A052960.P7719077476513072896

namespace A052960

/-- `2*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` -/
def P7719077476513072896.Spec : Prop :=
  ∀ n, P7719077476513072896.a n = A052960 n

/-- Found by the tactic `generating_function`. -/
theorem P7719077476513072896.correct : P7719077476513072896.Spec := by
  sequence_tactic Tactics.generating_function [A052960] [A052960.P7719077476513072896.a, A052960.P13713803081637027407.a] [] {numerator := [1, -1, -1], denominator := [1, -2, -2, 1, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A052960

/-! ## A052960.P18283902520763229610

`A052988(n+2)%Δ[A123888(n)]`
-/

namespace A052960.P18283902520763229610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123888 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052988 (n + 2)) (f1 (n + 1) - f1 n)

end

end A052960.P18283902520763229610

namespace A052960

/-- `A052988(n+2)%Δ[A123888(n)]` -/
def P18283902520763229610.Spec : Prop :=
  ∀ n, P18283902520763229610.a n = A052960 n

end A052960

/-! ## A052960.P7884397746316568069

`A004396(A004396(2*a(n-2)+5*a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A052960.P7884397746316568069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A004396 (A004396 (2 * a (n - 2) + 5 * a (n - 1)).toNat).toNat

end

end A052960.P7884397746316568069

namespace A052960

/-- `A004396(A004396(2*a(n-2)+5*a(n-1)))` -/
def P7884397746316568069.Spec : Prop :=
  ∀ n, P7884397746316568069.a n = A052960 n

end A052960

/-! ## A052960.P9802672738108670377

`A152467(A052952(2*n+1))+A004148(n)`
-/

namespace A052960.P9802672738108670377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A052952 (2 * n + 1)).toNat + A004148 n

end

end A052960.P9802672738108670377

namespace A052960

/-- `A152467(A052952(2*n+1))+A004148(n)` -/
def P9802672738108670377.Spec : Prop :=
  ∀ n, P9802672738108670377.a n = A052960 n

end A052960

/-!
# A052961: Expansion of (1 - 3*x) / (1 - 5*x + 3*x^2).

The programs for A052961, the canonical program `A052961.P8721943041283331526` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052961 has offset 0).

The definition of A052961 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x)/(1-5x+3x^2))` (program `A052961.P8721943041283331526`, by `A052961.P8721943041283331526.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052961.P8721943041283331526

`ogf((1-3x)/(1-5x+3x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052961

/-- `ogf((1-3x)/(1-5x+3x^2))` -/
def P8721943041283331526.Spec : Prop :=
  ∀ n, P8721943041283331526.a n = A052961 n

theorem P8721943041283331526.correct : P8721943041283331526.Spec := by
  intro n
  simp only [A052961]

end A052961

/-! ## A052961.P11127706491264494156

`5*a(n-1)-3*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A052961.P11127706491264494156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  5 * a (n - 1) - 3 * a (n - 2)

end

end A052961.P11127706491264494156

namespace A052961

/-- `5*a(n-1)-3*a(n-2)` -/
def P11127706491264494156.Spec : Prop :=
  ∀ n, P11127706491264494156.a n = A052961 n

/-- Found by the tactic `generating_function`. -/
theorem P11127706491264494156.correct : P11127706491264494156.Spec := by
  sequence_tactic Tactics.generating_function [A052961] [A052961.P11127706491264494156.a, A052961.P8721943041283331526.a] [] {numerator := [1, -3], denominator := [1, -5, 3], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052961

/-! ## A052961.P17684945188556305076

`lcm(5, a(n-1))-lcm(3, a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A052961.P17684945188556305076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Int.lcm 5 (a (n - 1)) : ℤ) - (Int.lcm 3 (a (n - 2)) : ℤ)

end

end A052961.P17684945188556305076

namespace A052961

/-- `lcm(5, a(n-1))-lcm(3, a(n-2))` -/
def P17684945188556305076.Spec : Prop :=
  ∀ n, P17684945188556305076.a n = A052961 n

end A052961

/-! ## A052961.P1356480974157895481

`∑[∑[A095940(n)]]+1`
-/

namespace A052961.P1356480974157895481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052961.P1356480974157895481

namespace A052961

/-- `∑[∑[A095940(n)]]+1` -/
def P1356480974157895481.Spec : Prop :=
  ∀ n, P1356480974157895481.a n = A052961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1356480974157895481.correct : P1356480974157895481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052961] [A052961.P1356480974157895481.f2, A052961.P1356480974157895481.f1, A052961.P1356480974157895481.a, A052961.P8721943041283331526.a] [A095940, A095940.P10942198118752155456.a]

end A052961

/-! ## A052961.P15207189466246271330

`A116415(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052961.P15207189466246271330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A116415 (n - 1) + a (n - 1)

end

end A052961.P15207189466246271330

namespace A052961

/-- `A116415(n-1)+a(n-1)` -/
def P15207189466246271330.Spec : Prop :=
  ∀ n, P15207189466246271330.a n = A052961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15207189466246271330.correct : P15207189466246271330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052961] [A052961.P15207189466246271330.a, A052961.P8721943041283331526.a] [A116415, A116415.P6847874345185300665.a]

end A052961

/-! ## A052961.P11946393229689384041

`∑[A116415(A028310(n)-1)]`
-/

namespace A052961.P11946393229689384041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116415 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052961.P11946393229689384041

namespace A052961

/-- `∑[A116415(A028310(n)-1)]` -/
def P11946393229689384041.Spec : Prop :=
  ∀ n, P11946393229689384041.a n = A052961 n

end A052961

/-! ## A052961.P12507097040371123955

`A081704(n)-∑[A095940(n)]`
-/

namespace A052961.P12507097040371123955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052961.P12507097040371123955

namespace A052961

/-- `A081704(n)-∑[A095940(n)]` -/
def P12507097040371123955.Spec : Prop :=
  ∀ n, P12507097040371123955.a n = A052961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12507097040371123955.correct : P12507097040371123955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052961] [A052961.P12507097040371123955.f1, A052961.P12507097040371123955.a, A052961.P8721943041283331526.a] [A081704, A081704.P18299888481502434258.a, A095940, A095940.P10942198118752155456.a]

end A052961

/-! ## A052961.P3802922362447630952

`∑[A095939(n)-A095940(n)]`
-/

namespace A052961.P3802922362447630952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 n - A095940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052961.P3802922362447630952

namespace A052961

/-- `∑[A095939(n)-A095940(n)]` -/
def P3802922362447630952.Spec : Prop :=
  ∀ n, P3802922362447630952.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3802922362447630952.correct : P3802922362447630952.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P3802922362447630952.f1, A052961.P3802922362447630952.a, A052961.P8721943041283331526.a] [A095939, A095939.P15158776874180774160.a, A095940, A095940.P10942198118752155456.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -6, 8, -3], part := [1, -5, 3], cofactor := [1, -1], base := 3, partial_sum := 1, terms := [[[0, 0, 0], [1, -5, 3], [1], 0, 0, [3, 1, 2]], [[0, 1, -1], [1, -5, 3], [1], 0, 0, []]]}

end A052961

/-! ## A052961.P7311732575848266087

`∑[A095934(n)-2*A095940(n)]`
-/

namespace A052961.P7311732575848266087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095934 n - 2 * A095940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052961.P7311732575848266087

namespace A052961

/-- `∑[A095934(n)-2*A095940(n)]` -/
def P7311732575848266087.Spec : Prop :=
  ∀ n, P7311732575848266087.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7311732575848266087.correct : P7311732575848266087.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P7311732575848266087.f1, A052961.P7311732575848266087.a, A052961.P8721943041283331526.a] [A095934, A095934.P10930955321186613232.a, A095940, A095940.P10942198118752155456.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -6, 8, -3], part := [1, -5, 3], cofactor := [1, -1], base := 3, partial_sum := 1, terms := [[[1, -2, 1], [1, -5, 3], [1], 0, 0, []], [[0, 1, -1], [1, -5, 3], [1], 0, 0, []]]}

end A052961

/-! ## A052961.P9636072121315286614

`A116415(n)+A106732(n)`
-/

namespace A052961.P9636072121315286614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116415 n + A106732 n

end

end A052961.P9636072121315286614

namespace A052961

/-- `A116415(n)+A106732(n)` -/
def P9636072121315286614.Spec : Prop :=
  ∀ n, P9636072121315286614.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9636072121315286614.correct : P9636072121315286614.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P9636072121315286614.a, A052961.P8721943041283331526.a] [A106732, A106732.P6829274941132407595.a, A116415, A116415.P6847874345185300665.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, -3], [1, -5, 3], [1], 0, 0, []], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P3680703303608629630

`A228569(n)-A081704(n)`
-/

namespace A052961.P3680703303608629630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228569 n - A081704 n

end

end A052961.P3680703303608629630

namespace A052961

/-- `A228569(n)-A081704(n)` -/
def P3680703303608629630.Spec : Prop :=
  ∀ n, P3680703303608629630.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3680703303608629630.correct : P3680703303608629630.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P3680703303608629630.a, A052961.P8721943041283331526.a] [A081704, A081704.P18299888481502434258.a, A228569, A228569.P3710550462835731780.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[2, -5], [1, -5, 3], [1], 0, 0, []]]}

end A052961

/-! ## A052961.P12199312781366641208

`2*A081704(n)-A018902(n)`
-/

namespace A052961.P12199312781366641208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081704 n - A018902 n

end

end A052961.P12199312781366641208

namespace A052961

/-- `2*A081704(n)-A018902(n)` -/
def P12199312781366641208.Spec : Prop :=
  ∀ n, P12199312781366641208.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12199312781366641208.correct : P12199312781366641208.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P12199312781366641208.a, A052961.P8721943041283331526.a] [A018902, A018902.P6341118804113423850.a, A081704, A081704.P18299888481502434258.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P16231593988730442348

`2*A018902(n)-A109114(n)`
-/

namespace A052961.P16231593988730442348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018902 n - A109114 n

end

end A052961.P16231593988730442348

namespace A052961

/-- `2*A018902(n)-A109114(n)` -/
def P16231593988730442348.Spec : Prop :=
  ∀ n, P16231593988730442348.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16231593988730442348.correct : P16231593988730442348.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P16231593988730442348.a, A052961.P8721943041283331526.a] [A018902, A018902.P6341118804113423850.a, A109114, A109114.P6754740154203123611.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P1960291753161501942

`A018902(n)-∑[2*A095940(n)]`
-/

namespace A052961.P1960291753161501942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018902 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052961.P1960291753161501942

namespace A052961

/-- `A018902(n)-∑[2*A095940(n)]` -/
def P1960291753161501942.Spec : Prop :=
  ∀ n, P1960291753161501942.a n = A052961 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1960291753161501942.correct : P1960291753161501942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052961] [A052961.P1960291753161501942.f1, A052961.P1960291753161501942.a, A052961.P8721943041283331526.a] [A018902, A018902.P6341118804113423850.a, A095940, A095940.P10942198118752155456.a]

end A052961

/-! ## A052961.P14085132246294298743

`A081704(n+1)-2*A116415(n)`
-/

namespace A052961.P14085132246294298743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 (n + 1) - 2 * A116415 n

end

end A052961.P14085132246294298743

namespace A052961

/-- `A081704(n+1)-2*A116415(n)` -/
def P14085132246294298743.Spec : Prop :=
  ∀ n, P14085132246294298743.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14085132246294298743.correct : P14085132246294298743.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P14085132246294298743.a, A052961.P8721943041283331526.a] [A081704, A081704.P18299888481502434258.a, A116415, A116415.P6847874345185300665.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 1, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P9089014655498914645

`A081704(n)+A018902(n)-A116415(n)`
-/

namespace A052961.P9089014655498914645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 n + A018902 n - A116415 n

end

end A052961.P9089014655498914645

namespace A052961

/-- `A081704(n)+A018902(n)-A116415(n)` -/
def P9089014655498914645.Spec : Prop :=
  ∀ n, P9089014655498914645.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9089014655498914645.correct : P9089014655498914645.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P9089014655498914645.a, A052961.P8721943041283331526.a] [A018902, A018902.P6341118804113423850.a, A081704, A081704.P18299888481502434258.a, A116415, A116415.P6847874345185300665.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P1174717180451697310

`A010903(n)-(A116415(n)+A109114(n))`
-/

namespace A052961.P1174717180451697310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010903 n - (A116415 n + A109114 n)

end

end A052961.P1174717180451697310

namespace A052961

/-- `A010903(n)-(A116415(n)+A109114(n))` -/
def P1174717180451697310.Spec : Prop :=
  ∀ n, P1174717180451697310.a n = A052961 n

end A052961

/-! ## A052961.P11375942836345679678

`A081704(n)+A081704(n)-A095940(n+1)`
-/

namespace A052961.P11375942836345679678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 n + (A081704 n - A095940 (n + 1))

end

end A052961.P11375942836345679678

namespace A052961

/-- `A081704(n)+A081704(n)-A095940(n+1)` -/
def P11375942836345679678.Spec : Prop :=
  ∀ n, P11375942836345679678.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11375942836345679678.correct : P11375942836345679678.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P11375942836345679678.a, A052961.P8721943041283331526.a] [A081704, A081704.P18299888481502434258.a, A095940, A095940.P10942198118752155456.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 1, -1], [1, -5, 3], [1], 1, 0, []]]}

end A052961

/-! ## A052961.P13999124073122907903

`A095934(n+1)-(A116415(n)+A109114(n))`
-/

namespace A052961.P13999124073122907903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095934 (n + 1) - (A116415 n + A109114 n)

end

end A052961.P13999124073122907903

namespace A052961

/-- `A095934(n+1)-(A116415(n)+A109114(n))` -/
def P13999124073122907903.Spec : Prop :=
  ∀ n, P13999124073122907903.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13999124073122907903.correct : P13999124073122907903.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P13999124073122907903.a, A052961.P8721943041283331526.a] [A095934, A095934.P10930955321186613232.a, A109114, A109114.P6754740154203123611.a, A116415, A116415.P6847874345185300665.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[1, -2, 1], [1, -5, 3], [1], 1, 0, []], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]]]}

end A052961

/-! ## A052961.P853029075027736111

`A081704(n+1)+A081704(n)-A095934(n+1)`
-/

namespace A052961.P853029075027736111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 (n + 1) + (A081704 n - A095934 (n + 1))

end

end A052961.P853029075027736111

namespace A052961

/-- `A081704(n+1)+A081704(n)-A095934(n+1)` -/
def P853029075027736111.Spec : Prop :=
  ∀ n, P853029075027736111.a n = A052961 n

/-- Found by the tactic `common_recurrence`. -/
theorem P853029075027736111.correct : P853029075027736111.Spec := by
  sequence_tactic Tactics.common_recurrence [A052961] [A052961.P853029075027736111.a, A052961.P8721943041283331526.a] [A081704, A081704.P18299888481502434258.a, A095934, A095934.P10930955321186613232.a] {expansion := "canonical", numerator := [1, -3], denominator := [1, -5, 3], common := [1, -5, 3], part := [1, -5, 3], cofactor := [1], base := 2, partial_sum := 0, terms := [[[0, 0], [1, -5, 3], [1], 0, 0, [2, 1, 2]], [[0, 0], [1, -5, 3], [1], 1, 0, [2, 1, 2]], [[1, -2, 1], [1, -5, 3], [1], 1, 0, []]]}

end A052961

/-!
# A052962: Expansion of (1-2x^2)/(1-x-3x^2+2x^4).

The programs for A052962, the canonical program `A052962.P9836873201088865446` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052962 has offset 0).

The definition of A052962 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x^2)/(1-x-3x^2+2x^4))` (program `A052962.P9836873201088865446`, by `A052962.P9836873201088865446.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052962.P9836873201088865446

`ogf((1-2x^2)/(1-x-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052962

/-- `ogf((1-2x^2)/(1-x-3x^2+2x^4))` -/
def P9836873201088865446.Spec : Prop :=
  ∀ n, P9836873201088865446.a n = A052962 n

theorem P9836873201088865446.correct : P9836873201088865446.Spec := by
  intro n
  simp only [A052962]

end A052962

/-! ## A052962.P4458529106975208912

`a(n-1)+3*a(n-2)-2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A052962.P4458529106975208912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  a (n - 1) + 3 * a (n - 2) - 2 * a (n - 4)

end

end A052962.P4458529106975208912

namespace A052962

/-- `a(n-1)+3*a(n-2)-2*a(n-4)` -/
def P4458529106975208912.Spec : Prop :=
  ∀ n, P4458529106975208912.a n = A052962 n

/-- Found by the tactic `generating_function`. -/
theorem P4458529106975208912.correct : P4458529106975208912.Spec := by
  sequence_tactic Tactics.generating_function [A052962] [A052962.P4458529106975208912.a, A052962.P9836873201088865446.a] [] {numerator := [1, 0, -2], denominator := [1, -1, -3, 0, 2], expansion := "canonical", seeds := 4, shifts := [1, 2, 4], features := []}

end A052962

/-! ## A052962.P17550326899649782837

`Δ[A052933(n+1)]-∑[A052933(n)]`
-/

namespace A052962.P17550326899649782837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052933 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A052962.P17550326899649782837

namespace A052962

/-- `Δ[A052933(n+1)]-∑[A052933(n)]` -/
def P17550326899649782837.Spec : Prop :=
  ∀ n, P17550326899649782837.a n = A052962 n

end A052962

/-! ## A052962.P641141170433086520

`∑[A281716(n+3)%A281716(n+2)]`
-/

namespace A052962.P641141170433086520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A281716 (n + 3)) (A281716 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052962.P641141170433086520

namespace A052962

/-- `∑[A281716(n+3)%A281716(n+2)]` -/
def P641141170433086520.Spec : Prop :=
  ∀ n, P641141170433086520.a n = A052962 n

end A052962

/-! ## A052962.P15319490423336884012

`A303961(A133263(n))/A001511(A060048(n+1))`
-/

namespace A052962.P15319490423336884012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A303961 (A133263 n).toNat : ℚ) / (A001511 (A060048 (n + 1)).toNat : ℚ)

end

end A052962.P15319490423336884012

namespace A052962

/-- `A303961(A133263(n))/A001511(A060048(n+1))` -/
def P15319490423336884012.Spec : Prop :=
  ∀ n, P15319490423336884012.a n = (A052962 n : ℚ)

end A052962

/-!
# A052963: a(0)=1, a(1)=2, a(2)=5, a(n) = 3*a(n+2) - a(n+3).

The programs for A052963, the canonical program `A052963.P1342644889911329563` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052963 has offset 0).

The definition of A052963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052963.P1342644889911329563

`ogf((1-x-x^2)/(1-3x+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052963

/-- `ogf((1-x-x^2)/(1-3x+x^3))` -/
def P1342644889911329563.Spec : Prop :=
  ∀ n, P1342644889911329563.a n = A052963 n

theorem P1342644889911329563.correct : P1342644889911329563.Spec := by
  intro n
  simp only [A052963]

end A052963

/-! ## A052963.P8470570176437691920

`3*a(n-1)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052963.P8470570176437691920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  3 * a (n - 1) - a (n - 3)

end

end A052963.P8470570176437691920

namespace A052963

/-- `3*a(n-1)-a(n-3)` -/
def P8470570176437691920.Spec : Prop :=
  ∀ n, P8470570176437691920.a n = A052963 n

/-- Found by the tactic `generating_function`. -/
theorem P8470570176437691920.correct : P8470570176437691920.Spec := by
  sequence_tactic Tactics.generating_function [A052963] [A052963.P8470570176437691920.a, A052963.P1342644889911329563.a] [] {numerator := [1, -1, -1], denominator := [1, -3, 0, 1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052963

/-! ## A052963.P3436673249008487688

`lcm(3, a(n-1))-a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052963.P3436673249008487688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 3)

end

end A052963.P3436673249008487688

namespace A052963

/-- `lcm(3, a(n-1))-a(n-3)` -/
def P3436673249008487688.Spec : Prop :=
  ∀ n, P3436673249008487688.a n = A052963 n

end A052963

/-! ## A052963.P16721166962771977908

`a(n-1)+a(n-1)+a(n-1)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052963.P16721166962771977908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 3)))

end

end A052963.P16721166962771977908

namespace A052963

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-3)` -/
def P16721166962771977908.Spec : Prop :=
  ∀ n, P16721166962771977908.a n = A052963 n

/-- Found by the tactic `generating_function`. -/
theorem P16721166962771977908.correct : P16721166962771977908.Spec := by
  sequence_tactic Tactics.generating_function [A052963] [A052963.P16721166962771977908.a, A052963.P1342644889911329563.a] [] {numerator := [1, -1, -1], denominator := [1, -3, 0, 1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052963

/-! ## A052963.P9687066460099181454

`a(n-1)-(a(n-3)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A052963.P9687066460099181454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1) - a (n - 1))

end

end A052963.P9687066460099181454

namespace A052963

/-- `a(n-1)-(a(n-3)-a(n-1)-a(n-1))` -/
def P9687066460099181454.Spec : Prop :=
  ∀ n, P9687066460099181454.a n = A052963 n

/-- Found by the tactic `generating_function`. -/
theorem P9687066460099181454.correct : P9687066460099181454.Spec := by
  sequence_tactic Tactics.generating_function [A052963] [A052963.P9687066460099181454.a, A052963.P1342644889911329563.a] [] {numerator := [1, -1, -1], denominator := [1, -3, 0, 1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052963

/-! ## A052963.P15509704297223353074

`∑[A123941(n)]+1`
-/

namespace A052963.P15509704297223353074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123941 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052963.P15509704297223353074

namespace A052963

/-- `∑[A123941(n)]+1` -/
def P15509704297223353074.Spec : Prop :=
  ∀ n, P15509704297223353074.a n = A052963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15509704297223353074.correct : P15509704297223353074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052963] [A052963.P15509704297223353074.f1, A052963.P15509704297223353074.a, A052963.P1342644889911329563.a] [A123941, A123941.P14233956720767662706.a]

end A052963

/-! ## A052963.P14515704231141248471

`∑[∑[abs(A122099(n+2))]]+1`
-/

namespace A052963.P14515704231141248471
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122099 (n + 2)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052963.P14515704231141248471

namespace A052963

/-- `∑[∑[abs(A122099(n+2))]]+1` -/
def P14515704231141248471.Spec : Prop :=
  ∀ n, P14515704231141248471.a n = A052963 n

end A052963

/-! ## A052963.P14982414615491382014

`A076264(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052963.P14982414615491382014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076264 (n - 1) + a (n - 1)

end

end A052963.P14982414615491382014

namespace A052963

/-- `A076264(n-1)+a(n-1)` -/
def P14982414615491382014.Spec : Prop :=
  ∀ n, P14982414615491382014.a n = A052963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14982414615491382014.correct : P14982414615491382014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052963] [A052963.P14982414615491382014.a, A052963.P1342644889911329563.a] [A076264, A076264.P7715427346347283912.a]

end A052963

/-! ## A052963.P831056085473351503

`∑[∑[A187504(3*n+1)]]+1`
-/

namespace A052963.P831056085473351503
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052963.P831056085473351503

namespace A052963

/-- `∑[∑[A187504(3*n+1)]]+1` -/
def P831056085473351503.Spec : Prop :=
  ∀ n, P831056085473351503.a n = A052963 n

end A052963

/-! ## A052963.P18128584213975822589

`A018919(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A052963.P18128584213975822589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A018919 (n - 2) + a (n - 1)

end

end A052963.P18128584213975822589

namespace A052963

/-- `A018919(n-2)+a(n-1)` -/
def P18128584213975822589.Spec : Prop :=
  ∀ n, P18128584213975822589.a n = A052963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18128584213975822589.correct : P18128584213975822589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052963] [A052963.P18128584213975822589.a, A052963.P1342644889911329563.a] [A018919, A018919.P15004182511986428332.a]

end A052963

/-! ## A052963.P527941101534665095

`∑[A187506(2*n+1+n)]+1`
-/

namespace A052963.P527941101534665095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187506 (2 * n + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052963.P527941101534665095

namespace A052963

/-- `∑[A187506(2*n+1+n)]+1` -/
def P527941101534665095.Spec : Prop :=
  ∀ n, P527941101534665095.a n = A052963 n

end A052963

/-! ## A052963.P15889212172554053423

`a(n-1)-∑[A122100(n+2)]` with `a(0)=1`
-/

namespace A052963.P15889212172554053423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122100 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052963.P15889212172554053423

namespace A052963

/-- `a(n-1)-∑[A122100(n+2)]` -/
def P15889212172554053423.Spec : Prop :=
  ∀ n, P15889212172554053423.a n = A052963 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15889212172554053423.correct : P15889212172554053423.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052963] [A052963.P15889212172554053423.f1, A052963.P15889212172554053423.a, A052963.P1342644889911329563.a] [A122100, A122100.P5267791835643118732.a]

end A052963

/-! ## A052963.P1057845924928978338

`∑[A038197(A008486(n)-1)]`
-/

namespace A052963.P1057845924928978338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 (A008486 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052963.P1057845924928978338

namespace A052963

/-- `∑[A038197(A008486(n)-1)]` -/
def P1057845924928978338.Spec : Prop :=
  ∀ n, P1057845924928978338.a n = A052963 n

end A052963

/-! ## A052963.P3356001503906993978

`A052545(n)-(A122100(n+1)+A122100(n))`
-/

namespace A052963.P3356001503906993978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052545 n - (A122100 (n + 1) + A122100 n)

end

end A052963.P3356001503906993978

namespace A052963

/-- `A052545(n)-(A122100(n+1)+A122100(n))` -/
def P3356001503906993978.Spec : Prop :=
  ∀ n, P3356001503906993978.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3356001503906993978.correct : P3356001503906993978.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P3356001503906993978.a, A052963.P1342644889911329563.a] [A052545, A052545.P16687892535598241955.a, A122100, A122100.P5267791835643118732.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -3, 0, 1], part := [1, -3, 0, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2, 1], [1, -3, 0, 1], [1], 0, 0, []], [[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]], [[0, 0, 0], [1, -3, 0, 1], [1], 1, 0, [3, 1, 3]]]}

end A052963

/-! ## A052963.P15529133300181674377

`A052536(n)-(A215448(n)+A122100(n+1))`
-/

namespace A052963.P15529133300181674377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052536 n - (A215448 n + A122100 (n + 1))

end

end A052963.P15529133300181674377

namespace A052963

/-- `A052536(n)-(A215448(n)+A122100(n+1))` -/
def P15529133300181674377.Spec : Prop :=
  ∀ n, P15529133300181674377.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15529133300181674377.correct : P15529133300181674377.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P15529133300181674377.a, A052963.P1342644889911329563.a] [A052536, A052536.P4388754108064257520.a, A122100, A122100.P5267791835643118732.a, A215448, A215448.P9384846522557923361.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -3, 0, 1], part := [1, -3, 0, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]], [[0, 0, 0], [1, -3, 0, 1], [1], 1, 0, [3, 1, 3]], [[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]]]}

end A052963

/-! ## A052963.P3423746948778263315

`A091650(n+1)-A091024(n)`
-/

namespace A052963.P3423746948778263315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091650 (n + 1) - A091024 n

end

end A052963.P3423746948778263315

namespace A052963

/-- `A091650(n+1)-A091024(n)` -/
def P3423746948778263315.Spec : Prop :=
  ∀ n, P3423746948778263315.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3423746948778263315.correct : P3423746948778263315.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P3423746948778263315.a, A052963.P1342644889911329563.a] [A091024, A091024.P10379744869245939923.a, A091650, A091650.P14871562926263687047.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -5, 3, 11, -4, -6, 1, 1], part := [1, -5, 3, 11, -4, -6, 1, 1], cofactor := [1, -2, -3, 1, 1], base := 7, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -2, -3, 1, 1], [1, -3, 0, 1], 0, 0, [4, 1, 2, 3, 4]], [[0, 0, 0, 0], [1, -2, -3, 1, 1], [1, -3, 0, 1], 1, 1, [4, 1, 2, 3, 4]]]}

end A052963

/-! ## A052963.P8020097110489328119

`A147704(n+1)-A123941(n)`
-/

namespace A052963.P8020097110489328119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147704 (n + 1) - A123941 n

end

end A052963.P8020097110489328119

namespace A052963

/-- `A147704(n+1)-A123941(n)` -/
def P8020097110489328119.Spec : Prop :=
  ∀ n, P8020097110489328119.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8020097110489328119.correct : P8020097110489328119.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P8020097110489328119.a, A052963.P1342644889911329563.a] [A123941, A123941.P14233956720767662706.a, A147704, A147704.P15131477209894475959.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -3, 0, 1], part := [1, -3, 0, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]], [[0, 0, 0], [1, -3, 0, 1], [1], 1, 0, [3, 1, 3]]]}

end A052963

/-! ## A052963.P9234925310376298292

`∑[A076264(n)]+1-A076264(n)`
-/

namespace A052963.P9234925310376298292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A076264 n)

end

end A052963.P9234925310376298292

namespace A052963

/-- `∑[A076264(n)]+1-A076264(n)` -/
def P9234925310376298292.Spec : Prop :=
  ∀ n, P9234925310376298292.a n = A052963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9234925310376298292.correct : P9234925310376298292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052963] [A052963.P9234925310376298292.f1, A052963.P9234925310376298292.a, A052963.P1342644889911329563.a] [A076264, A076264.P7715427346347283912.a]

end A052963

/-! ## A052963.P8854626003153080567

`A123891(n+1)-(A076264(n)+A052545(n))`
-/

namespace A052963.P8854626003153080567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123891 (n + 1) - (A076264 n + A052545 n)

end

end A052963.P8854626003153080567

namespace A052963

/-- `A123891(n+1)-(A076264(n)+A052545(n))` -/
def P8854626003153080567.Spec : Prop :=
  ∀ n, P8854626003153080567.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8854626003153080567.correct : P8854626003153080567.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P8854626003153080567.a, A052963.P1342644889911329563.a] [A052545, A052545.P16687892535598241955.a, A076264, A076264.P7715427346347283912.a, A123891, A123891.P12058581169349682614.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -3, 0, 1], part := [1, -3, 0, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2, 1], [1, -3, 0, 1], [1], 0, 0, []], [[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]], [[1, 0, -3, 1], [1, -3, 0, 1], [1], 1, 0, []]]}

end A052963

/-! ## A052963.P7618854578070876819

`A123891(n+1)-(A215448(n)+A052545(n+1))`
-/

namespace A052963.P7618854578070876819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123891 (n + 1) - (A215448 n + A052545 (n + 1))

end

end A052963.P7618854578070876819

namespace A052963

/-- `A123891(n+1)-(A215448(n)+A052545(n+1))` -/
def P7618854578070876819.Spec : Prop :=
  ∀ n, P7618854578070876819.a n = A052963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7618854578070876819.correct : P7618854578070876819.Spec := by
  sequence_tactic Tactics.common_recurrence [A052963] [A052963.P7618854578070876819.a, A052963.P1342644889911329563.a] [A052545, A052545.P16687892535598241955.a, A123891, A123891.P12058581169349682614.a, A215448, A215448.P9384846522557923361.a] {expansion := "canonical", numerator := [1, -1, -1], denominator := [1, -3, 0, 1], common := [1, -3, 0, 1], part := [1, -3, 0, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2, 1], [1, -3, 0, 1], [1], 1, 0, []], [[1, 0, -3, 1], [1, -3, 0, 1], [1], 1, 0, []], [[0, 0, 0], [1, -3, 0, 1], [1], 0, 0, [3, 1, 3]]]}

end A052963

/-!
# A052964: Expansion of (1-x)/((1-2x)(1+x-x^2)).

The programs for A052964, the canonical program `A052964.P14206406884658941454` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052964 has offset 0).

The definition of A052964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-3x^2+2x^3))` (program `A052964.P14206406884658941454`, by `A052964.P14206406884658941454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052964.P14206406884658941454

`ogf((1-x)/(1-x-3x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052964

/-- `ogf((1-x)/(1-x-3x^2+2x^3))` -/
def P14206406884658941454.Spec : Prop :=
  ∀ n, P14206406884658941454.a n = A052964 n

theorem P14206406884658941454.correct : P14206406884658941454.Spec := by
  intro n
  simp only [A052964]

end A052964

/-! ## A052964.P17878907870667190565

`(2^(n+1)+A000032(n+2)*(-1)^n)/5`
-/

namespace A052964.P17878907870667190565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) + A000032 (n + 2) * (-1) ^ n : ℚ) / 5

end

end A052964.P17878907870667190565

namespace A052964

/-- `(2^(n+1)+A000032(n+2)*(-1)^n)/5` -/
def P17878907870667190565.Spec : Prop :=
  ∀ n, P17878907870667190565.a n = (A052964 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17878907870667190565.correct : P17878907870667190565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052964] [A052964.P17878907870667190565.a, A052964.P14206406884658941454.a] [A000032, A000032.P8352177345629330861.a]

end A052964

/-! ## A052964.P1706337341265593945

`∑[A104005(n)]`
-/

namespace A052964.P1706337341265593945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052964.P1706337341265593945

namespace A052964

/-- `∑[A104005(n)]` -/
def P1706337341265593945.Spec : Prop :=
  ∀ n, P1706337341265593945.a n = A052964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1706337341265593945.correct : P1706337341265593945.Spec := by
  sequence_tactic Tactics.common_recurrence [A052964] [A052964.P1706337341265593945.f1, A052964.P1706337341265593945.a, A052964.P14206406884658941454.a] [A104005, A104005.P7434025919295921521.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 2], common := [1, -2, -2, 5, -2], part := [1, -1, -3, 2], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -2, 1], [1, -1, -3, 2], [1], 0, 0, []]]}

end A052964

/-! ## A052964.P8414944058425265013

`A173125(n+1)+A173126(n+1)-A054877(n+1)`
-/

namespace A052964.P8414944058425265013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173125 (n + 1) + (A173126 (n + 1) - A054877 (n + 1))

end

end A052964.P8414944058425265013

namespace A052964

/-- `A173125(n+1)+A173126(n+1)-A054877(n+1)` -/
def P8414944058425265013.Spec : Prop :=
  ∀ n, P8414944058425265013.a n = A052964 n

end A052964

/-! ## A052964.P1643938347414538468

`A129720(n+1)+A173126(n+1)-A129722(n+1)`
-/

namespace A052964.P1643938347414538468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129720 (n + 1) + (A173126 (n + 1) - A129722 (n + 1))

end

end A052964.P1643938347414538468

namespace A052964

/-- `A129720(n+1)+A173126(n+1)-A129722(n+1)` -/
def P1643938347414538468.Spec : Prop :=
  ∀ n, P1643938347414538468.a n = A052964 n

end A052964

/-! ## A052964.P968937464664833679

`Δ[abs(A084179(n))]`
-/

namespace A052964.P968937464664833679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084179 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052964.P968937464664833679

namespace A052964

/-- `Δ[abs(A084179(n))]` -/
def P968937464664833679.Spec : Prop :=
  ∀ n, P968937464664833679.a n = A052964 n

end A052964

/-! ## A052964.P14265701873175254805

`A054877(n+2)/2`
-/

namespace A052964.P14265701873175254805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054877 (n + 2) : ℚ) / 2

end

end A052964.P14265701873175254805

namespace A052964

/-- `A054877(n+2)/2` -/
def P14265701873175254805.Spec : Prop :=
  ∀ n, P14265701873175254805.a n = (A052964 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14265701873175254805.correct : P14265701873175254805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052964] [A052964.P14265701873175254805.a, A052964.P14206406884658941454.a] [A054877, A054877.P13342566212816044264.a]

end A052964

/-! ## A052964.P4265300373006653551

`A011782(n)+a(n-2)-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A052964.P4265300373006653551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A011782 n + a (n - 2) - a (n - 1)

end

end A052964.P4265300373006653551

namespace A052964

/-- `A011782(n)+a(n-2)-a(n-1)` -/
def P4265300373006653551.Spec : Prop :=
  ∀ n, P4265300373006653551.a n = A052964 n

end A052964

/-! ## A052964.P9598557493305636987

`abs(A084179(n+1)+A084179(n))`
-/

namespace A052964.P9598557493305636987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084179 (n + 1) + A084179 n|

end

end A052964.P9598557493305636987

namespace A052964

/-- `abs(A084179(n+1)+A084179(n))` -/
def P9598557493305636987.Spec : Prop :=
  ∀ n, P9598557493305636987.a n = A052964 n

end A052964

/-! ## A052964.P9127170446810459180

`A000079(n)-(A104005(n+1)+A104005(n))`
-/

namespace A052964.P9127170446810459180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A104005 (n + 1) + A104005 n)

end

end A052964.P9127170446810459180

namespace A052964

/-- `A000079(n)-(A104005(n+1)+A104005(n))` -/
def P9127170446810459180.Spec : Prop :=
  ∀ n, P9127170446810459180.a n = A052964 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9127170446810459180.correct : P9127170446810459180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052964] [A052964.P9127170446810459180.a, A052964.P14206406884658941454.a] [A000079, A000079.P10855139691139572931.a, A104005, A104005.P7434025919295921521.a]

end A052964

/-! ## A052964.P11262776060255382544

`Δ[Δ[a(n-1)+3*a(n-2)-2*a(n-3)]]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A052964.P11262776060255382544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f2 =>
  f2 (n - 1) + 3 * f2 (n - 2) - 2 * f2 (n - 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052964.P11262776060255382544

namespace A052964

/-- `Δ[Δ[a(n-1)+3*a(n-2)-2*a(n-3)]]` -/
def P11262776060255382544.Spec : Prop :=
  ∀ n, P11262776060255382544.a n = A052964 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11262776060255382544.correct : P11262776060255382544.Spec := by
  sequence_tactic Tactics.keepers_merged [A052964] [A052964.P11262776060255382544.f2, A052964.P11262776060255382544.f1, A052964.P11262776060255382544.a, A052964.P14206406884658941454.a] []

end A052964

/-! ## A052964.P17815830016746927880

`Δ[Δ[A099163(n)]]`
-/

namespace A052964.P17815830016746927880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099163 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052964.P17815830016746927880

namespace A052964

/-- `Δ[Δ[A099163(n)]]` -/
def P17815830016746927880.Spec : Prop :=
  ∀ n, P17815830016746927880.a n = A052964 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17815830016746927880.correct : P17815830016746927880.Spec := by
  sequence_tactic Tactics.common_recurrence [A052964] [A052964.P17815830016746927880.f2, A052964.P17815830016746927880.f1, A052964.P17815830016746927880.a, A052964.P14206406884658941454.a] [A099163, A099163.P12788205028826353157.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 2], common := [1, -1, -3, 2], part := [1, -1, -3, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 0, -2], [1, -1, -3, 2], [1], 0, 0, []], [[1, 0, -2], [1, -1, -3, 2], [1], 1, 0, []], [[1, 0, -2], [1, -1, -3, 2], [1], 2, 0, []]]}

end A052964

/-! ## A052964.P8945000349453304403

`abs(A084178(n+1))`
-/

namespace A052964.P8945000349453304403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084178 (n + 1)|

end

end A052964.P8945000349453304403

namespace A052964

/-- `abs(A084178(n+1))` -/
def P8945000349453304403.Spec : Prop :=
  ∀ n, P8945000349453304403.a n = A052964 n

end A052964

/-! ## A052964.P17022216485980052330

`A033999(n)*A084178(n+1)`
-/

namespace A052964.P17022216485980052330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A084178 (n + 1)

end

end A052964.P17022216485980052330

namespace A052964

/-- `A033999(n)*A084178(n+1)` -/
def P17022216485980052330.Spec : Prop :=
  ∀ n, P17022216485980052330.a n = A052964 n

end A052964

/-! ## A052964.P10690847994576927808

`A084178(n+1)/A033999(n+2)`
-/

namespace A052964.P10690847994576927808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084178 (n + 1) : ℚ) / (A033999 (n + 2) : ℚ)

end

end A052964.P10690847994576927808

namespace A052964

/-- `A084178(n+1)/A033999(n+2)` -/
def P10690847994576927808.Spec : Prop :=
  ∀ n, P10690847994576927808.a n = (A052964 n : ℚ)

end A052964

/-! ## A052964.P8635523580179176760

`∑{#}[n, (-1)^(n-#)*C(n, #)*A099159(#)]`
-/

namespace A052964.P8635523580179176760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A099159 k : ℚ)

end

end A052964.P8635523580179176760

namespace A052964

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A099159(#)]` -/
def P8635523580179176760.Spec : Prop :=
  ∀ n, P8635523580179176760.a n = (A052964 n : ℚ)

end A052964

/-! ## A052964.P8839024111286787585

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A098703(#)]`
-/

namespace A052964.P8839024111286787585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A098703 k : ℚ)

end

end A052964.P8839024111286787585

namespace A052964

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A098703(#)]` -/
def P8839024111286787585.Spec : Prop :=
  ∀ n, P8839024111286787585.a n = (A052964 n : ℚ)

end A052964

/-! ## A052964.P8830673567417285655

`A101501(n+1)/2^n`
-/

namespace A052964.P8830673567417285655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101501 (n + 1) : ℚ) / (2 ^ n : ℚ)

end

end A052964.P8830673567417285655

namespace A052964

/-- `A101501(n+1)/2^n` -/
def P8830673567417285655.Spec : Prop :=
  ∀ n, P8830673567417285655.a n = (A052964 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P8830673567417285655.correct : P8830673567417285655.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A052964] [A052964.P8830673567417285655.a, A052964.P14206406884658941454.a] [A101501, A101501.P4796860947762391432.a]

end A052964

/-! ## A052964.P4377447679144401320

`A101502(n+2)/2^(n+2)`
-/

namespace A052964.P4377447679144401320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101502 (n + 2) : ℚ) / (2 ^ (n + 2) : ℚ)

end

end A052964.P4377447679144401320

namespace A052964

/-- `A101502(n+2)/2^(n+2)` -/
def P4377447679144401320.Spec : Prop :=
  ∀ n, P4377447679144401320.a n = (A052964 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4377447679144401320.correct : P4377447679144401320.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A052964] [A052964.P4377447679144401320.a, A052964.P14206406884658941454.a] [A101502, A101502.P8897392815076853214.a]

end A052964

/-!
# A052965: Expansion of (1-x)/(1-3x-4x^2+4x^3).

The programs for A052965, the canonical program `A052965.P17464878965640107859` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052965 has offset 0).

The definition of A052965 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x-4x^2+4x^3))` (program `A052965.P17464878965640107859`, by `A052965.P17464878965640107859.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052965.P17464878965640107859

`ogf((1-x)/(1-3x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052965

/-- `ogf((1-x)/(1-3x-4x^2+4x^3))` -/
def P17464878965640107859.Spec : Prop :=
  ∀ n, P17464878965640107859.a n = A052965 n

theorem P17464878965640107859.correct : P17464878965640107859.Spec := by
  intro n
  simp only [A052965]

end A052965

/-! ## A052965.P14360055640333076421

`or(A001221(3*7^n), A204090(n))`
-/

namespace A052965.P14360055640333076421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (3 * 7 ^ n)) (A204090 n)

end

end A052965.P14360055640333076421

namespace A052965

/-- `or(A001221(3*7^n), A204090(n))` -/
def P14360055640333076421.Spec : Prop :=
  ∀ n, P14360055640333076421.a n = A052965 n

end A052965

/-!
# A052966: Expansion of (1-x)/(1-x-4x^2+2x^3).

The programs for A052966, the canonical program `A052966.P10958399189447455638` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052966 has offset 0).

The definition of A052966 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-4x^2+2x^3))` (program `A052966.P10958399189447455638`, by `A052966.P10958399189447455638.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052966.P10958399189447455638

`ogf((1-x)/(1-x-4x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052966

/-- `ogf((1-x)/(1-x-4x^2+2x^3))` -/
def P10958399189447455638.Spec : Prop :=
  ∀ n, P10958399189447455638.a n = A052966 n

theorem P10958399189447455638.correct : P10958399189447455638.Spec := by
  intro n
  simp only [A052966]

end A052966

/-! ## A052966.P15286722814071747166

`a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A052966.P15286722814071747166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 2 * a (n - 3)

end

end A052966.P15286722814071747166

namespace A052966

/-- `a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P15286722814071747166.Spec : Prop :=
  ∀ n, P15286722814071747166.a n = A052966 n

/-- Found by the tactic `generating_function`. -/
theorem P15286722814071747166.correct : P15286722814071747166.Spec := by
  sequence_tactic Tactics.generating_function [A052966] [A052966.P15286722814071747166.a, A052966.P10958399189447455638.a] [] {numerator := [1, -1], denominator := [1, -1, -4, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052966

/-! ## A052966.P1018117034272525149

`A384604(n)-a(n-1)` with `a(0)=1`
-/

namespace A052966.P1018117034272525149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A384604 n - a (n - 1)

end

end A052966.P1018117034272525149

namespace A052966

/-- `A384604(n)-a(n-1)` -/
def P1018117034272525149.Spec : Prop :=
  ∀ n, P1018117034272525149.a n = A052966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1018117034272525149.correct : P1018117034272525149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052966] [A052966.P1018117034272525149.a, A052966.P10958399189447455638.a] [A384604, A384604.P880113992115688430.a]

end A052966

/-! ## A052966.P1024632141223092210

`∑[A033999(n)*A384604(n)]*A033999(n)`
-/

namespace A052966.P1024632141223092210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A384604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A052966.P1024632141223092210

namespace A052966

/-- `∑[A033999(n)*A384604(n)]*A033999(n)` -/
def P1024632141223092210.Spec : Prop :=
  ∀ n, P1024632141223092210.a n = A052966 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1024632141223092210.correct : P1024632141223092210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052966] [A052966.P1024632141223092210.f1, A052966.P1024632141223092210.a, A052966.P10958399189447455638.a] [A033999, A033999.P17703899380244199787.a, A384604, A384604.P880113992115688430.a]

end A052966

/-!
# A052967: Expansion of (1 - x)/(1 - 2*x - x^2 + x^4).

The programs for A052967, the canonical program `A052967.P3400756871470396732` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052967 has offset 0).

The definition of A052967 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-x^2+x^4))` (program `A052967.P3400756871470396732`, by `A052967.P3400756871470396732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052967.P3400756871470396732

`ogf((1-x)/(1-2x-x^2+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052967

/-- `ogf((1-x)/(1-2x-x^2+x^4))` -/
def P3400756871470396732.Spec : Prop :=
  ∀ n, P3400756871470396732.a n = A052967 n

theorem P3400756871470396732.correct : P3400756871470396732.Spec := by
  intro n
  simp only [A052967]

end A052967

/-! ## A052967.P6731511731056990647

`A360335(∑[n+2]-1)`
-/

namespace A052967.P6731511731056990647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360335 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A052967.P6731511731056990647

namespace A052967

/-- `A360335(∑[n+2]-1)` -/
def P6731511731056990647.Spec : Prop :=
  ∀ n, P6731511731056990647.a n = A052967 n

end A052967

/-! ## A052967.P4541274351325869432

`A231149(A107381(n))`
-/

namespace A052967.P4541274351325869432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231149 (A107381 n).toNat

end

end A052967.P4541274351325869432

namespace A052967

/-- `A231149(A107381(n))` -/
def P4541274351325869432.Spec : Prop :=
  ∀ n, P4541274351325869432.a n = A052967 n

end A052967

/-! ## A052967.P13736913628038296288

`A054846(A196926(n+1))`
-/

namespace A052967.P13736913628038296288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A196926 (n + 1)).toNat

end

end A052967.P13736913628038296288

namespace A052967

/-- `A054846(A196926(n+1))` -/
def P13736913628038296288.Spec : Prop :=
  ∀ n, P13736913628038296288.a n = A052967 n

end A052967

/-!
# A052968: a(n) = 1 + 2^(n-1) + n for n > 0, a(0) = 2.

The programs for A052968, the canonical program `A052968.P6058392039038920284` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052968 has offset 0).

The definition of A052968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A052968.P6058392039038920284

`ogf((2-5x+3x^2-x^3)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052968

/-- `ogf((2-5x+3x^2-x^3)/(1-4x+5x^2-2x^3))` -/
def P6058392039038920284.Spec : Prop :=
  ∀ n, P6058392039038920284.a n = A052968 n

theorem P6058392039038920284.correct : P6058392039038920284.Spec := by
  intro n
  simp only [A052968]

end A052968

/-! ## A052968.P13316467827781781940

`ceil(∑[1+2^(n-2)])`
-/

namespace A052968.P13316467827781781940
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A052968.P13316467827781781940

namespace A052968

/-- `ceil(∑[1+2^(n-2)])` -/
def P13316467827781781940.Spec : Prop :=
  ∀ n, P13316467827781781940.a n = A052968 n

end A052968

/-! ## A052968.P786775016650778359

`2^row(C(n, 2))+n+1`
-/

namespace A052968.P786775016650778359
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow (Nat.choose n 2) + (n + 1)

end

end A052968.P786775016650778359

namespace A052968

/-- `2^row(C(n, 2))+n+1` -/
def P786775016650778359.Spec : Prop :=
  ∀ n, (P786775016650778359.a n : ℤ) = A052968 n

end A052968

/-! ## A052968.P1567122071405798545

`∑[ogf((2-5x+3x^2-x^3)/(1-3x+2x^2))]`
-/

namespace A052968.P1567122071405798545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5, 3, -1] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052968.P1567122071405798545

namespace A052968

/-- `∑[ogf((2-5x+3x^2-x^3)/(1-3x+2x^2))]` -/
def P1567122071405798545.Spec : Prop :=
  ∀ n, P1567122071405798545.a n = A052968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1567122071405798545.correct : P1567122071405798545.Spec := by
  sequence_tactic Tactics.common_recurrence [A052968] [A052968.P1567122071405798545.f1, A052968.P1567122071405798545.a, A052968.P6058392039038920284.a] [] {expansion := "canonical", numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], common := [1, -4, 5, -2], part := [1, -3, 2], cofactor := [1], base := 4, partial_sum := 1, terms := [[[2, -5, 3, -1], [1, -3, 2], [1], 0, 0, []]]}

end A052968

/-! ## A052968.P16799056370376468628

`ceil(2^(n-1))-xor(n, -1)`
-/

namespace A052968.P16799056370376468628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - Int.xor (n : ℤ) (-1)

end

end A052968.P16799056370376468628

namespace A052968

/-- `ceil(2^(n-1))-xor(n, -1)` -/
def P16799056370376468628.Spec : Prop :=
  ∀ n, P16799056370376468628.a n = A052968 n

end A052968

/-! ## A052968.P17364538845140744823

`∑[2*a(n-1)-1]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052968.P17364538845140744823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052968.P17364538845140744823

namespace A052968

/-- `∑[2*a(n-1)-1]` -/
def P17364538845140744823.Spec : Prop :=
  ∀ n, P17364538845140744823.a n = A052968 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17364538845140744823.correct : P17364538845140744823.Spec := by
  sequence_tactic Tactics.keepers_merged [A052968] [A052968.P17364538845140744823.f1, A052968.P17364538845140744823.a, A052968.P6058392039038920284.a] []

end A052968

/-! ## A052968.P17127843951752903457

`1+2*a(n-1)-n` with `a(0)=2, a(1)=3`
-/

namespace A052968.P17127843951752903457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  1 + (2 * a (n - 1) - (n : ℤ))

end

end A052968.P17127843951752903457

namespace A052968

/-- `1+2*a(n-1)-n` -/
def P17127843951752903457.Spec : Prop :=
  ∀ n, P17127843951752903457.a n = A052968 n

/-- Found by the tactic `generating_function`. -/
theorem P17127843951752903457.correct : P17127843951752903457.Spec := by
  sequence_tactic Tactics.generating_function [A052968] [A052968.P17127843951752903457.a, A052968.P6058392039038920284.a] [] {numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052968

/-! ## A052968.P8084496139104839828

`1-(n-2*a(n-1))` with `a(0)=2, a(1)=3`
-/

namespace A052968.P8084496139104839828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  1 - ((n : ℤ) - 2 * a (n - 1))

end

end A052968.P8084496139104839828

namespace A052968

/-- `1-(n-2*a(n-1))` -/
def P8084496139104839828.Spec : Prop :=
  ∀ n, P8084496139104839828.a n = A052968 n

/-- Found by the tactic `generating_function`. -/
theorem P8084496139104839828.correct : P8084496139104839828.Spec := by
  sequence_tactic Tactics.generating_function [A052968] [A052968.P8084496139104839828.a, A052968.P6058392039038920284.a] [] {numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052968

/-! ## A052968.P6896892578377468117

`round(2^(n-1))+C(n+1, n)`
-/

namespace A052968.P6896892578377468117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) + (Nat.choose (n + 1) n : ℤ)

end

end A052968.P6896892578377468117

namespace A052968

/-- `round(2^(n-1))+C(n+1, n)` -/
def P6896892578377468117.Spec : Prop :=
  ∀ n, P6896892578377468117.a n = A052968 n

end A052968

/-! ## A052968.P3204542631745139626

`2^((n-1)%(n+1))+n+1`
-/

namespace A052968.P3204542631745139626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) : ℤ) + (n + 1 : ℚ)

end

end A052968.P3204542631745139626

namespace A052968

/-- `2^((n-1)%(n+1))+n+1` -/
def P3204542631745139626.Spec : Prop :=
  ∀ n, P3204542631745139626.a n = (A052968 n : ℚ)

end A052968

/-! ## A052968.P9132009229872074514

`ceil(atan(n+1))^(n-1)+n+1`
-/

namespace A052968.P9132009229872074514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈Real.arctan (n + 1 : ℝ)⌉ : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n + 1 : ℚ)

end

end A052968.P9132009229872074514

namespace A052968

/-- `ceil(atan(n+1))^(n-1)+n+1` -/
def P9132009229872074514.Spec : Prop :=
  ∀ n, P9132009229872074514.a n = (A052968 n : ℚ)

end A052968

/-! ## A052968.P5833884251689151909

`round(gcd(2, 2*n)^(n-1)+n+1)`
-/

namespace A052968.P5833884251689151909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.gcd 2 (2 * n) : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n + 1 : ℚ))

end

end A052968.P5833884251689151909

namespace A052968

/-- `round(gcd(2, 2*n)^(n-1)+n+1)` -/
def P5833884251689151909.Spec : Prop :=
  ∀ n, P5833884251689151909.a n = A052968 n

end A052968

/-! ## A052968.P14376259029098078082

`∑[a(n-1)+a(n-1)-1]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052968.P14376259029098078082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052968.P14376259029098078082

namespace A052968

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P14376259029098078082.Spec : Prop :=
  ∀ n, P14376259029098078082.a n = A052968 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14376259029098078082.correct : P14376259029098078082.Spec := by
  sequence_tactic Tactics.keepers_merged [A052968] [A052968.P14376259029098078082.f1, A052968.P14376259029098078082.a, A052968.P6058392039038920284.a] []

end A052968

/-! ## A052968.P3377384931852991727

`∑[a(n-1)-(1-a(n-1))]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A052968.P3377384931852991727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052968.P3377384931852991727

namespace A052968

/-- `∑[a(n-1)-(1-a(n-1))]` -/
def P3377384931852991727.Spec : Prop :=
  ∀ n, P3377384931852991727.a n = A052968 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3377384931852991727.correct : P3377384931852991727.Spec := by
  sequence_tactic Tactics.keepers_merged [A052968] [A052968.P3377384931852991727.f1, A052968.P3377384931852991727.a, A052968.P6058392039038920284.a] []

end A052968

/-! ## A052968.P10092447013507179191

`a(n-1)+a(n-1)+1-n` with `a(0)=2, a(1)=3`
-/

namespace A052968.P10092447013507179191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + (a (n - 1) + (1 - (n : ℤ)))

end

end A052968.P10092447013507179191

namespace A052968

/-- `a(n-1)+a(n-1)+1-n` -/
def P10092447013507179191.Spec : Prop :=
  ∀ n, P10092447013507179191.a n = A052968 n

/-- Found by the tactic `generating_function`. -/
theorem P10092447013507179191.correct : P10092447013507179191.Spec := by
  sequence_tactic Tactics.generating_function [A052968] [A052968.P10092447013507179191.a, A052968.P6058392039038920284.a] [] {numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052968

/-! ## A052968.P9061295670291213250

`1-(n-a(n-1)-a(n-1))` with `a(0)=2, a(1)=3`
-/

namespace A052968.P9061295670291213250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  1 - ((n : ℤ) - a (n - 1) - a (n - 1))

end

end A052968.P9061295670291213250

namespace A052968

/-- `1-(n-a(n-1)-a(n-1))` -/
def P9061295670291213250.Spec : Prop :=
  ∀ n, P9061295670291213250.a n = A052968 n

/-- Found by the tactic `generating_function`. -/
theorem P9061295670291213250.correct : P9061295670291213250.Spec := by
  sequence_tactic Tactics.generating_function [A052968] [A052968.P9061295670291213250.a, A052968.P6058392039038920284.a] [] {numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052968

/-! ## A052968.P17955104726493094631

`n+2+∑{#}[n-2, 2^(n-(#+2))]`
-/

namespace A052968.P17955104726493094631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (k + 2 : ℤ) : ℤ)

end

end A052968.P17955104726493094631

namespace A052968

/-- `n+2+∑{#}[n-2, 2^(n-(#+2))]` -/
def P17955104726493094631.Spec : Prop :=
  ∀ n, P17955104726493094631.a n = (A052968 n : ℚ)

end A052968

/-! ## A052968.P11012259357749997115

`A288382(n+2)`
-/

namespace A052968.P11012259357749997115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288382 (n + 2)

end

end A052968.P11012259357749997115

namespace A052968

/-- `A288382(n+2)` -/
def P11012259357749997115.Spec : Prop :=
  ∀ n, P11012259357749997115.a n = A052968 n

end A052968

/-! ## A052968.P7260512288905331968

`∑[A034008(n)+1]`
-/

namespace A052968.P7260512288905331968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052968.P7260512288905331968

namespace A052968

/-- `∑[A034008(n)+1]` -/
def P7260512288905331968.Spec : Prop :=
  ∀ n, P7260512288905331968.a n = A052968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7260512288905331968.correct : P7260512288905331968.Spec := by
  sequence_tactic Tactics.common_recurrence [A052968] [A052968.P7260512288905331968.f1, A052968.P7260512288905331968.a, A052968.P6058392039038920284.a] [A034008, A034008.P3865077651518371232.a] {expansion := "canonical", numerator := [2, -5, 3, -1], denominator := [1, -4, 5, -2], common := [1, -4, 5, -2], part := [1, -3, 2], cofactor := [1], base := 4, partial_sum := 1, terms := [[[1, -2, 1], [1, -2], [1, -1], 0, 0, []]]}

end A052968

/-! ## A052968.P10675125947897296821

`1+A288133(n+1)`
-/

namespace A052968.P10675125947897296821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A288133 (n + 1)

end

end A052968.P10675125947897296821

namespace A052968

/-- `1+A288133(n+1)` -/
def P10675125947897296821.Spec : Prop :=
  ∀ n, P10675125947897296821.a n = A052968 n

end A052968

/-!
# A052969: Expansion of (1-x)/(1-x-2x^2+x^4).

The programs for A052969, the canonical program `A052969.P2547838843813682943` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052969 has offset 0).

The definition of A052969 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-2x^2+x^4))` (program `A052969.P2547838843813682943`, by `A052969.P2547838843813682943.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052969.P2547838843813682943

`ogf((1-x)/(1-x-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052969

/-- `ogf((1-x)/(1-x-2x^2+x^4))` -/
def P2547838843813682943.Spec : Prop :=
  ∀ n, P2547838843813682943.a n = A052969 n

theorem P2547838843813682943.correct : P2547838843813682943.Spec := by
  intro n
  simp only [A052969]

end A052969

/-! ## A052969.P6742478017458927584

`2*a(n-2)+a(n-1)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A052969.P6742478017458927584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2] fun n a =>
  2 * a (n - 2) + (a (n - 1) - a (n - 4))

end

end A052969.P6742478017458927584

namespace A052969

/-- `2*a(n-2)+a(n-1)-a(n-4)` -/
def P6742478017458927584.Spec : Prop :=
  ∀ n, P6742478017458927584.a n = A052969 n

/-- Found by the tactic `generating_function`. -/
theorem P6742478017458927584.correct : P6742478017458927584.Spec := by
  sequence_tactic Tactics.generating_function [A052969] [A052969.P6742478017458927584.a, A052969.P2547838843813682943.a] [] {numerator := [1, -1], denominator := [1, -1, -2, 0, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 4], features := []}

end A052969

/-! ## A052969.P5625225184055163005

`a(n-1)+a(n-2)+a(n-2)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A052969.P5625225184055163005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 2) - a (n - 4)))

end

end A052969.P5625225184055163005

namespace A052969

/-- `a(n-1)+a(n-2)+a(n-2)-a(n-4)` -/
def P5625225184055163005.Spec : Prop :=
  ∀ n, P5625225184055163005.a n = A052969 n

/-- Found by the tactic `generating_function`. -/
theorem P5625225184055163005.correct : P5625225184055163005.Spec := by
  sequence_tactic Tactics.generating_function [A052969] [A052969.P5625225184055163005.a, A052969.P2547838843813682943.a] [] {numerator := [1, -1], denominator := [1, -1, -2, 0, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 4], features := []}

end A052969

/-! ## A052969.P3864956931450859402

`a(n-1)-(a(n-4)-a(n-2)-a(n-2))` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A052969.P3864956931450859402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 2) - a (n - 2))

end

end A052969.P3864956931450859402

namespace A052969

/-- `a(n-1)-(a(n-4)-a(n-2)-a(n-2))` -/
def P3864956931450859402.Spec : Prop :=
  ∀ n, P3864956931450859402.a n = A052969 n

/-- Found by the tactic `generating_function`. -/
theorem P3864956931450859402.correct : P3864956931450859402.Spec := by
  sequence_tactic Tactics.generating_function [A052969] [A052969.P3864956931450859402.a, A052969.P2547838843813682943.a] [] {numerator := [1, -1], denominator := [1, -1, -2, 0, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 4], features := []}

end A052969

/-! ## A052969.P12021788379357459050

`A122789(2*(n+1))`
-/

namespace A052969.P12021788379357459050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122789 (2 * (n + 1))

end

end A052969.P12021788379357459050

namespace A052969

/-- `A122789(2*(n+1))` -/
def P12021788379357459050.Spec : Prop :=
  ∀ n, P12021788379357459050.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12021788379357459050.correct : P12021788379357459050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P12021788379357459050.a, A052969.P2547838843813682943.a] [A122789, A122789.P13175499221104242808.a]

end A052969

/-! ## A052969.P8577215398280073466

`A052535(n)-a(n-1)` with `a(0)=1`
-/

namespace A052969.P8577215398280073466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052535 n - a (n - 1)

end

end A052969.P8577215398280073466

namespace A052969

/-- `A052535(n)-a(n-1)` -/
def P8577215398280073466.Spec : Prop :=
  ∀ n, P8577215398280073466.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8577215398280073466.correct : P8577215398280073466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P8577215398280073466.a, A052969.P2547838843813682943.a] [A052535, A052535.P13167928089564966110.a]

end A052969

/-! ## A052969.P3160424472405871710

`A003269(2*n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052969.P3160424472405871710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003269 (2 * n + 1) - a (n - 1)

end

end A052969.P3160424472405871710

namespace A052969

/-- `A003269(2*n+1)-a(n-1)` -/
def P3160424472405871710.Spec : Prop :=
  ∀ n, P3160424472405871710.a n = A052969 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3160424472405871710.correct : P3160424472405871710.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052969] [A052969.P3160424472405871710.a, A052969.P2547838843813682943.a] [A003269, A003269.P4495864576817426483.a]

end A052969

/-! ## A052969.P3791374396414926597

`A017898(2*n+1)+A017898(2*n)`
-/

namespace A052969.P3791374396414926597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (2 * n + 1) + A017898 (2 * n)

end

end A052969.P3791374396414926597

namespace A052969

/-- `A017898(2*n+1)+A017898(2*n)` -/
def P3791374396414926597.Spec : Prop :=
  ∀ n, P3791374396414926597.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3791374396414926597.correct : P3791374396414926597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P3791374396414926597.a, A052969.P2547838843813682943.a] [A017898, A017898.P10310695555956368774.a]

end A052969

/-! ## A052969.P12009317152599150270

`Δ[A003269(2*n)]`
-/

namespace A052969.P12009317152599150270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P12009317152599150270

namespace A052969

/-- `Δ[A003269(2*n)]` -/
def P12009317152599150270.Spec : Prop :=
  ∀ n, P12009317152599150270.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12009317152599150270.correct : P12009317152599150270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P12009317152599150270.f1, A052969.P12009317152599150270.a, A052969.P2547838843813682943.a] [A003269, A003269.P4495864576817426483.a]

end A052969

/-! ## A052969.P4063566669609691161

`Δ[A099561(2*(n+1))]`
-/

namespace A052969.P4063566669609691161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099561 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P4063566669609691161

namespace A052969

/-- `Δ[A099561(2*(n+1))]` -/
def P4063566669609691161.Spec : Prop :=
  ∀ n, P4063566669609691161.a n = A052969 n

end A052969

/-! ## A052969.P1096547294849183609

`Δ[A017898(2*n+3)]`
-/

namespace A052969.P1096547294849183609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P1096547294849183609

namespace A052969

/-- `Δ[A017898(2*n+3)]` -/
def P1096547294849183609.Spec : Prop :=
  ∀ n, P1096547294849183609.a n = A052969 n

end A052969

/-! ## A052969.P4647124774430018089

`A158943(n+1)-A003269(2*n)`
-/

namespace A052969.P4647124774430018089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158943 (n + 1) - A003269 (2 * n)

end

end A052969.P4647124774430018089

namespace A052969

/-- `A158943(n+1)-A003269(2*n)` -/
def P4647124774430018089.Spec : Prop :=
  ∀ n, P4647124774430018089.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4647124774430018089.correct : P4647124774430018089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P4647124774430018089.a, A052969.P2547838843813682943.a] [A003269, A003269.P4495864576817426483.a, A158943, A158943.P4260058986364418947.a]

end A052969

/-! ## A052969.P11300617496509411723

`A003269(2*(n+1))-A003269(2*n)`
-/

namespace A052969.P11300617496509411723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (2 * (n + 1)) - A003269 (2 * n)

end

end A052969.P11300617496509411723

namespace A052969

/-- `A003269(2*(n+1))-A003269(2*n)` -/
def P11300617496509411723.Spec : Prop :=
  ∀ n, P11300617496509411723.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11300617496509411723.correct : P11300617496509411723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P11300617496509411723.a, A052969.P2547838843813682943.a] [A003269, A003269.P4495864576817426483.a]

end A052969

/-! ## A052969.P1096612548822120283

`A193146(2*n)-2*A003269(2*n)`
-/

namespace A052969.P1096612548822120283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193146 (2 * n) - 2 * A003269 (2 * n)

end

end A052969.P1096612548822120283

namespace A052969

/-- `A193146(2*n)-2*A003269(2*n)` -/
def P1096612548822120283.Spec : Prop :=
  ∀ n, P1096612548822120283.a n = A052969 n

end A052969

/-! ## A052969.P11308011859288697687

`Δ[Δ[A103632(2*n)]]`
-/

namespace A052969.P11308011859288697687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103632 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P11308011859288697687

namespace A052969

/-- `Δ[Δ[A103632(2*n)]]` -/
def P11308011859288697687.Spec : Prop :=
  ∀ n, P11308011859288697687.a n = A052969 n

end A052969

/-! ## A052969.P11270168749766816560

`Δ[Δ[A079974(2*n+1)]]`
-/

namespace A052969.P11270168749766816560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079974 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P11270168749766816560

namespace A052969

/-- `Δ[Δ[A079974(2*n+1)]]` -/
def P11270168749766816560.Spec : Prop :=
  ∀ n, P11270168749766816560.a n = A052969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11270168749766816560.correct : P11270168749766816560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052969] [A052969.P11270168749766816560.f2, A052969.P11270168749766816560.f1, A052969.P11270168749766816560.a, A052969.P2547838843813682943.a] [A079974, A079974.P10582196304377272659.a]

end A052969

/-! ## A052969.P8157365156684287316

`A052535(n+1)+A158943(n+1)-A158943(n+2)`
-/

namespace A052969.P8157365156684287316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052535 (n + 1) + (A158943 (n + 1) - A158943 (n + 2))

end

end A052969.P8157365156684287316

namespace A052969

/-- `A052535(n+1)+A158943(n+1)-A158943(n+2)` -/
def P8157365156684287316.Spec : Prop :=
  ∀ n, P8157365156684287316.a n = A052969 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8157365156684287316.correct : P8157365156684287316.Spec := by
  sequence_tactic Tactics.common_recurrence [A052969] [A052969.P8157365156684287316.a, A052969.P2547838843813682943.a] [A052535, A052535.P13167928089564966110.a, A158943, A158943.P4260058986364418947.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -2, 0, 1], common := [1, -1, -2, 0, 1], part := [1, -1, -2, 0, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, 0, -1], [1, -1, -2, 0, 1], [1], 1, 0, []], [[0, 0, 0, 0], [1, -1, -2, 0, 1], [1], 1, 1, [4, 1, 2, 4]], [[0, 0, 0, 0], [1, -1, -2, 0, 1], [1], 2, 1, [4, 1, 2, 4]]]}

end A052969

/-! ## A052969.P393465994157521947

`∑[A108742(n+1)-Δ[A108742(n+1)]]`
-/

namespace A052969.P393465994157521947
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108742 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108742 (n + 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052969.P393465994157521947

namespace A052969

/-- `∑[A108742(n+1)-Δ[A108742(n+1)]]` -/
def P393465994157521947.Spec : Prop :=
  ∀ n, P393465994157521947.a n = A052969 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P393465994157521947.correct : P393465994157521947.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052969] [A052969.P393465994157521947.f2, A052969.P393465994157521947.f1, A052969.P393465994157521947.a, A052969.P2547838843813682943.a] [A108742, A108742.P1754464594956044007.a]

end A052969

/-! ## A052969.P18154054172791423229

`Δ[Δ[A193146(2*n+1)-A193146(2*n)]]`
-/

namespace A052969.P18154054172791423229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193146 (2 * n + 1) - A193146 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052969.P18154054172791423229

namespace A052969

/-- `Δ[Δ[A193146(2*n+1)-A193146(2*n)]]` -/
def P18154054172791423229.Spec : Prop :=
  ∀ n, P18154054172791423229.a n = A052969 n

end A052969

/-!
# A052970: Expansion of (1-2*x)/(1-2*x-2*x^2+2*x^3).

The programs for A052970, the canonical program `A052970.P13105531191904458488` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052970 has offset 0).

The definition of A052970 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-2x-2x^2+2x^3))` (program `A052970.P13105531191904458488`, by `A052970.P13105531191904458488.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052970.P13105531191904458488

`ogf((1-2x)/(1-2x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052970

/-- `ogf((1-2x)/(1-2x-2x^2+2x^3))` -/
def P13105531191904458488.Spec : Prop :=
  ∀ n, P13105531191904458488.a n = A052970 n

theorem P13105531191904458488.correct : P13105531191904458488.Spec := by
  intro n
  simp only [A052970]

end A052970

/-! ## A052970.P16757738914275794618

`2*(a(n-1)+a(n-2)-a(n-3))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A052970.P16757738914275794618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  2 * (a (n - 1) + (a (n - 2) - a (n - 3)))

end

end A052970.P16757738914275794618

namespace A052970

/-- `2*(a(n-1)+a(n-2)-a(n-3))` -/
def P16757738914275794618.Spec : Prop :=
  ∀ n, P16757738914275794618.a n = A052970 n

/-- Found by the tactic `generating_function`. -/
theorem P16757738914275794618.correct : P16757738914275794618.Spec := by
  sequence_tactic Tactics.generating_function [A052970] [A052970.P16757738914275794618.a, A052970.P13105531191904458488.a] [] {numerator := [1, -2], denominator := [1, -2, -2, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052970

/-! ## A052970.P5406105823271698914

`A052987(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A052970.P5406105823271698914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052987 (n - 1) - a (n - 1)

end

end A052970.P5406105823271698914

namespace A052970

/-- `A052987(n-1)-a(n-1)` -/
def P5406105823271698914.Spec : Prop :=
  ∀ n, P5406105823271698914.a n = A052970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5406105823271698914.correct : P5406105823271698914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052970] [A052970.P5406105823271698914.a, A052970.P13105531191904458488.a] [A052987, A052987.P16919848120846126087.a]

end A052970

/-! ## A052970.P7398793145345427632

`Δ[A123108(n+1)+A110158(n+1)]`
-/

namespace A052970.P7398793145345427632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (n + 1) + A110158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052970.P7398793145345427632

namespace A052970

/-- `Δ[A123108(n+1)+A110158(n+1)]` -/
def P7398793145345427632.Spec : Prop :=
  ∀ n, P7398793145345427632.a n = A052970 n

end A052970

/-! ## A052970.P16203304898916506609

`A077937(n)+1-A106666(n)`
-/

namespace A052970.P16203304898916506609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077937 n + (1 - A106666 n)

end

end A052970.P16203304898916506609

namespace A052970

/-- `A077937(n)+1-A106666(n)` -/
def P16203304898916506609.Spec : Prop :=
  ∀ n, P16203304898916506609.a n = A052970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16203304898916506609.correct : P16203304898916506609.Spec := by
  sequence_tactic Tactics.common_recurrence [A052970] [A052970.P16203304898916506609.a, A052970.P13105531191904458488.a] [A077937, A077937.P12820542227121590552.a, A106666, A106666.P3373560540624991386.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -2, -2, 2], common := [1, -5, 4, 12, -16, -4, 12, -4], part := [1, -5, 4, 12, -16, -4, 12, -4], cofactor := [1, -3, 0, 4, -2], base := 7, partial_sum := 0, terms := [[[1], [1, -2, -2, 2], [1, -3, 0, 4, -2], 0, 0, []], [[1, 0, -4, 2], [1, -3, 0, 4, -2], [1, -2, -2, 2], 0, 0, []]]}

end A052970

/-! ## A052970.P11470585731029469510

`2*A052528(n)-A077937(n)`
-/

namespace A052970.P11470585731029469510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052528 n - A077937 n

end

end A052970.P11470585731029469510

namespace A052970

/-- `2*A052528(n)-A077937(n)` -/
def P11470585731029469510.Spec : Prop :=
  ∀ n, P11470585731029469510.a n = A052970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11470585731029469510.correct : P11470585731029469510.Spec := by
  sequence_tactic Tactics.common_recurrence [A052970] [A052970.P11470585731029469510.a, A052970.P13105531191904458488.a] [A052528, A052528.P2802211436380254542.a, A077937, A077937.P12820542227121590552.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -2, -2, 2], common := [1, -2, -2, 2], part := [1, -2, -2, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -1], [1, -2, -2, 2], [1], 0, 0, []], [[1], [1, -2, -2, 2], [1], 0, 0, []]]}

end A052970

/-! ## A052970.P3834055544064191068

`abs(A077981(n))+1-A106666(n)`
-/

namespace A052970.P3834055544064191068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A077981 n| + (1 - A106666 n)

end

end A052970.P3834055544064191068

namespace A052970

/-- `abs(A077981(n))+1-A106666(n)` -/
def P3834055544064191068.Spec : Prop :=
  ∀ n, P3834055544064191068.a n = A052970 n

end A052970

/-! ## A052970.P9899869635297998623

`∑[A052528(n)]+1-A106666(n)`
-/

namespace A052970.P9899869635297998623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A106666 n)

end

end A052970.P9899869635297998623

namespace A052970

/-- `∑[A052528(n)]+1-A106666(n)` -/
def P9899869635297998623.Spec : Prop :=
  ∀ n, P9899869635297998623.a n = A052970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9899869635297998623.correct : P9899869635297998623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052970] [A052970.P9899869635297998623.f1, A052970.P9899869635297998623.a, A052970.P13105531191904458488.a] [A052528, A052528.P2802211436380254542.a, A106666, A106666.P3373560540624991386.a]

end A052970

/-! ## A052970.P15038563064371796534

`Δ[A106666(n)]-abs(A077981(n))`
-/

namespace A052970.P15038563064371796534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106666 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - |A077981 n|

end

end A052970.P15038563064371796534

namespace A052970

/-- `Δ[A106666(n)]-abs(A077981(n))` -/
def P15038563064371796534.Spec : Prop :=
  ∀ n, P15038563064371796534.a n = A052970 n

end A052970

/-! ## A052970.P3770087927730723865

`Δ[A106666(n)]-∑[A052528(n)]`
-/

namespace A052970.P3770087927730723865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106666 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A052970.P3770087927730723865

namespace A052970

/-- `Δ[A106666(n)]-∑[A052528(n)]` -/
def P3770087927730723865.Spec : Prop :=
  ∀ n, P3770087927730723865.a n = A052970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3770087927730723865.correct : P3770087927730723865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052970] [A052970.P3770087927730723865.f1, A052970.P3770087927730723865.f2, A052970.P3770087927730723865.a, A052970.P13105531191904458488.a] [A052528, A052528.P2802211436380254542.a, A106666, A106666.P3373560540624991386.a]

end A052970

/-! ## A052970.P9850568375128627543

`A052987(n+1)-A052528(n+1)`
-/

namespace A052970.P9850568375128627543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052987 (n + 1) - A052528 (n + 1)

end

end A052970.P9850568375128627543

namespace A052970

/-- `A052987(n+1)-A052528(n+1)` -/
def P9850568375128627543.Spec : Prop :=
  ∀ n, P9850568375128627543.a n = A052970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9850568375128627543.correct : P9850568375128627543.Spec := by
  sequence_tactic Tactics.common_recurrence [A052970] [A052970.P9850568375128627543.a, A052970.P13105531191904458488.a] [A052528, A052528.P2802211436380254542.a, A052987, A052987.P16919848120846126087.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -2, -2, 2], common := [1, -2, -2, 2], part := [1, -2, -2, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -1], [1, -2, -2, 2], [1], 1, 0, []], [[1, 0, -2], [1, -2, -2, 2], [1], 1, 0, []]]}

end A052970

/-! ## A052970.P5118576187168215360

`A052987(n+1)+A077937(n)-A077937(n+1)`
-/

namespace A052970.P5118576187168215360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052987 (n + 1) + (A077937 n - A077937 (n + 1))

end

end A052970.P5118576187168215360

namespace A052970

/-- `A052987(n+1)+A077937(n)-A077937(n+1)` -/
def P5118576187168215360.Spec : Prop :=
  ∀ n, P5118576187168215360.a n = A052970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5118576187168215360.correct : P5118576187168215360.Spec := by
  sequence_tactic Tactics.common_recurrence [A052970] [A052970.P5118576187168215360.a, A052970.P13105531191904458488.a] [A052987, A052987.P16919848120846126087.a, A077937, A077937.P12820542227121590552.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -2, -2, 2], common := [1, -2, -2, 2], part := [1, -2, -2, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 0, -2], [1, -2, -2, 2], [1], 1, 0, []], [[1], [1, -2, -2, 2], [1], 0, 0, []], [[1], [1, -2, -2, 2], [1], 1, 0, []]]}

end A052970

/-!
# A052971: Expansion of (1-x)/(1-2*x-2*x^3+2*x^4).

The programs for A052971, the canonical program `A052971.P14228177087203305226` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052971 has offset 0).

The definition of A052971 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-2x^3+2x^4))` (program `A052971.P14228177087203305226`, by `A052971.P14228177087203305226.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052971.P14228177087203305226

`ogf((1-x)/(1-2x-2x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052971

/-- `ogf((1-x)/(1-2x-2x^3+2x^4))` -/
def P14228177087203305226.Spec : Prop :=
  ∀ n, P14228177087203305226.a n = A052971 n

theorem P14228177087203305226.correct : P14228177087203305226.Spec := by
  intro n
  simp only [A052971]

end A052971

/-! ## A052971.P199970875937363433

`A394988(A364589(n+1))`
-/

namespace A052971.P199970875937363433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394988 (A364589 (n + 1)).toNat

end

end A052971.P199970875937363433

namespace A052971

/-- `A394988(A364589(n+1))` -/
def P199970875937363433.Spec : Prop :=
  ∀ n, P199970875937363433.a n = A052971 n

end A052971

/-! ## A052971.P3540407662507517507

`A262689(A243204(n)+n²)`
-/

namespace A052971.P3540407662507517507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A243204 n + (n ^ 2 : ℤ)).toNat

end

end A052971.P3540407662507517507

namespace A052971

/-- `A262689(A243204(n)+n²)` -/
def P3540407662507517507.Spec : Prop :=
  ∀ n, P3540407662507517507.a n = A052971 n

end A052971

/-! ## A052971.P1368856918252254089

`A304969(n)+A089789(A011782(n))`
-/

namespace A052971.P1368856918252254089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304969 n + A089789 (A011782 n).toNat

end

end A052971.P1368856918252254089

namespace A052971

/-- `A304969(n)+A089789(A011782(n))` -/
def P1368856918252254089.Spec : Prop :=
  ∀ n, P1368856918252254089.a n = A052971 n

end A052971

/-!
# A052972: Expansion of (1-x^3)/(1-x-x^2-x^3+x^5).

The programs for A052972, the canonical program `A052972.P6311657471809127549` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052972 has offset 0).

The definition of A052972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^3)/(1-x-x^2-x^3+x^5))` (program `A052972.P6311657471809127549`, by `A052972.P6311657471809127549.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052972.P6311657471809127549

`ogf((1-x^3)/(1-x-x^2-x^3+x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052972

/-- `ogf((1-x^3)/(1-x-x^2-x^3+x^5))` -/
def P6311657471809127549.Spec : Prop :=
  ∀ n, P6311657471809127549.a n = A052972 n

theorem P6311657471809127549.correct : P6311657471809127549.Spec := by
  intro n
  simp only [A052972]

end A052972

/-! ## A052972.P17606206582691406571

`A254685(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052972.P17606206582691406571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A254685 (n - 1) + a (n - 2)

end

end A052972.P17606206582691406571

namespace A052972

/-- `A254685(n-1)+a(n-2)` -/
def P17606206582691406571.Spec : Prop :=
  ∀ n, P17606206582691406571.a n = A052972 n

end A052972

/-! ## A052972.P7259295923539332401

`A298163(n+2)-A000045(n+1)`
-/

namespace A052972.P7259295923539332401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298163 (n + 2) - A000045 (n + 1)

end

end A052972.P7259295923539332401

namespace A052972

/-- `A298163(n+2)-A000045(n+1)` -/
def P7259295923539332401.Spec : Prop :=
  ∀ n, P7259295923539332401.a n = A052972 n

end A052972

/-! ## A052972.P2332622239051612027

`A298163(n+2)-Δ[A000071(n+2)]`
-/

namespace A052972.P2332622239051612027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298163 (n + 2) - (f1 (n + 1) - f1 n)

end

end A052972.P2332622239051612027

namespace A052972

/-- `A298163(n+2)-Δ[A000071(n+2)]` -/
def P2332622239051612027.Spec : Prop :=
  ∀ n, P2332622239051612027.a n = A052972 n

end A052972

/-! ## A052972.P15888057198748897859

`A298163(n+2)-A037027(∑[n])`
-/

namespace A052972.P15888057198748897859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298163 (n + 2) - A037027 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A052972.P15888057198748897859

namespace A052972

/-- `A298163(n+2)-A037027(∑[n])` -/
def P15888057198748897859.Spec : Prop :=
  ∀ n, P15888057198748897859.a n = A052972 n

end A052972

/-! ## A052972.P259247592808667314

`A298163(n+2)-A036355(∑[n])`
-/

namespace A052972.P259247592808667314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298163 (n + 2) - A036355 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A052972.P259247592808667314

namespace A052972

/-- `A298163(n+2)-A036355(∑[n])` -/
def P259247592808667314.Spec : Prop :=
  ∀ n, P259247592808667314.a n = A052972 n

end A052972

/-!
# A052973: Expansion of ( 1-x ) / ( 1-x-3*x^2+x^3 ).

The programs for A052973, the canonical program `A052973.P1180101383176060526` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052973 has offset 0).

The definition of A052973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-3x^2+x^3))` (program `A052973.P1180101383176060526`, by `A052973.P1180101383176060526.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052973.P1180101383176060526

`ogf((1-x)/(1-x-3x^2+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052973

/-- `ogf((1-x)/(1-x-3x^2+x^3))` -/
def P1180101383176060526.Spec : Prop :=
  ∀ n, P1180101383176060526.a n = A052973 n

theorem P1180101383176060526.correct : P1180101383176060526.Spec := by
  intro n
  simp only [A052973]

end A052973

/-! ## A052973.P7769939125049288475

`3*a(n-2)+a(n-1)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A052973.P7769939125049288475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  3 * a (n - 2) + (a (n - 1) - a (n - 3))

end

end A052973.P7769939125049288475

namespace A052973

/-- `3*a(n-2)+a(n-1)-a(n-3)` -/
def P7769939125049288475.Spec : Prop :=
  ∀ n, P7769939125049288475.a n = A052973 n

/-- Found by the tactic `generating_function`. -/
theorem P7769939125049288475.correct : P7769939125049288475.Spec := by
  sequence_tactic Tactics.generating_function [A052973] [A052973.P7769939125049288475.a, A052973.P1180101383176060526.a] [] {numerator := [1, -1], denominator := [1, -1, -3, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052973

/-! ## A052973.P7260891911748318439

`a(n-1)-(a(n-3)-3*a(n-2))` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A052973.P7260891911748318439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  a (n - 1) - (a (n - 3) - 3 * a (n - 2))

end

end A052973.P7260891911748318439

namespace A052973

/-- `a(n-1)-(a(n-3)-3*a(n-2))` -/
def P7260891911748318439.Spec : Prop :=
  ∀ n, P7260891911748318439.a n = A052973 n

/-- Found by the tactic `generating_function`. -/
theorem P7260891911748318439.correct : P7260891911748318439.Spec := by
  sequence_tactic Tactics.generating_function [A052973] [A052973.P7260891911748318439.a, A052973.P1180101383176060526.a] [] {numerator := [1, -1], denominator := [1, -1, -3, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052973

/-! ## A052973.P15745685376808815724

`A382683(n)-a(n-1)` with `a(0)=1`
-/

namespace A052973.P15745685376808815724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A382683 n - a (n - 1)

end

end A052973.P15745685376808815724

namespace A052973

/-- `A382683(n)-a(n-1)` -/
def P15745685376808815724.Spec : Prop :=
  ∀ n, P15745685376808815724.a n = A052973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15745685376808815724.correct : P15745685376808815724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052973] [A052973.P15745685376808815724.a, A052973.P1180101383176060526.a] [A382683, A382683.P2330308060744285315.a]

end A052973

/-! ## A052973.P2328014757088328790

`A087640(n)+A382683(n)-A087955(n)`
-/

namespace A052973.P2328014757088328790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087640 n + (A382683 n - A087955 n)

end

end A052973.P2328014757088328790

namespace A052973

/-- `A087640(n)+A382683(n)-A087955(n)` -/
def P2328014757088328790.Spec : Prop :=
  ∀ n, P2328014757088328790.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2328014757088328790.correct : P2328014757088328790.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P2328014757088328790.a, A052973.P1180101383176060526.a] [A087640, A087640.P1929482107389768452.a, A087955, A087955.P9460918835038591028.a, A382683, A382683.P2330308060744285315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[1, 0, -1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P5175907981434123539

`A087955(n)+A382683(n)-A087956(n)`
-/

namespace A052973.P5175907981434123539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n + (A382683 n - A087956 n)

end

end A052973.P5175907981434123539

namespace A052973

/-- `A087955(n)+A382683(n)-A087956(n)` -/
def P5175907981434123539.Spec : Prop :=
  ∀ n, P5175907981434123539.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5175907981434123539.correct : P5175907981434123539.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P5175907981434123539.a, A052973.P1180101383176060526.a] [A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a, A382683, A382683.P2330308060744285315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[1, 0, -1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P5178749476439393192

`A087956(n)+A382683(n)-A087957(n)`
-/

namespace A052973.P5178749476439393192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087956 n + (A382683 n - A087957 n)

end

end A052973.P5178749476439393192

namespace A052973

/-- `A087956(n)+A382683(n)-A087957(n)` -/
def P5178749476439393192.Spec : Prop :=
  ∀ n, P5178749476439393192.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5178749476439393192.correct : P5178749476439393192.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P5178749476439393192.a, A052973.P1180101383176060526.a] [A087956, A087956.P8434398680015199315.a, A087957, A087957.P6064242303343854697.a, A382683, A382683.P2330308060744285315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[1, 0, -1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P15201022505029870749

`A087957(n)+A382683(n)-A087958(n)`
-/

namespace A052973.P15201022505029870749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087957 n + (A382683 n - A087958 n)

end

end A052973.P15201022505029870749

namespace A052973

/-- `A087957(n)+A382683(n)-A087958(n)` -/
def P15201022505029870749.Spec : Prop :=
  ∀ n, P15201022505029870749.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15201022505029870749.correct : P15201022505029870749.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P15201022505029870749.a, A052973.P1180101383176060526.a] [A087957, A087957.P6064242303343854697.a, A087958, A087958.P16216986198877529809.a, A382683, A382683.P2330308060744285315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 0, 0, [4, 1, 2, 3]], [[1, 0, -1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P2551056804441107454

`A125691(n)+A125691(n)-A087640(n+1)`
-/

namespace A052973.P2551056804441107454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125691 n + (A125691 n - A087640 (n + 1))

end

end A052973.P2551056804441107454

namespace A052973

/-- `A125691(n)+A125691(n)-A087640(n+1)` -/
def P2551056804441107454.Spec : Prop :=
  ∀ n, P2551056804441107454.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2551056804441107454.correct : P2551056804441107454.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P2551056804441107454.a, A052973.P1180101383176060526.a] [A087640, A087640.P1929482107389768452.a, A125691, A125691.P8948150391295901483.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P15460072662782006750

`Δ[floor(A087955(n)/2)]`
-/

namespace A052973.P15460072662782006750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A087955 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052973.P15460072662782006750

namespace A052973

/-- `Δ[floor(A087955(n)/2)]` -/
def P15460072662782006750.Spec : Prop :=
  ∀ n, P15460072662782006750.a n = A052973 n

end A052973

/-! ## A052973.P17239111506018043453

`∑[A087955(n)]-Δ[A125691(n)]`
-/

namespace A052973.P17239111506018043453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125691 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A052973.P17239111506018043453

namespace A052973

/-- `∑[A087955(n)]-Δ[A125691(n)]` -/
def P17239111506018043453.Spec : Prop :=
  ∀ n, P17239111506018043453.a n = A052973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17239111506018043453.correct : P17239111506018043453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052973] [A052973.P17239111506018043453.f1, A052973.P17239111506018043453.f2, A052973.P17239111506018043453.a, A052973.P1180101383176060526.a] [A087955, A087955.P9460918835038591028.a, A125691, A125691.P8948150391295901483.a]

end A052973

/-! ## A052973.P8839586667765137833

`A087955(n+1)-A087640(n+1)`
-/

namespace A052973.P8839586667765137833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 (n + 1) - A087640 (n + 1)

end

end A052973.P8839586667765137833

namespace A052973

/-- `A087955(n+1)-A087640(n+1)` -/
def P8839586667765137833.Spec : Prop :=
  ∀ n, P8839586667765137833.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8839586667765137833.correct : P8839586667765137833.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P8839586667765137833.a, A052973.P1180101383176060526.a] [A087640, A087640.P1929482107389768452.a, A087955, A087955.P9460918835038591028.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P5462559918464245400

`A087956(n+1)-A087955(n+1)`
-/

namespace A052973.P5462559918464245400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087956 (n + 1) - A087955 (n + 1)

end

end A052973.P5462559918464245400

namespace A052973

/-- `A087956(n+1)-A087955(n+1)` -/
def P5462559918464245400.Spec : Prop :=
  ∀ n, P5462559918464245400.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5462559918464245400.correct : P5462559918464245400.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P5462559918464245400.a, A052973.P1180101383176060526.a] [A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P12812700903202716889

`A087957(n+1)-A087956(n+1)`
-/

namespace A052973.P12812700903202716889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087957 (n + 1) - A087956 (n + 1)

end

end A052973.P12812700903202716889

namespace A052973

/-- `A087957(n+1)-A087956(n+1)` -/
def P12812700903202716889.Spec : Prop :=
  ∀ n, P12812700903202716889.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12812700903202716889.correct : P12812700903202716889.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P12812700903202716889.a, A052973.P1180101383176060526.a] [A087956, A087956.P8434398680015199315.a, A087957, A087957.P6064242303343854697.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P16892885469589082117

`A087958(n+1)-A087957(n+1)`
-/

namespace A052973.P16892885469589082117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087958 (n + 1) - A087957 (n + 1)

end

end A052973.P16892885469589082117

namespace A052973

/-- `A087958(n+1)-A087957(n+1)` -/
def P16892885469589082117.Spec : Prop :=
  ∀ n, P16892885469589082117.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16892885469589082117.correct : P16892885469589082117.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P16892885469589082117.a, A052973.P1180101383176060526.a] [A087957, A087957.P6064242303343854697.a, A087958, A087958.P16216986198877529809.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P12363781706758272643

`A307464(n+2)-A125691(n+1)`
-/

namespace A052973.P12363781706758272643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (n + 2) - A125691 (n + 1)

end

end A052973.P12363781706758272643

namespace A052973

/-- `A307464(n+2)-A125691(n+1)` -/
def P12363781706758272643.Spec : Prop :=
  ∀ n, P12363781706758272643.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12363781706758272643.correct : P12363781706758272643.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P12363781706758272643.a, A052973.P1180101383176060526.a] [A125691, A125691.P8948150391295901483.a, A307464, A307464.P12180593080635161911.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -1, -3, 1], [1], 1, 0, []], [[1, 0, -2], [1, -1, -3, 1], [1], 2, 0, []]]}

end A052973

/-! ## A052973.P14144316797010473050

`A087956(n+1)-2*A125691(n)`
-/

namespace A052973.P14144316797010473050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087956 (n + 1) - 2 * A125691 n

end

end A052973.P14144316797010473050

namespace A052973

/-- `A087956(n+1)-2*A125691(n)` -/
def P14144316797010473050.Spec : Prop :=
  ∀ n, P14144316797010473050.a n = A052973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14144316797010473050.correct : P14144316797010473050.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P14144316797010473050.a, A052973.P1180101383176060526.a] [A087956, A087956.P8434398680015199315.a, A125691, A125691.P8948150391295901483.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[1], [1, -1, -3, 1], [1], 0, 0, []]]}

end A052973

/-! ## A052973.P8415350809919160424

`(A087956(n+1)-A087640(n+1))/2`
-/

namespace A052973.P8415350809919160424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087956 (n + 1) - A087640 (n + 1) : ℚ) / 2

end

end A052973.P8415350809919160424

namespace A052973

/-- `(A087956(n+1)-A087640(n+1))/2` -/
def P8415350809919160424.Spec : Prop :=
  ∀ n, P8415350809919160424.a n = (A052973 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8415350809919160424.correct : P8415350809919160424.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P8415350809919160424.a, A052973.P1180101383176060526.a] [A087640, A087640.P1929482107389768452.a, A087956, A087956.P8434398680015199315.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P2674762475061254609

`(A087957(n+1)-A087955(n+1))/2`
-/

namespace A052973.P2674762475061254609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087957 (n + 1) - A087955 (n + 1) : ℚ) / 2

end

end A052973.P2674762475061254609

namespace A052973

/-- `(A087957(n+1)-A087955(n+1))/2` -/
def P2674762475061254609.Spec : Prop :=
  ∀ n, P2674762475061254609.a n = (A052973 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2674762475061254609.correct : P2674762475061254609.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P2674762475061254609.a, A052973.P1180101383176060526.a] [A087955, A087955.P9460918835038591028.a, A087957, A087957.P6064242303343854697.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-! ## A052973.P13637243249514580198

`(A087958(n+1)-A087956(n+1))/2`
-/

namespace A052973.P13637243249514580198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087958 (n + 1) - A087956 (n + 1) : ℚ) / 2

end

end A052973.P13637243249514580198

namespace A052973

/-- `(A087958(n+1)-A087956(n+1))/2` -/
def P13637243249514580198.Spec : Prop :=
  ∀ n, P13637243249514580198.a n = (A052973 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13637243249514580198.correct : P13637243249514580198.Spec := by
  sequence_tactic Tactics.common_recurrence [A052973] [A052973.P13637243249514580198.a, A052973.P1180101383176060526.a] [A087956, A087956.P8434398680015199315.a, A087958, A087958.P16216986198877529809.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -1, -3, 1], common := [1, -1, -3, 1], part := [1, -1, -3, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -1, -3, 1], [1], 1, 0, [4, 1, 2, 3]]]}

end A052973

/-!
# A052974: Expansion of (1 - 2x)/(1 - 2x - x^2 - x^3 + 2x^4).

The programs for A052974, the canonical program `A052974.P16823077556608228553` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052974 has offset 0).

The definition of A052974 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-2x-x^2-x^3+2x^4))` (program `A052974.P16823077556608228553`, by `A052974.P16823077556608228553.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052974.P16823077556608228553

`ogf((1-2x)/(1-2x-x^2-x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052974

/-- `ogf((1-2x)/(1-2x-x^2-x^3+2x^4))` -/
def P16823077556608228553.Spec : Prop :=
  ∀ n, P16823077556608228553.a n = A052974 n

theorem P16823077556608228553.correct : P16823077556608228553.Spec := by
  intro n
  simp only [A052974]

end A052974

/-!
# A052975: Expansion of (1-2*x)*(1-x)/(1-5*x+6*x^2-x^3).

The programs for A052975, the canonical program `A052975.P135535521190982982` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052975 has offset 0).

The definition of A052975 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x+2x^2)/(1-5x+6x^2-x^3))` (program `A052975.P135535521190982982`, by `A052975.P135535521190982982.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052975.P135535521190982982

`ogf((1-3x+2x^2)/(1-5x+6x^2-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052975

/-- `ogf((1-3x+2x^2)/(1-5x+6x^2-x^3))` -/
def P135535521190982982.Spec : Prop :=
  ∀ n, P135535521190982982.a n = A052975 n

theorem P135535521190982982.correct : P135535521190982982.Spec := by
  intro n
  simp only [A052975]

end A052975

/-! ## A052975.P1660106388439172491

`A028495(2*n)`
-/

namespace A052975.P1660106388439172491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (2 * n)

end

end A052975.P1660106388439172491

namespace A052975

/-- `A028495(2*n)` -/
def P1660106388439172491.Spec : Prop :=
  ∀ n, P1660106388439172491.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1660106388439172491.correct : P1660106388439172491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P1660106388439172491.a, A052975.P135535521190982982.a] [A028495, A028495.P14445890505411110476.a]

end A052975

/-! ## A052975.P16345862758811364428

`5*a(n-1)-6*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052975.P16345862758811364428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  5 * a (n - 1) - 6 * a (n - 2) + a (n - 3)

end

end A052975.P16345862758811364428

namespace A052975

/-- `5*a(n-1)-6*a(n-2)+a(n-3)` -/
def P16345862758811364428.Spec : Prop :=
  ∀ n, P16345862758811364428.a n = A052975 n

/-- Found by the tactic `generating_function`. -/
theorem P16345862758811364428.correct : P16345862758811364428.Spec := by
  sequence_tactic Tactics.generating_function [A052975] [A052975.P16345862758811364428.a, A052975.P135535521190982982.a] [] {numerator := [1, -3, 2], denominator := [1, -5, 6, -1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052975

/-! ## A052975.P14834897237141949223

`A187067(4*n+1)`
-/

namespace A052975.P14834897237141949223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187067 (4 * n + 1)

end

end A052975.P14834897237141949223

namespace A052975

/-- `A187067(4*n+1)` -/
def P14834897237141949223.Spec : Prop :=
  ∀ n, P14834897237141949223.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14834897237141949223.correct : P14834897237141949223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P14834897237141949223.a, A052975.P135535521190982982.a] [A187067, A187067.P10483011489162020215.a]

end A052975

/-! ## A052975.P12373017048510794161

`∑{#}[n, C(n, #)*A077998(#)]`
-/

namespace A052975.P12373017048510794161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A077998 k

end

end A052975.P12373017048510794161

namespace A052975

/-- `∑{#}[n, C(n, #)*A077998(#)]` -/
def P12373017048510794161.Spec : Prop :=
  ∀ n, P12373017048510794161.a n = A052975 n

end A052975

/-! ## A052975.P6109593257033749255

`record[A028495(n)^and(1, n+1)]`
-/

namespace A052975.P6109593257033749255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 n ^ Nat.land 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P6109593257033749255

namespace A052975

/-- `record[A028495(n)^and(1, n+1)]` -/
def P6109593257033749255.Spec : Prop :=
  ∀ n, P6109593257033749255.a n = A052975 n

end A052975

/-! ## A052975.P17581982239780973269

`record[A028495(floor(n/(n%2+1)))]`
-/

namespace A052975.P17581982239780973269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 ⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P17581982239780973269

namespace A052975

/-- `record[A028495(floor(n/(n%2+1)))]` -/
def P17581982239780973269.Spec : Prop :=
  ∀ n, P17581982239780973269.a n = A052975 n

end A052975

/-! ## A052975.P15338732038833851261

`record[A028495(A014681(n))]`
-/

namespace A052975.P15338732038833851261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P15338732038833851261

namespace A052975

/-- `record[A028495(A014681(n))]` -/
def P15338732038833851261.Spec : Prop :=
  ∀ n, P15338732038833851261.a n = A052975 n

end A052975

/-! ## A052975.P7974508693471878117

`record[A028495(A029578(n))]`
-/

namespace A052975.P7974508693471878117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (A029578 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P7974508693471878117

namespace A052975

/-- `record[A028495(A029578(n))]` -/
def P7974508693471878117.Spec : Prop :=
  ∀ n, P7974508693471878117.a n = A052975 n

end A052975

/-! ## A052975.P11794588028682228109

`record[A028495(A153733(n))]`
-/

namespace A052975.P11794588028682228109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028495 (A153733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P11794588028682228109

namespace A052975

/-- `record[A028495(A153733(n))]` -/
def P11794588028682228109.Spec : Prop :=
  ∀ n, P11794588028682228109.a n = A052975 n

end A052975

/-! ## A052975.P16714836936285209553

`record[A028495(n)/A134451(n+1)]`
-/

namespace A052975.P16714836936285209553
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028495 n : ℚ) / (A134451 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052975.P16714836936285209553

namespace A052975

/-- `record[A028495(n)/A134451(n+1)]` -/
def P16714836936285209553.Spec : Prop :=
  ∀ n, P16714836936285209553.a n = (A052975 n : ℚ)

end A052975

/-! ## A052975.P6047635261609810875

`A080937(n)+A006053(2*n+1)`
-/

namespace A052975.P6047635261609810875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n + A006053 (2 * n + 1)

end

end A052975.P6047635261609810875

namespace A052975

/-- `A080937(n)+A006053(2*n+1)` -/
def P6047635261609810875.Spec : Prop :=
  ∀ n, P6047635261609810875.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6047635261609810875.correct : P6047635261609810875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P6047635261609810875.a, A052975.P135535521190982982.a] [A006053, A006053.P997465434380662312.a, A080937, A080937.P5242318450844835685.a]

end A052975

/-! ## A052975.P16247379438289110633

`A187065(4*n)+A052547(2*n)`
-/

namespace A052975.P16247379438289110633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187065 (4 * n) + A052547 (2 * n)

end

end A052975.P16247379438289110633

namespace A052975

/-- `A187065(4*n)+A052547(2*n)` -/
def P16247379438289110633.Spec : Prop :=
  ∀ n, P16247379438289110633.a n = A052975 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16247379438289110633.correct : P16247379438289110633.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A052975] [A052975.P16247379438289110633.a, A052975.P135535521190982982.a] [A052547, A052547.P12121530465901065862.a, A187065, A187065.P16940486546584358981.a]

end A052975

/-! ## A052975.P2948746096006866037

`A096976(2*n+1)+A080937(n+1)`
-/

namespace A052975.P2948746096006866037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1) + A080937 (n + 1)

end

end A052975.P2948746096006866037

namespace A052975

/-- `A096976(2*n+1)+A080937(n+1)` -/
def P2948746096006866037.Spec : Prop :=
  ∀ n, P2948746096006866037.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2948746096006866037.correct : P2948746096006866037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P2948746096006866037.a, A052975.P135535521190982982.a] [A080937, A080937.P5242318450844835685.a, A096976, A096976.P10097530098525484331.a]

end A052975

/-! ## A052975.P13632975490283423122

`A096976(2*n)+A006053(2*n+1)`
-/

namespace A052975.P13632975490283423122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n) + A006053 (2 * n + 1)

end

end A052975.P13632975490283423122

namespace A052975

/-- `A096976(2*n)+A006053(2*n+1)` -/
def P13632975490283423122.Spec : Prop :=
  ∀ n, P13632975490283423122.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13632975490283423122.correct : P13632975490283423122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P13632975490283423122.a, A052975.P135535521190982982.a] [A006053, A006053.P997465434380662312.a, A096976, A096976.P10097530098525484331.a]

end A052975

/-! ## A052975.P12887883838034519810

`A096976(2*n+1)+A052547(2*n)`
-/

namespace A052975.P12887883838034519810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1) + A052547 (2 * n)

end

end A052975.P12887883838034519810

namespace A052975

/-- `A096976(2*n+1)+A052547(2*n)` -/
def P12887883838034519810.Spec : Prop :=
  ∀ n, P12887883838034519810.a n = A052975 n

end A052975

/-! ## A052975.P6443530920182214124

`A096976(2*n+1)+A096976(2*(n+1))`
-/

namespace A052975.P6443530920182214124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096976 (2 * n + 1) + A096976 (2 * (n + 1))

end

end A052975.P6443530920182214124

namespace A052975

/-- `A096976(2*n+1)+A096976(2*(n+1))` -/
def P6443530920182214124.Spec : Prop :=
  ∀ n, P6443530920182214124.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6443530920182214124.correct : P6443530920182214124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P6443530920182214124.a, A052975.P135535521190982982.a] [A096976, A096976.P10097530098525484331.a]

end A052975

/-! ## A052975.P7057214282152908676

`A006053(2*n+1)+A052547(2*n)-A006053(2*n)`
-/

namespace A052975.P7057214282152908676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006053 (2 * n + 1) + (A052547 (2 * n) - A006053 (2 * n))

end

end A052975.P7057214282152908676

namespace A052975

/-- `A006053(2*n+1)+A052547(2*n)-A006053(2*n)` -/
def P7057214282152908676.Spec : Prop :=
  ∀ n, P7057214282152908676.a n = A052975 n

end A052975

/-! ## A052975.P18223382823789276748

`Δ[Δ[A080937(n)]]`
-/

namespace A052975.P18223382823789276748
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080937 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052975.P18223382823789276748

namespace A052975

/-- `Δ[Δ[A080937(n)]]` -/
def P18223382823789276748.Spec : Prop :=
  ∀ n, P18223382823789276748.a n = A052975 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18223382823789276748.correct : P18223382823789276748.Spec := by
  sequence_tactic Tactics.common_recurrence [A052975] [A052975.P18223382823789276748.f2, A052975.P18223382823789276748.f1, A052975.P18223382823789276748.a, A052975.P135535521190982982.a] [A080937, A080937.P5242318450844835685.a] {expansion := "canonical", numerator := [1, -3, 2], denominator := [1, -5, 6, -1], common := [1, -5, 6, -1], part := [1, -5, 6, -1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -5, 6, -1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -5, 6, -1], [1], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -5, 6, -1], [1], 2, 0, [3, 1, 2, 3]]]}

end A052975

/-! ## A052975.P5728735456093031909

`Δ[A006053(2*n)]`
-/

namespace A052975.P5728735456093031909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006053 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052975.P5728735456093031909

namespace A052975

/-- `Δ[A006053(2*n)]` -/
def P5728735456093031909.Spec : Prop :=
  ∀ n, P5728735456093031909.a n = A052975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5728735456093031909.correct : P5728735456093031909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052975] [A052975.P5728735456093031909.f1, A052975.P5728735456093031909.a, A052975.P135535521190982982.a] [A006053, A006053.P997465434380662312.a]

end A052975

/-!
# A052976: Expansion of (1-2x)/(1-3x-x^3+2x^4).

The programs for A052976, the canonical program `A052976.P10052100887521920765` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052976 has offset 0).

The definition of A052976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-3x-x^3+2x^4))` (program `A052976.P10052100887521920765`, by `A052976.P10052100887521920765.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052976.P10052100887521920765

`ogf((1-2x)/(1-3x-x^3+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052976

/-- `ogf((1-2x)/(1-3x-x^3+2x^4))` -/
def P10052100887521920765.Spec : Prop :=
  ∀ n, P10052100887521920765.a n = A052976 n

theorem P10052100887521920765.correct : P10052100887521920765.Spec := by
  intro n
  simp only [A052976]

end A052976

/-! ## A052976.P7346316416565407708

`A195120(A133453(n)-A109545(n))`
-/

namespace A052976.P7346316416565407708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (A133453 n - A109545 n).toNat

end

end A052976.P7346316416565407708

namespace A052976

/-- `A195120(A133453(n)-A109545(n))` -/
def P7346316416565407708.Spec : Prop :=
  ∀ n, P7346316416565407708.a n = A052976 n

end A052976

/-! ## A052976.P5512432908619208277

`A249728(A261237(n)²)`
-/

namespace A052976.P5512432908619208277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249728 (A261237 n ^ 2).toNat

end

end A052976.P5512432908619208277

namespace A052976

/-- `A249728(A261237(n)²)` -/
def P5512432908619208277.Spec : Prop :=
  ∀ n, P5512432908619208277.a n = A052976 n

end A052976

/-!
# A052977: Expansion of (1-x)(1+x)/(1 - x - x^2 - x^3 + x^5).

The programs for A052977, the canonical program `A052977.P6173317313416787445` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052977 has offset 0).

The definition of A052977 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-x-x^2-x^3+x^5))` (program `A052977.P6173317313416787445`, by `A052977.P6173317313416787445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052977.P6173317313416787445

`ogf((1-x^2)/(1-x-x^2-x^3+x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052977

/-- `ogf((1-x^2)/(1-x-x^2-x^3+x^5))` -/
def P6173317313416787445.Spec : Prop :=
  ∀ n, P6173317313416787445.a n = A052977 n

theorem P6173317313416787445.correct : P6173317313416787445.Spec := by
  intro n
  simp only [A052977]

end A052977

/-! ## A052977.P5794547248361580462

`A052972(n+1)-Δ[A254685(n)]`
-/

namespace A052977.P5794547248361580462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052972 (n + 1) - (f1 (n + 1) - f1 n)

end

end A052977.P5794547248361580462

namespace A052977

/-- `A052972(n+1)-Δ[A254685(n)]` -/
def P5794547248361580462.Spec : Prop :=
  ∀ n, P5794547248361580462.a n = A052977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5794547248361580462.correct : P5794547248361580462.Spec := by
  sequence_tactic Tactics.common_recurrence [A052977] [A052977.P5794547248361580462.f1, A052977.P5794547248361580462.a, A052977.P6173317313416787445.a] [A052972, A052972.P6311657471809127549.a, A254685, A254685.P5088935715885700170.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -1, -1, -1, 0, 1], common := [1, -1, -1, -1, 0, 1], part := [1, -1, -1, -1, 0, 1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[1, 0, 0, -1], [1, -1, -1, -1, 0, 1], [1], 1, 0, []], [[0, 0, 0, 0, 0], [1, -1, -1, -1, 0, 1], [1], 0, 0, [5, 1, 2, 3, 5]], [[0, 0, 0, 0, 0], [1, -1, -1, -1, 0, 1], [1], 1, 0, [5, 1, 2, 3, 5]]]}

end A052977

/-! ## A052977.P6772156576874887570

`Δ[∑[A052972(n)]-A254685(n)]`
-/

namespace A052977.P6772156576874887570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052972 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A254685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052977.P6772156576874887570

namespace A052977

/-- `Δ[∑[A052972(n)]-A254685(n)]` -/
def P6772156576874887570.Spec : Prop :=
  ∀ n, P6772156576874887570.a n = A052977 n

end A052977

/-! ## A052977.P16135522171010173104

`A199594(A020705(n))-∑[A052972(n)]`
-/

namespace A052977.P16135522171010173104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052972 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199594 (A020705 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052977.P16135522171010173104

namespace A052977

/-- `A199594(A020705(n))-∑[A052972(n)]` -/
def P16135522171010173104.Spec : Prop :=
  ∀ n, P16135522171010173104.a n = A052977 n

end A052977

/-! ## A052977.P17974656115379066090

`Δ[A254685(n+2)-∑[A254685(n)]]`
-/

namespace A052977.P17974656115379066090
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254685 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254685 (n + 2) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052977.P17974656115379066090

namespace A052977

/-- `Δ[A254685(n+2)-∑[A254685(n)]]` -/
def P17974656115379066090.Spec : Prop :=
  ∀ n, P17974656115379066090.a n = A052977 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17974656115379066090.correct : P17974656115379066090.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052977] [A052977.P17974656115379066090.f2, A052977.P17974656115379066090.f1, A052977.P17974656115379066090.a, A052977.P6173317313416787445.a] [A254685, A254685.P5088935715885700170.a]

end A052977

/-! ## A052977.P14261203042729678364

`Δ[A254685(n+2)]-A254685(n+1)`
-/

namespace A052977.P14261203042729678364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254685 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A254685 (n + 1)

end

end A052977.P14261203042729678364

namespace A052977

/-- `Δ[A254685(n+2)]-A254685(n+1)` -/
def P14261203042729678364.Spec : Prop :=
  ∀ n, P14261203042729678364.a n = A052977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14261203042729678364.correct : P14261203042729678364.Spec := by
  sequence_tactic Tactics.common_recurrence [A052977] [A052977.P14261203042729678364.f1, A052977.P14261203042729678364.a, A052977.P6173317313416787445.a] [A254685, A254685.P5088935715885700170.a] {expansion := "canonical", numerator := [1, 0, -1], denominator := [1, -1, -1, -1, 0, 1], common := [1, -1, -1, -1, 0, 1], part := [1, -1, -1, -1, 0, 1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -1, -1, -1, 0, 1], [1], 1, 0, [5, 1, 2, 3, 5]], [[0, 0, 0, 0, 0], [1, -1, -1, -1, 0, 1], [1], 2, 0, [5, 1, 2, 3, 5]], [[0, 0, 0, 0, 0], [1, -1, -1, -1, 0, 1], [1], 3, 0, [5, 1, 2, 3, 5]]]}

end A052977

/-!
# A052978: Expansion of (1-2*x)/(1-4*x-2*x^2+4*x^3).

The programs for A052978, the canonical program `A052978.P8452003408678068527` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052978 has offset 0).

The definition of A052978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-4x-2x^2+4x^3))` (program `A052978.P8452003408678068527`, by `A052978.P8452003408678068527.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052978.P8452003408678068527

`ogf((1-2x)/(1-4x-2x^2+4x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052978

/-- `ogf((1-2x)/(1-4x-2x^2+4x^3))` -/
def P8452003408678068527.Spec : Prop :=
  ∀ n, P8452003408678068527.a n = A052978 n

theorem P8452003408678068527.correct : P8452003408678068527.Spec := by
  intro n
  simp only [A052978]

end A052978

/-! ## A052978.P5998392560478855536

`A220644(A133263(n))`
-/

namespace A052978.P5998392560478855536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220644 (A133263 n).toNat

end

end A052978.P5998392560478855536

namespace A052978

/-- `A220644(A133263(n))` -/
def P5998392560478855536.Spec : Prop :=
  ∀ n, P5998392560478855536.a n = A052978 n

end A052978

/-!
# A052979: Expansion of (1-x)(1+x)/(1-2*x-3*x^2+2*x^4).

The programs for A052979, the canonical program `A052979.P2576233729112227134` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052979 has offset 0).

The definition of A052979 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-2x-3x^2+2x^4))` (program `A052979.P2576233729112227134`, by `A052979.P2576233729112227134.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052979.P2576233729112227134

`ogf((1-x^2)/(1-2x-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052979

/-- `ogf((1-x^2)/(1-2x-3x^2+2x^4))` -/
def P2576233729112227134.Spec : Prop :=
  ∀ n, P2576233729112227134.a n = A052979 n

theorem P2576233729112227134.correct : P2576233729112227134.Spec := by
  intro n
  simp only [A052979]

end A052979

/-! ## A052979.P8612832613807603348

`A156989(n)+A040164(A002905(n))`
-/

namespace A052979.P8612832613807603348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156989 n + A040164 (A002905 n).toNat

end

end A052979.P8612832613807603348

namespace A052979

/-- `A156989(n)+A040164(A002905(n))` -/
def P8612832613807603348.Spec : Prop :=
  ∀ n, P8612832613807603348.a n = A052979 n

end A052979

/-! ## A052979.P15856029167651696456

`A129853(2*n)+A066272(A000272(n))`
-/

namespace A052979.P15856029167651696456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129853 (2 * n) + A066272 (A000272 n).toNat

end

end A052979.P15856029167651696456

namespace A052979

/-- `A129853(2*n)+A066272(A000272(n))` -/
def P15856029167651696456.Spec : Prop :=
  ∀ n, P15856029167651696456.a n = A052979 n

end A052979

/-!
# A052980: Expansion of (1 - x)/(1 - 2*x - x^3).

The programs for A052980, the canonical program `A052980.P17488372593154462851` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052980 has offset 0).

The definition of A052980 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-x^3))` (program `A052980.P17488372593154462851`, by `A052980.P17488372593154462851.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052980.P17488372593154462851

`ogf((1-x)/(1-2x-x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052980

/-- `ogf((1-x)/(1-2x-x^3))` -/
def P17488372593154462851.Spec : Prop :=
  ∀ n, P17488372593154462851.a n = A052980 n

theorem P17488372593154462851.correct : P17488372593154462851.Spec := by
  intro n
  simp only [A052980]

end A052980

/-! ## A052980.P7924031810732695974

`2*a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A052980.P7924031810732695974
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  2 * a (n - 1) + a (n - 3)

end

end A052980.P7924031810732695974

namespace A052980

/-- `2*a(n-1)+a(n-3)` -/
def P7924031810732695974.Spec : Prop :=
  ∀ n, (P7924031810732695974.a n : ℤ) = A052980 n

/-- Found by the tactic `generating_function`. -/
theorem P7924031810732695974.correct : P7924031810732695974.Spec := by
  sequence_tactic Tactics.generating_function [A052980] [A052980.P7924031810732695974.a, A052980.P17488372593154462851.a] [] {numerator := [1, -1], denominator := [1, -2, 0, -1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052980

/-! ## A052980.P18243284272459916737

`a(n-1)+a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A052980.P18243284272459916737
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 3))

end

end A052980.P18243284272459916737

namespace A052980

/-- `a(n-1)+a(n-1)+a(n-3)` -/
def P18243284272459916737.Spec : Prop :=
  ∀ n, (P18243284272459916737.a n : ℤ) = A052980 n

/-- Found by the tactic `generating_function`. -/
theorem P18243284272459916737.correct : P18243284272459916737.Spec := by
  sequence_tactic Tactics.generating_function [A052980] [A052980.P18243284272459916737.a, A052980.P17488372593154462851.a] [] {numerator := [1, -1], denominator := [1, -2, 0, -1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052980

/-! ## A052980.P4583490641437175493

`abs(A110513(n))`
-/

namespace A052980.P4583490641437175493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110513 n|

end

end A052980.P4583490641437175493

namespace A052980

/-- `abs(A110513(n))` -/
def P4583490641437175493.Spec : Prop :=
  ∀ n, P4583490641437175493.a n = A052980 n

end A052980

/-! ## A052980.P18252015341895523341

`∑[A214260(abs(1-n))]`
-/

namespace A052980.P18252015341895523341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214260 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052980.P18252015341895523341

namespace A052980

/-- `∑[A214260(abs(1-n))]` -/
def P18252015341895523341.Spec : Prop :=
  ∀ n, P18252015341895523341.a n = A052980 n

end A052980

/-! ## A052980.P5353673366694758128

`A190512((n-1)%(n+1))`
-/

namespace A052980.P5353673366694758128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A052980.P5353673366694758128

namespace A052980

/-- `A190512((n-1)%(n+1))` -/
def P5353673366694758128.Spec : Prop :=
  ∀ n, P5353673366694758128.a n = A052980 n

end A052980

/-! ## A052980.P16856270819279870448

`A214260(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052980.P16856270819279870448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A214260 (n - 1) + a (n - 1)

end

end A052980.P16856270819279870448

namespace A052980

/-- `A214260(n-1)+a(n-1)` -/
def P16856270819279870448.Spec : Prop :=
  ∀ n, P16856270819279870448.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16856270819279870448.correct : P16856270819279870448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P16856270819279870448.a, A052980.P17488372593154462851.a] [A214260, A214260.P4849006558465402343.a]

end A052980

/-! ## A052980.P11243383271286034144

`A239905(A008574(n))`
-/

namespace A052980.P11243383271286034144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239905 (A008574 n).toNat

end

end A052980.P11243383271286034144

namespace A052980

/-- `A239905(A008574(n))` -/
def P11243383271286034144.Spec : Prop :=
  ∀ n, P11243383271286034144.a n = A052980 n

end A052980

/-! ## A052980.P15042352346754029461

`A033999(n)*A110513(n)`
-/

namespace A052980.P15042352346754029461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A110513 n

end

end A052980.P15042352346754029461

namespace A052980

/-- `A033999(n)*A110513(n)` -/
def P15042352346754029461.Spec : Prop :=
  ∀ n, P15042352346754029461.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15042352346754029461.correct : P15042352346754029461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P15042352346754029461.a, A052980.P17488372593154462851.a] [A033999, A033999.P17703899380244199787.a, A110513, A110513.P513605626266402954.a]

end A052980

/-! ## A052980.P12992658208586773557

`gcd(A000038(n), A110513(n))`
-/

namespace A052980.P12992658208586773557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A110513 n)

end

end A052980.P12992658208586773557

namespace A052980

/-- `gcd(A000038(n), A110513(n))` -/
def P12992658208586773557.Spec : Prop :=
  ∀ n, (P12992658208586773557.a n : ℤ) = A052980 n

end A052980

/-! ## A052980.P12503373571300057490

`lcm(A020985(n), A110513(n))`
-/

namespace A052980.P12503373571300057490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A110513 n)

end

end A052980.P12503373571300057490

namespace A052980

/-- `lcm(A020985(n), A110513(n))` -/
def P12503373571300057490.Spec : Prop :=
  ∀ n, (P12503373571300057490.a n : ℤ) = A052980 n

end A052980

/-! ## A052980.P9892894750993149676

`3*a(n-1)-(a(n-1)-a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A052980.P9892894750993149676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  3 * a (n - 1) - (a (n - 1) - a (n - 3))

end

end A052980.P9892894750993149676

namespace A052980

/-- `3*a(n-1)-(a(n-1)-a(n-3))` -/
def P9892894750993149676.Spec : Prop :=
  ∀ n, P9892894750993149676.a n = A052980 n

/-- Found by the tactic `generating_function`. -/
theorem P9892894750993149676.correct : P9892894750993149676.Spec := by
  sequence_tactic Tactics.generating_function [A052980] [A052980.P9892894750993149676.a, A052980.P17488372593154462851.a] [] {numerator := [1, -1], denominator := [1, -2, 0, -1], expansion := "canonical", seeds := 3, shifts := [1, 3], features := []}

end A052980

/-! ## A052980.P15048406324735376333

`A190512(n)-A214260(n)`
-/

namespace A052980.P15048406324735376333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 n - A214260 n

end

end A052980.P15048406324735376333

namespace A052980

/-- `A190512(n)-A214260(n)` -/
def P15048406324735376333.Spec : Prop :=
  ∀ n, P15048406324735376333.a n = A052980 n

/-- Found by the tactic `unfold_references`. -/
theorem P15048406324735376333.correct : P15048406324735376333.Spec := by
  sequence_tactic Tactics.unfold_references [A052980] [A052980.P15048406324735376333.a, A052980.P17488372593154462851.a] [A190512, A190512.P2810430431470207677.a, A214260, A214260.P4849006558465402343.a] {features := []}

end A052980

/-! ## A052980.P16423870638238684263

`A180752(n+3)-A180752(n+1)`
-/

namespace A052980.P16423870638238684263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180752 (n + 3) - A180752 (n + 1)

end

end A052980.P16423870638238684263

namespace A052980

/-- `A180752(n+3)-A180752(n+1)` -/
def P16423870638238684263.Spec : Prop :=
  ∀ n, P16423870638238684263.a n = A052980 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16423870638238684263.correct : P16423870638238684263.Spec := by
  sequence_tactic Tactics.common_recurrence [A052980] [A052980.P16423870638238684263.a, A052980.P17488372593154462851.a] [A180752, A180752.P5843443647452936310.a] {expansion := "canonical", numerator := [1, -1], denominator := [1, -2, 0, -1], common := [1, -4, 3, 2, 0, 2, -3, 0, -1], part := [1, -4, 3, 2, 0, 2, -3, 0, -1], cofactor := [1, -2, -1, 1, 0, 1], base := 8, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -2, -1, 1, 0, 1], [1, -2, 0, -1], 1, 1, [5, 1, 2, 3, 5]], [[0, 0, 0, 0, 0], [1, -2, -1, 1, 0, 1], [1, -2, 0, -1], 3, 1, [5, 1, 2, 3, 5]]]}

end A052980

/-! ## A052980.P1967021038564154825

`A335242(n+2)-A008998(n)`
-/

namespace A052980.P1967021038564154825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335242 (n + 2) - A008998 n

end

end A052980.P1967021038564154825

namespace A052980

/-- `A335242(n+2)-A008998(n)` -/
def P1967021038564154825.Spec : Prop :=
  ∀ n, P1967021038564154825.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1967021038564154825.correct : P1967021038564154825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P1967021038564154825.a, A052980.P17488372593154462851.a] [A008998, A008998.P11318023901438216252.a, A335242, A335242.P13167726634393333400.a]

end A052980

/-! ## A052980.P1164080670047136310

`A008998(n+1)-A193641(n+1)`
-/

namespace A052980.P1164080670047136310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 (n + 1) - A193641 (n + 1)

end

end A052980.P1164080670047136310

namespace A052980

/-- `A008998(n+1)-A193641(n+1)` -/
def P1164080670047136310.Spec : Prop :=
  ∀ n, P1164080670047136310.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1164080670047136310.correct : P1164080670047136310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P1164080670047136310.a, A052980.P17488372593154462851.a] [A008998, A008998.P11318023901438216252.a, A193641, A193641.P7593706893453398985.a]

end A052980

/-! ## A052980.P14734957979238285207

`A052910(n+1)-A214260(n+1)`
-/

namespace A052980.P14734957979238285207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052910 (n + 1) - A214260 (n + 1)

end

end A052980.P14734957979238285207

namespace A052980

/-- `A052910(n+1)-A214260(n+1)` -/
def P14734957979238285207.Spec : Prop :=
  ∀ n, P14734957979238285207.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14734957979238285207.correct : P14734957979238285207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P14734957979238285207.a, A052980.P17488372593154462851.a] [A052910, A052910.P16454518782238249052.a, A214260, A214260.P4849006558465402343.a]

end A052980

/-! ## A052980.P17800188891692415388

`A285184(n+1)-A008998(n+1)`
-/

namespace A052980.P17800188891692415388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (n + 1) - A008998 (n + 1)

end

end A052980.P17800188891692415388

namespace A052980

/-- `A285184(n+1)-A008998(n+1)` -/
def P17800188891692415388.Spec : Prop :=
  ∀ n, P17800188891692415388.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17800188891692415388.correct : P17800188891692415388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P17800188891692415388.a, A052980.P17488372593154462851.a] [A008998, A008998.P11318023901438216252.a, A285184, A285184.P6384269116124679049.a]

end A052980

/-! ## A052980.P6757105369457700226

`A008998(n+1)-(A214260(n)+A008998(n))`
-/

namespace A052980.P6757105369457700226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 (n + 1) - (A214260 n + A008998 n)

end

end A052980.P6757105369457700226

namespace A052980

/-- `A008998(n+1)-(A214260(n)+A008998(n))` -/
def P6757105369457700226.Spec : Prop :=
  ∀ n, P6757105369457700226.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6757105369457700226.correct : P6757105369457700226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P6757105369457700226.a, A052980.P17488372593154462851.a] [A008998, A008998.P11318023901438216252.a, A214260, A214260.P4849006558465402343.a]

end A052980

/-! ## A052980.P10888256041384930709

`A335274(n+2)-A193641(n+2)`
-/

namespace A052980.P10888256041384930709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (n + 2) - A193641 (n + 2)

end

end A052980.P10888256041384930709

namespace A052980

/-- `A335274(n+2)-A193641(n+2)` -/
def P10888256041384930709.Spec : Prop :=
  ∀ n, P10888256041384930709.a n = A052980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10888256041384930709.correct : P10888256041384930709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052980] [A052980.P10888256041384930709.a, A052980.P17488372593154462851.a] [A193641, A193641.P7593706893453398985.a, A335274, A335274.P16387569500275717687.a]

end A052980

/-!
# A052981: Expansion of ( 1-x ) / ( 1-4*x-3*x^2+3*x^3 ).

The programs for A052981, the canonical program `A052981.P3829339536090658113` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052981 has offset 0).

The definition of A052981 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-4x-3x^2+3x^3))` (program `A052981.P3829339536090658113`, by `A052981.P3829339536090658113.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052981.P3829339536090658113

`ogf((1-x)/(1-4x-3x^2+3x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052981

/-- `ogf((1-x)/(1-4x-3x^2+3x^3))` -/
def P3829339536090658113.Spec : Prop :=
  ∀ n, P3829339536090658113.a n = A052981 n

theorem P3829339536090658113.correct : P3829339536090658113.Spec := by
  intro n
  simp only [A052981]

end A052981

/-! ## A052981.P2144214770235447997

`A005350(Δ[A151146(n)])`
-/

namespace A052981.P2144214770235447997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151146 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005350 (f1 (n + 1) - f1 n).toNat

end

end A052981.P2144214770235447997

namespace A052981

/-- `A005350(Δ[A151146(n)])` -/
def P2144214770235447997.Spec : Prop :=
  ∀ n, P2144214770235447997.a n = A052981 n

end A052981

/-!
# A052982: Expansion of ( 1-x ) / ( 1-2*x-2*x^2+x^4 ).

The programs for A052982, the canonical program `A052982.P12115654499381593382` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052982 has offset 0).

The definition of A052982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x-2x^2+x^4))` (program `A052982.P12115654499381593382`, by `A052982.P12115654499381593382.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052982.P12115654499381593382

`ogf((1-x)/(1-2x-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052982

/-- `ogf((1-x)/(1-2x-2x^2+x^4))` -/
def P12115654499381593382.Spec : Prop :=
  ∀ n, P12115654499381593382.a n = A052982 n

theorem P12115654499381593382.correct : P12115654499381593382.Spec := by
  intro n
  simp only [A052982]

end A052982

/-! ## A052982.P12631620274941540428

`Δ[floor(A181329(n)/2)]`
-/

namespace A052982.P12631620274941540428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A181329 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052982.P12631620274941540428

namespace A052982

/-- `Δ[floor(A181329(n)/2)]` -/
def P12631620274941540428.Spec : Prop :=
  ∀ n, P12631620274941540428.a n = A052982 n

end A052982

/-! ## A052982.P4324374144262079405

`Δ[A181329(n)]/A040000(n)`
-/

namespace A052982.P4324374144262079405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181329 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040000 n : ℚ)

end

end A052982.P4324374144262079405

namespace A052982

/-- `Δ[A181329(n)]/A040000(n)` -/
def P4324374144262079405.Spec : Prop :=
  ∀ n, P4324374144262079405.a n = (A052982 n : ℚ)

end A052982

/-! ## A052982.P7251357617124952073

`Δ[A181329(n)]/A014963(A001316(n))`
-/

namespace A052982.P7251357617124952073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181329 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A014963 (A001316 n).toNat : ℚ)

end

end A052982.P7251357617124952073

namespace A052982

/-- `Δ[A181329(n)]/A014963(A001316(n))` -/
def P7251357617124952073.Spec : Prop :=
  ∀ n, P7251357617124952073.a n = (A052982 n : ℚ)

end A052982

/-! ## A052982.P5364972548760996785

`Δ[A181329(n)]/A020639(A004277(n))`
-/

namespace A052982.P5364972548760996785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181329 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A004277 n).toNat : ℚ)

end

end A052982.P5364972548760996785

namespace A052982

/-- `Δ[A181329(n)]/A020639(A004277(n))` -/
def P5364972548760996785.Spec : Prop :=
  ∀ n, P5364972548760996785.a n = (A052982 n : ℚ)

end A052982

/-! ## A052982.P8792494944491203341

`Δ[A181329(n)]/A020639(A008574(n))`
-/

namespace A052982.P8792494944491203341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181329 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A052982.P8792494944491203341

namespace A052982

/-- `Δ[A181329(n)]/A020639(A008574(n))` -/
def P8792494944491203341.Spec : Prop :=
  ∀ n, P8792494944491203341.a n = (A052982 n : ℚ)

end A052982

/-! ## A052982.P14764521145509355409

`Δ[A181329(n)]/A020639(A000010(n+2))`
-/

namespace A052982.P14764521145509355409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181329 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A000010 (n + 2)).toNat : ℚ)

end

end A052982.P14764521145509355409

namespace A052982

/-- `Δ[A181329(n)]/A020639(A000010(n+2))` -/
def P14764521145509355409.Spec : Prop :=
  ∀ n, P14764521145509355409.a n = (A052982 n : ℚ)

end A052982

/-!
# A052983: Least multiple of n consisting of a succession of 1's followed by a succession of 0's.

The programs for A052983, there is no canonical definition to state claims against.
-/

/-! ## A052983.P18149546599246846820

`A276348(n+1)*(n+1)`
-/

namespace A052983.P18149546599246846820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276348 (n + 1) * (n + 1 : ℤ)

end

end A052983.P18149546599246846820

/-! ## A052983.P16667156686218829594

`lcm(10, A244859(n+1))`
-/

namespace A052983.P16667156686218829594
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 10 (A244859 (n + 1))

end

end A052983.P16667156686218829594

/-! ## A052983.P13031391283955789595

`A276348(A328617(n+1))/cot(atan(n+1))`
-/

namespace A052983.P13031391283955789595
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A276348 (A328617 (n + 1)).toNat : ℝ) / Real.cot (Real.arctan (n + 1 : ℝ))

end

end A052983.P13031391283955789595

/-! ## A052983.P9167215045888497382

`lcm(A000005(A000079(n)), A276348(n+1))`
-/

namespace A052983.P9167215045888497382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000005 (A000079 n).toNat) (A276348 (n + 1))

end

end A052983.P9167215045888497382

/-! ## A052983.P14412122141344801219

`A007088(A306544(n+1))`
-/

namespace A052983.P14412122141344801219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A306544 (n + 1)).toNat

end

end A052983.P14412122141344801219

/-!
# A052984: a(n) = 5*a(n-1) - 2*a(n-2) for n>1, with a(0) = 1, a(1) = 3.

The programs for A052984, the canonical program `A052984.P4855201715455089674` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052984 has offset 0).

The definition of A052984 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-2*a(n-2)` (program `A052984.P4855201715455089674`, by `A052984.P4855201715455089674.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052984.P7794871464575149616

`ogf((1-2x)/(1-5x+2x^2))`
-/

namespace A052984.P7794871464575149616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -5, 2] n

end

end A052984.P7794871464575149616

namespace A052984

/-- `ogf((1-2x)/(1-5x+2x^2))` -/
def P7794871464575149616.Spec : Prop :=
  ∀ n, P7794871464575149616.a n = A052984 n

/-- Found by the tactic `generating_function`. -/
theorem P7794871464575149616.correct : P7794871464575149616.Spec := by
  sequence_tactic Tactics.generating_function [A052984] [A052984.P7794871464575149616.a, A052984.P4855201715455089674.a] [] {numerator := [1, -2], denominator := [1, -5, 2], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A052984

/-! ## A052984.P4855201715455089674

`5*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052984

/-- `5*a(n-1)-2*a(n-2)` -/
def P4855201715455089674.Spec : Prop :=
  ∀ n, P4855201715455089674.a n = A052984 n

theorem P4855201715455089674.correct : P4855201715455089674.Spec := by
  intro n
  simp only [A052984]

end A052984

/-! ## A052984.P211874928281526584

`(a(n-1)²+2^n)/a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A052984.P211874928281526584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (a (n - 1) ^ 2 + (2 ^ n : ℚ)) / a (n - 2)

end

end A052984.P211874928281526584

namespace A052984

/-- `(a(n-1)²+2^n)/a(n-2)` -/
def P211874928281526584.Spec : Prop :=
  ∀ n, P211874928281526584.a n = (A052984 n : ℚ)

end A052984

/-! ## A052984.P1302697559810490603

`∑[A204091(n)]`
-/

namespace A052984.P1302697559810490603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052984.P1302697559810490603

namespace A052984

/-- `∑[A204091(n)]` -/
def P1302697559810490603.Spec : Prop :=
  ∀ n, P1302697559810490603.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1302697559810490603.correct : P1302697559810490603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P1302697559810490603.f1, A052984.P1302697559810490603.a, A052984.P4855201715455089674.a] [A204091, A204091.P3000982397375792201.a]

end A052984

/-! ## A052984.P16262424384587985299

`A005824(Δ[n²])`
-/

namespace A052984.P16262424384587985299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005824 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A052984.P16262424384587985299

namespace A052984

/-- `A005824(Δ[n²])` -/
def P16262424384587985299.Spec : Prop :=
  ∀ n, P16262424384587985299.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16262424384587985299.correct : P16262424384587985299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P16262424384587985299.f1, A052984.P16262424384587985299.a, A052984.P4855201715455089674.a] [A005824, A005824.P4946524699460849175.a]

end A052984

/-! ## A052984.P1792168022804531108

`abs(A152594(n+1))`
-/

namespace A052984.P1792168022804531108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152594 (n + 1)|

end

end A052984.P1792168022804531108

namespace A052984

/-- `abs(A152594(n+1))` -/
def P1792168022804531108.Spec : Prop :=
  ∀ n, P1792168022804531108.a n = A052984 n

end A052984

/-! ## A052984.P8275710994886555479

`1-∑[A106709(n)]`
-/

namespace A052984.P8275710994886555479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052984.P8275710994886555479

namespace A052984

/-- `1-∑[A106709(n)]` -/
def P8275710994886555479.Spec : Prop :=
  ∀ n, P8275710994886555479.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8275710994886555479.correct : P8275710994886555479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P8275710994886555479.f1, A052984.P8275710994886555479.a, A052984.P4855201715455089674.a] [A106709, A106709.P17410200362490289654.a]

end A052984

/-! ## A052984.P8396760680957372025

`∏[abs(ratio[A152594(n)])]`
-/

namespace A052984.P8396760680957372025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152594 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℚ) / (f2 n : ℚ)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A052984.P8396760680957372025

namespace A052984

/-- `∏[abs(ratio[A152594(n)])]` -/
def P8396760680957372025.Spec : Prop :=
  ∀ n, P8396760680957372025.a n = (A052984 n : ℚ)

end A052984

/-! ## A052984.P15316545443838209773

`A249581(4*n+2)`
-/

namespace A052984.P15316545443838209773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249581 (4 * n + 2)

end

end A052984.P15316545443838209773

namespace A052984

/-- `A249581(4*n+2)` -/
def P15316545443838209773.Spec : Prop :=
  ∀ n, P15316545443838209773.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15316545443838209773.correct : P15316545443838209773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P15316545443838209773.a, A052984.P4855201715455089674.a] [A249581, A249581.P18017272305484022439.a]

end A052984

/-! ## A052984.P6836896178942658276

`∑[∑[A147722(n)]]-n`
-/

namespace A052984.P6836896178942658276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A052984.P6836896178942658276

namespace A052984

/-- `∑[∑[A147722(n)]]-n` -/
def P6836896178942658276.Spec : Prop :=
  ∀ n, P6836896178942658276.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6836896178942658276.correct : P6836896178942658276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P6836896178942658276.f2, A052984.P6836896178942658276.f1, A052984.P6836896178942658276.a, A052984.P4855201715455089674.a] [A147722, A147722.P12009439855329277847.a]

end A052984

/-! ## A052984.P4217489144641547977

`∑[A079162(2*n)]+1`
-/

namespace A052984.P4217489144641547977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079162 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A052984.P4217489144641547977

namespace A052984

/-- `∑[A079162(2*n)]+1` -/
def P4217489144641547977.Spec : Prop :=
  ∀ n, P4217489144641547977.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4217489144641547977.correct : P4217489144641547977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P4217489144641547977.f1, A052984.P4217489144641547977.a, A052984.P4855201715455089674.a] [A079162, A079162.P697791653568111685.a]

end A052984

/-! ## A052984.P14650270598356369761

`∑{#}[n, C(n, #)*A104934(#)]`
-/

namespace A052984.P14650270598356369761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A104934 k

end

end A052984.P14650270598356369761

namespace A052984

/-- `∑{#}[n, C(n, #)*A104934(#)]` -/
def P14650270598356369761.Spec : Prop :=
  ∀ n, P14650270598356369761.a n = A052984 n

end A052984

/-! ## A052984.P8288792871741832118

`∑[A079162(A004277(n))]`
-/

namespace A052984.P8288792871741832118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079162 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052984.P8288792871741832118

namespace A052984

/-- `∑[A079162(A004277(n))]` -/
def P8288792871741832118.Spec : Prop :=
  ∀ n, P8288792871741832118.a n = A052984 n

end A052984

/-! ## A052984.P6982086419011351443

`A147722(n)-A106709(n)/2`
-/

namespace A052984.P6982086419011351443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147722 n : ℚ) - (A106709 n : ℚ) / 2

end

end A052984.P6982086419011351443

namespace A052984

/-- `A147722(n)-A106709(n)/2` -/
def P6982086419011351443.Spec : Prop :=
  ∀ n, P6982086419011351443.a n = (A052984 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6982086419011351443.correct : P6982086419011351443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P6982086419011351443.a, A052984.P4855201715455089674.a] [A106709, A106709.P17410200362490289654.a, A147722, A147722.P12009439855329277847.a]

end A052984

/-! ## A052984.P9861608455181666739

`A107839(n)+A106709(n)`
-/

namespace A052984.P9861608455181666739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107839 n + A106709 n

end

end A052984.P9861608455181666739

namespace A052984

/-- `A107839(n)+A106709(n)` -/
def P9861608455181666739.Spec : Prop :=
  ∀ n, P9861608455181666739.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9861608455181666739.correct : P9861608455181666739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P9861608455181666739.a, A052984.P4855201715455089674.a] [A106709, A106709.P17410200362490289654.a, A107839, A107839.P12919634097150429934.a]

end A052984

/-! ## A052984.P5502704813940876375

`A109165(2*n)+A106709(n)`
-/

namespace A052984.P5502704813940876375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109165 (2 * n) + A106709 n

end

end A052984.P5502704813940876375

namespace A052984

/-- `A109165(2*n)+A106709(n)` -/
def P5502704813940876375.Spec : Prop :=
  ∀ n, P5502704813940876375.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5502704813940876375.correct : P5502704813940876375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P5502704813940876375.a, A052984.P4855201715455089674.a] [A106709, A106709.P17410200362490289654.a, A109165, A109165.P2396744782670325972.a]

end A052984

/-! ## A052984.P16769620891408775995

`A052913(n)-A005824(2*n)`
-/

namespace A052984.P16769620891408775995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052913 n - A005824 (2 * n)

end

end A052984.P16769620891408775995

namespace A052984

/-- `A052913(n)-A005824(2*n)` -/
def P16769620891408775995.Spec : Prop :=
  ∀ n, P16769620891408775995.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16769620891408775995.correct : P16769620891408775995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P16769620891408775995.a, A052984.P4855201715455089674.a] [A005824, A005824.P4946524699460849175.a, A052913, A052913.P11197689299417475169.a]

end A052984

/-! ## A052984.P8382983186299793802

`A052913(n)+A106709(n)/2`
-/

namespace A052984.P8382983186299793802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052913 n : ℚ) + (A106709 n : ℚ) / 2

end

end A052984.P8382983186299793802

namespace A052984

/-- `A052913(n)+A106709(n)/2` -/
def P8382983186299793802.Spec : Prop :=
  ∀ n, P8382983186299793802.a n = (A052984 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8382983186299793802.correct : P8382983186299793802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P8382983186299793802.a, A052984.P4855201715455089674.a] [A052913, A052913.P11197689299417475169.a, A106709, A106709.P17410200362490289654.a]

end A052984

/-! ## A052984.P6299433485012913230

`A107839(n)-A079162(2*n)`
-/

namespace A052984.P6299433485012913230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107839 n - A079162 (2 * n)

end

end A052984.P6299433485012913230

namespace A052984

/-- `A107839(n)-A079162(2*n)` -/
def P6299433485012913230.Spec : Prop :=
  ∀ n, P6299433485012913230.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6299433485012913230.correct : P6299433485012913230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P6299433485012913230.a, A052984.P4855201715455089674.a] [A079162, A079162.P697791653568111685.a, A107839, A107839.P12919634097150429934.a]

end A052984

/-! ## A052984.P10136704239035427568

`A109165(2*n)-A079162(2*n)`
-/

namespace A052984.P10136704239035427568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109165 (2 * n) - A079162 (2 * n)

end

end A052984.P10136704239035427568

namespace A052984

/-- `A109165(2*n)-A079162(2*n)` -/
def P10136704239035427568.Spec : Prop :=
  ∀ n, P10136704239035427568.a n = A052984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10136704239035427568.correct : P10136704239035427568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052984] [A052984.P10136704239035427568.a, A052984.P4855201715455089674.a] [A079162, A079162.P697791653568111685.a, A109165, A109165.P2396744782670325972.a]

end A052984

/-!
# A052985: Expansion of ( 1-x ) / ( 1-3*x+x^2-x^3+x^4 ).

The programs for A052985, the canonical program `A052985.P12857039573240344884` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052985 has offset 0).

The definition of A052985 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x+x^2-x^3+x^4))` (program `A052985.P12857039573240344884`, by `A052985.P12857039573240344884.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052985.P12857039573240344884

`ogf((1-x)/(1-3x+x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052985

/-- `ogf((1-x)/(1-3x+x^2-x^3+x^4))` -/
def P12857039573240344884.Spec : Prop :=
  ∀ n, P12857039573240344884.a n = A052985 n

theorem P12857039573240344884.correct : P12857039573240344884.Spec := by
  intro n
  simp only [A052985]

end A052985

/-! ## A052985.P7975226430153406711

`∑[A153582(n)-A025442(A248571(n+1))]`
-/

namespace A052985.P7975226430153406711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153582 n - A025442 (A248571 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052985.P7975226430153406711

namespace A052985

/-- `∑[A153582(n)-A025442(A248571(n+1))]` -/
def P7975226430153406711.Spec : Prop :=
  ∀ n, P7975226430153406711.a n = A052985 n

end A052985

/-! ## A052985.P16639053103476381161

`A248186(floor(exp(n))+3)`
-/

namespace A052985.P16639053103476381161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248186 (⌊Real.exp (n : ℝ)⌋ + 3).toNat

end

end A052985.P16639053103476381161

namespace A052985

/-- `A248186(floor(exp(n))+3)` -/
def P16639053103476381161.Spec : Prop :=
  ∀ n, P16639053103476381161.a n = A052985 n

end A052985

/-! ## A052985.P15017936424797707867

`A209081(A024581(n))`
-/

namespace A052985.P15017936424797707867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209081 (A024581 n).toNat

end

end A052985.P15017936424797707867

namespace A052985

/-- `A209081(A024581(n))` -/
def P15017936424797707867.Spec : Prop :=
  ∀ n, P15017936424797707867.a n = A052985 n

end A052985

/-!
# A052986: Expansion of ( 1-2*x ) / ( (x-1)*(2*x^2+3*x-1) ).

The programs for A052986, the canonical program `A052986.P15090728319722470324` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052986 has offset 0).

The definition of A052986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-4x+x^2+2x^3))` (program `A052986.P15090728319722470324`, by `A052986.P15090728319722470324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052986.P15090728319722470324

`ogf((1-2x)/(1-4x+x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052986

/-- `ogf((1-2x)/(1-4x+x^2+2x^3))` -/
def P15090728319722470324.Spec : Prop :=
  ∀ n, P15090728319722470324.a n = A052986 n

theorem P15090728319722470324.correct : P15090728319722470324.Spec := by
  intro n
  simp only [A052986]

end A052986

/-! ## A052986.P14699948084180159805

`∑[2*a(n-2)+3*a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A052986.P14699948084180159805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 2) + 3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P14699948084180159805

namespace A052986

/-- `∑[2*a(n-2)+3*a(n-1)]` -/
def P14699948084180159805.Spec : Prop :=
  ∀ n, (P14699948084180159805.a n : ℤ) = A052986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14699948084180159805.correct : P14699948084180159805.Spec := by
  sequence_tactic Tactics.keepers_merged [A052986] [A052986.P14699948084180159805.f1, A052986.P14699948084180159805.a, A052986.P15090728319722470324.a] []

end A052986

/-! ## A052986.P15053316991596171540

`2*a(n-2)+3*a(n-1)-1` with `a(0)=1, a(1)=2`
-/

namespace A052986.P15053316991596171540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 2) + (3 * a (n - 1) - 1)

end

end A052986.P15053316991596171540

namespace A052986

/-- `2*a(n-2)+3*a(n-1)-1` -/
def P15053316991596171540.Spec : Prop :=
  ∀ n, P15053316991596171540.a n = A052986 n

/-- Found by the tactic `generating_function`. -/
theorem P15053316991596171540.correct : P15053316991596171540.Spec := by
  sequence_tactic Tactics.generating_function [A052986] [A052986.P15053316991596171540.a, A052986.P15090728319722470324.a] [] {numerator := [1, -2], denominator := [1, -4, 1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052986

/-! ## A052986.P12753930618344531037

`2*a(n-2)-(1-3*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A052986.P12753930618344531037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 2) - (1 - 3 * a (n - 1))

end

end A052986.P12753930618344531037

namespace A052986

/-- `2*a(n-2)-(1-3*a(n-1))` -/
def P12753930618344531037.Spec : Prop :=
  ∀ n, P12753930618344531037.a n = A052986 n

/-- Found by the tactic `generating_function`. -/
theorem P12753930618344531037.correct : P12753930618344531037.Spec := by
  sequence_tactic Tactics.generating_function [A052986] [A052986.P12753930618344531037.a, A052986.P15090728319722470324.a] [] {numerator := [1, -2], denominator := [1, -4, 1, 2], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A052986

/-! ## A052986.P13006939338998776083

`∑[2*A230269(n+1)+1]`
-/

namespace A052986.P13006939338998776083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A230269 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P13006939338998776083

namespace A052986

/-- `∑[2*A230269(n+1)+1]` -/
def P13006939338998776083.Spec : Prop :=
  ∀ n, P13006939338998776083.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13006939338998776083.correct : P13006939338998776083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P13006939338998776083.f1, A052986.P13006939338998776083.a, A052986.P15090728319722470324.a] [A230269, A230269.P10129225810490858189.a]

end A052986

/-! ## A052986.P11103992591949955662

`A007483(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052986.P11103992591949955662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007483 (n - 1) + a (n - 1)

end

end A052986.P11103992591949955662

namespace A052986

/-- `A007483(n-1)+a(n-1)` -/
def P11103992591949955662.Spec : Prop :=
  ∀ n, P11103992591949955662.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11103992591949955662.correct : P11103992591949955662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P11103992591949955662.a, A052986.P15090728319722470324.a] [A007483, A007483.P17623370902993254309.a]

end A052986

/-! ## A052986.P17833737612426534303

`A230269(n+2)+1-a(n-1)` with `a(0)=1`
-/

namespace A052986.P17833737612426534303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A230269 (n + 2) + 1 - a (n - 1)

end

end A052986.P17833737612426534303

namespace A052986

/-- `A230269(n+2)+1-a(n-1)` -/
def P17833737612426534303.Spec : Prop :=
  ∀ n, P17833737612426534303.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17833737612426534303.correct : P17833737612426534303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P17833737612426534303.a, A052986.P15090728319722470324.a] [A230269, A230269.P10129225810490858189.a]

end A052986

/-! ## A052986.P1612043082196960719

`∑[A007455(A004273(n))]`
-/

namespace A052986.P1612043082196960719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007455 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P1612043082196960719

namespace A052986

/-- `∑[A007455(A004273(n))]` -/
def P1612043082196960719.Spec : Prop :=
  ∀ n, P1612043082196960719.a n = A052986 n

end A052986

/-! ## A052986.P10965671204499355450

`∑[A007455(record[A026741(n)])]`
-/

namespace A052986.P10965671204499355450
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007455 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P10965671204499355450

namespace A052986

/-- `∑[A007455(record[A026741(n)])]` -/
def P10965671204499355450.Spec : Prop :=
  ∀ n, P10965671204499355450.a n = A052986 n

end A052986

/-! ## A052986.P15550313898045230174

`∑[A007483(val(A011782(n), 2))]`
-/

namespace A052986.P15550313898045230174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 (SequenceMachineLib.valuation (A011782 n).toNat 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P15550313898045230174

namespace A052986

/-- `∑[A007483(val(A011782(n), 2))]` -/
def P15550313898045230174.Spec : Prop :=
  ∀ n, P15550313898045230174.a n = A052986 n

end A052986

/-! ## A052986.P1807547350977869681

`∑[A206776(n)]-A007482(n)`
-/

namespace A052986.P1807547350977869681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A007482 n

end

end A052986.P1807547350977869681

namespace A052986

/-- `∑[A206776(n)]-A007482(n)` -/
def P1807547350977869681.Spec : Prop :=
  ∀ n, P1807547350977869681.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1807547350977869681.correct : P1807547350977869681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P1807547350977869681.f1, A052986.P1807547350977869681.a, A052986.P15090728319722470324.a] [A007482, A007482.P7309551570717837423.a, A206776, A206776.P2228107440392899219.a]

end A052986

/-! ## A052986.P273210743291621541

`A180144(n)-A106434(n+1)`
-/

namespace A052986.P273210743291621541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180144 n - A106434 (n + 1)

end

end A052986.P273210743291621541

namespace A052986

/-- `A180144(n)-A106434(n+1)` -/
def P273210743291621541.Spec : Prop :=
  ∀ n, P273210743291621541.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P273210743291621541.correct : P273210743291621541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P273210743291621541.a, A052986.P15090728319722470324.a] [A106434, A106434.P6872189398134955090.a, A180144, A180144.P4532584475791517493.a]

end A052986

/-! ## A052986.P13939416433627142376

`(A193653(n)+A104934(n))/2`
-/

namespace A052986.P13939416433627142376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193653 n + A104934 n : ℚ) / 2

end

end A052986.P13939416433627142376

namespace A052986

/-- `(A193653(n)+A104934(n))/2` -/
def P13939416433627142376.Spec : Prop :=
  ∀ n, P13939416433627142376.a n = (A052986 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13939416433627142376.correct : P13939416433627142376.Spec := by
  sequence_tactic Tactics.common_recurrence [A052986] [A052986.P13939416433627142376.a, A052986.P15090728319722470324.a] [A104934, A104934.P17881540940133053384.a, A193653, A193653.P16042560203958718163.a] {expansion := "canonical", numerator := [1, -2], denominator := [1, -4, 1, 2], common := [1, -4, 1, 2], part := [1, -4, 1, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -1], [1, -3, -2], [1, -1], 0, 0, []], [[0, 0, 0], [1, -4, 1, 2], [1], 0, 0, [3, 1, 2, 3]]]}

end A052986

/-! ## A052986.P18441449734085771187

`∑[A007482(n)]-A230269(n+2)`
-/

namespace A052986.P18441449734085771187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A230269 (n + 2)

end

end A052986.P18441449734085771187

namespace A052986

/-- `∑[A007482(n)]-A230269(n+2)` -/
def P18441449734085771187.Spec : Prop :=
  ∀ n, P18441449734085771187.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18441449734085771187.correct : P18441449734085771187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P18441449734085771187.f1, A052986.P18441449734085771187.a, A052986.P15090728319722470324.a] [A007482, A007482.P7309551570717837423.a, A230269, A230269.P10129225810490858189.a]

end A052986

/-! ## A052986.P11444120397648624326

`∑[2*A104934(n)-A007482(n)]`
-/

namespace A052986.P11444120397648624326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104934 n - A007482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P11444120397648624326

namespace A052986

/-- `∑[2*A104934(n)-A007482(n)]` -/
def P11444120397648624326.Spec : Prop :=
  ∀ n, P11444120397648624326.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11444120397648624326.correct : P11444120397648624326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P11444120397648624326.f1, A052986.P11444120397648624326.a, A052986.P15090728319722470324.a] [A007482, A007482.P7309551570717837423.a, A104934, A104934.P17881540940133053384.a]

end A052986

/-! ## A052986.P16809609374141175959

`A193653(n)+A230269(n+1)/2`
-/

namespace A052986.P16809609374141175959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193653 n : ℚ) + (A230269 (n + 1) : ℚ) / 2

end

end A052986.P16809609374141175959

namespace A052986

/-- `A193653(n)+A230269(n+1)/2` -/
def P16809609374141175959.Spec : Prop :=
  ∀ n, P16809609374141175959.a n = (A052986 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16809609374141175959.correct : P16809609374141175959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P16809609374141175959.a, A052986.P15090728319722470324.a] [A193653, A193653.P16042560203958718163.a, A230269, A230269.P10129225810490858189.a]

end A052986

/-! ## A052986.P11154867325316345783

`A104934(n)-A230269(n+1)/2`
-/

namespace A052986.P11154867325316345783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104934 n : ℚ) - (A230269 (n + 1) : ℚ) / 2

end

end A052986.P11154867325316345783

namespace A052986

/-- `A104934(n)-A230269(n+1)/2` -/
def P11154867325316345783.Spec : Prop :=
  ∀ n, P11154867325316345783.a n = (A052986 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11154867325316345783.correct : P11154867325316345783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P11154867325316345783.a, A052986.P15090728319722470324.a] [A104934, A104934.P17881540940133053384.a, A230269, A230269.P10129225810490858189.a]

end A052986

/-! ## A052986.P9124943994318868381

`∑[∑[A104934(n)]-A106434(n+1)]`
-/

namespace A052986.P9124943994318868381
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A106434 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P9124943994318868381

namespace A052986

/-- `∑[∑[A104934(n)]-A106434(n+1)]` -/
def P9124943994318868381.Spec : Prop :=
  ∀ n, P9124943994318868381.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9124943994318868381.correct : P9124943994318868381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P9124943994318868381.f2, A052986.P9124943994318868381.f1, A052986.P9124943994318868381.a, A052986.P15090728319722470324.a] [A104934, A104934.P17881540940133053384.a, A106434, A106434.P6872189398134955090.a]

end A052986

/-! ## A052986.P3661334245008441549

`A007482(n)+∑[A007482(n)-A055099(n)]`
-/

namespace A052986.P3661334245008441549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007482 n - A055099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007482 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052986.P3661334245008441549

namespace A052986

/-- `A007482(n)+∑[A007482(n)-A055099(n)]` -/
def P3661334245008441549.Spec : Prop :=
  ∀ n, P3661334245008441549.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3661334245008441549.correct : P3661334245008441549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P3661334245008441549.f1, A052986.P3661334245008441549.a, A052986.P15090728319722470324.a] [A007482, A007482.P7309551570717837423.a, A055099, A055099.P1268374747085315811.a]

end A052986

/-! ## A052986.P15576043658266303792

`∑[A007483(n)]+1-A007483(n)`
-/

namespace A052986.P15576043658266303792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A007483 n)

end

end A052986.P15576043658266303792

namespace A052986

/-- `∑[A007483(n)]+1-A007483(n)` -/
def P15576043658266303792.Spec : Prop :=
  ∀ n, P15576043658266303792.a n = A052986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15576043658266303792.correct : P15576043658266303792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052986] [A052986.P15576043658266303792.f1, A052986.P15576043658266303792.a, A052986.P15090728319722470324.a] [A007483, A007483.P17623370902993254309.a]

end A052986

/-!
# A052987: Expansion of (1-2x^2)/(1-2x-2x^2+2x^3).

The programs for A052987, the canonical program `A052987.P16919848120846126087` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052987 has offset 0).

The definition of A052987 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x^2)/(1-2x-2x^2+2x^3))` (program `A052987.P16919848120846126087`, by `A052987.P16919848120846126087.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052987.P16919848120846126087

`ogf((1-2x^2)/(1-2x-2x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052987

/-- `ogf((1-2x^2)/(1-2x-2x^2+2x^3))` -/
def P16919848120846126087.Spec : Prop :=
  ∀ n, P16919848120846126087.a n = A052987 n

theorem P16919848120846126087.correct : P16919848120846126087.Spec := by
  intro n
  simp only [A052987]

end A052987

/-! ## A052987.P827900301995016170

`2*(a(n-1)+a(n-2)-a(n-3))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A052987.P827900301995016170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * (a (n - 1) + (a (n - 2) - a (n - 3)))

end

end A052987.P827900301995016170

namespace A052987

/-- `2*(a(n-1)+a(n-2)-a(n-3))` -/
def P827900301995016170.Spec : Prop :=
  ∀ n, P827900301995016170.a n = A052987 n

/-- Found by the tactic `generating_function`. -/
theorem P827900301995016170.correct : P827900301995016170.Spec := by
  sequence_tactic Tactics.generating_function [A052987] [A052987.P827900301995016170.a, A052987.P16919848120846126087.a] [] {numerator := [1, 0, -2], denominator := [1, -2, -2, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052987

/-! ## A052987.P3066174023398618900

`A077937(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A052987.P3066174023398618900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077937 (n - 1) + a (n - 1)

end

end A052987.P3066174023398618900

namespace A052987

/-- `A077937(n-1)+a(n-1)` -/
def P3066174023398618900.Spec : Prop :=
  ∀ n, P3066174023398618900.a n = A052987 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3066174023398618900.correct : P3066174023398618900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052987] [A052987.P3066174023398618900.a, A052987.P16919848120846126087.a] [A077937, A077937.P12820542227121590552.a]

end A052987

/-! ## A052987.P17368480463917914734

`∑[A077937(log2(A011782(n)))]`
-/

namespace A052987.P17368480463917914734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077937 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052987.P17368480463917914734

namespace A052987

/-- `∑[A077937(log2(A011782(n)))]` -/
def P17368480463917914734.Spec : Prop :=
  ∀ n, P17368480463917914734.a n = A052987 n

end A052987

/-! ## A052987.P5069401959647350580

`∑[A077937(A004273(n)-n)]`
-/

namespace A052987.P5069401959647350580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077937 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052987.P5069401959647350580

namespace A052987

/-- `∑[A077937(A004273(n)-n)]` -/
def P5069401959647350580.Spec : Prop :=
  ∀ n, P5069401959647350580.a n = A052987 n

end A052987

/-! ## A052987.P18266477556863084212

`A052970(n+1)+A052970(n)`
-/

namespace A052987.P18266477556863084212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052970 (n + 1) + A052970 n

end

end A052987.P18266477556863084212

namespace A052987

/-- `A052970(n+1)+A052970(n)` -/
def P18266477556863084212.Spec : Prop :=
  ∀ n, P18266477556863084212.a n = A052987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18266477556863084212.correct : P18266477556863084212.Spec := by
  sequence_tactic Tactics.common_recurrence [A052987] [A052987.P18266477556863084212.a, A052987.P16919848120846126087.a] [A052970, A052970.P13105531191904458488.a] {expansion := "canonical", numerator := [1, 0, -2], denominator := [1, -2, -2, 2], common := [1, -2, -2, 2], part := [1, -2, -2, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -2, -2, 2], [1], 0, 0, []], [[1, -2], [1, -2, -2, 2], [1], 1, 0, []]]}

end A052987

/-! ## A052987.P12713768018731872424

`A107300(n)-2*A052970(n)`
-/

namespace A052987.P12713768018731872424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107300 n - 2 * A052970 n

end

end A052987.P12713768018731872424

namespace A052987

/-- `A107300(n)-2*A052970(n)` -/
def P12713768018731872424.Spec : Prop :=
  ∀ n, P12713768018731872424.a n = A052987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12713768018731872424.correct : P12713768018731872424.Spec := by
  sequence_tactic Tactics.common_recurrence [A052987] [A052987.P12713768018731872424.a, A052987.P16919848120846126087.a] [A052970, A052970.P13105531191904458488.a, A107300, A107300.P13665623543183127721.a] {expansion := "canonical", numerator := [1, 0, -2], denominator := [1, -2, -2, 2], common := [1, -2, -2, 2], part := [1, -2, -2, 2], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, -2], [1, -2, -2, 2], [1], 0, 0, []], [[0, 0, 0], [1, -2, -2, 2], [1], 0, 0, [3, 1, 2, 3]]]}

end A052987

/-! ## A052987.P14904936083365699786

`A077847(n)+1-A077937(n)`
-/

namespace A052987.P14904936083365699786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077847 n + (1 - A077937 n)

end

end A052987.P14904936083365699786

namespace A052987

/-- `A077847(n)+1-A077937(n)` -/
def P14904936083365699786.Spec : Prop :=
  ∀ n, P14904936083365699786.a n = A052987 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14904936083365699786.correct : P14904936083365699786.Spec := by
  sequence_tactic Tactics.common_recurrence [A052987] [A052987.P14904936083365699786.a, A052987.P16919848120846126087.a] [A077847, A077847.P7798576768151068918.a, A077937, A077937.P12820542227121590552.a] {expansion := "canonical", numerator := [1, 0, -2], denominator := [1, -2, -2, 2], common := [1, -5, 4, 12, -16, -4, 12, -4], part := [1, -5, 4, 12, -16, -4, 12, -4], cofactor := [1, -3, 0, 4, -2], base := 7, partial_sum := 0, terms := [[[1], [1, -3, 0, 4, -2], [1, -2, -2, 2], 0, 0, []], [[1], [1, -2, -2, 2], [1, -3, 0, 4, -2], 0, 0, []]]}

end A052987

/-! ## A052987.P1774280616481761316

`A118649(n+1)-∑[A118649(n)]`
-/

namespace A052987.P1774280616481761316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118649 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052987.P1774280616481761316

namespace A052987

/-- `A118649(n+1)-∑[A118649(n)]` -/
def P1774280616481761316.Spec : Prop :=
  ∀ n, P1774280616481761316.a n = A052987 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1774280616481761316.correct : P1774280616481761316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052987] [A052987.P1774280616481761316.f1, A052987.P1774280616481761316.a, A052987.P16919848120846126087.a] [A118649, A118649.P2542869351960560453.a]

end A052987

/-!
# A052988: Expansion of (1-x^2)/(1-2x-2x^2+x^3+x^4).

The programs for A052988, the canonical program `A052988.P8547637396310067697` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052988 has offset 0).

The definition of A052988 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-2x-2x^2+x^3+x^4))` (program `A052988.P8547637396310067697`, by `A052988.P8547637396310067697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052988.P8547637396310067697

`ogf((1-x^2)/(1-2x-2x^2+x^3+x^4))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052988

/-- `ogf((1-x^2)/(1-2x-2x^2+x^3+x^4))` -/
def P8547637396310067697.Spec : Prop :=
  ∀ n, P8547637396310067697.a n = A052988 n

theorem P8547637396310067697.correct : P8547637396310067697.Spec := by
  intro n
  simp only [A052988]

end A052988

/-! ## A052988.P13672698970939922914

`A052960(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A052988.P13672698970939922914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052960 (n + 1) - a (n - 1)

end

end A052988.P13672698970939922914

namespace A052988

/-- `A052960(n+1)-a(n-1)` -/
def P13672698970939922914.Spec : Prop :=
  ∀ n, P13672698970939922914.a n = A052988 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13672698970939922914.correct : P13672698970939922914.Spec := by
  sequence_tactic Tactics.window7_closers_references [A052988] [A052988.P13672698970939922914.a, A052988.P8547637396310067697.a] [A052960, A052960.P13713803081637027407.a]

end A052988

/-! ## A052988.P15583348619573554428

`record[A052960(n-1)-a(n-1)]` with `a(0)=1`
-/

namespace A052988.P15583348619573554428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A052960 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052988.P15583348619573554428

namespace A052988

/-- `record[A052960(n-1)-a(n-1)]` -/
def P15583348619573554428.Spec : Prop :=
  ∀ n, P15583348619573554428.a n = A052988 n

end A052988

/-! ## A052988.P4769861048688950910

`A004396(A004396(2*a(n-2)+5*a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A052988.P4769861048688950910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A004396 (A004396 (2 * a (n - 2) + 5 * a (n - 1)).toNat).toNat

end

end A052988.P4769861048688950910

namespace A052988

/-- `A004396(A004396(2*a(n-2)+5*a(n-1)))` -/
def P4769861048688950910.Spec : Prop :=
  ∀ n, P4769861048688950910.a n = A052988 n

end A052988

/-! ## A052988.P1229228697326921697

`A057367(A057367(n)+7*a(n-1))` with `a(0)=1`
-/

namespace A052988.P1229228697326921697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057367 (A057367 n + 7 * a (n - 1)).toNat

end

end A052988.P1229228697326921697

namespace A052988

/-- `A057367(A057367(n)+7*a(n-1))` -/
def P1229228697326921697.Spec : Prop :=
  ∀ n, P1229228697326921697.a n = A052988 n

end A052988

/-!
# A052989: Expansion of ( 1-x ) / ( 1-x-x^2-x^4+x^5 ).

The programs for A052989, the canonical program `A052989.P2439467919819327948` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052989 has offset 0).

The definition of A052989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-x-x^2-x^4+x^5))` (program `A052989.P2439467919819327948`, by `A052989.P2439467919819327948.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052989.P2439467919819327948

`ogf((1-x)/(1-x-x^2-x^4+x^5))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052989

/-- `ogf((1-x)/(1-x-x^2-x^4+x^5))` -/
def P2439467919819327948.Spec : Prop :=
  ∀ n, P2439467919819327948.a n = A052989 n

theorem P2439467919819327948.correct : P2439467919819327948.Spec := by
  intro n
  simp only [A052989]

end A052989

/-!
# A052990: Expansion of ( 1-x ) / ( 1-4*x-x^2+2*x^3 ).

The programs for A052990, the canonical program `A052990.P8746956581214034191` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052990 has offset 0).

The definition of A052990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-4x-x^2+2x^3))` (program `A052990.P8746956581214034191`, by `A052990.P8746956581214034191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052990.P8746956581214034191

`ogf((1-x)/(1-4x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052990

/-- `ogf((1-x)/(1-4x-x^2+2x^3))` -/
def P8746956581214034191.Spec : Prop :=
  ∀ n, P8746956581214034191.a n = A052990 n

theorem P8746956581214034191.correct : P8746956581214034191.Spec := by
  intro n
  simp only [A052990]

end A052990

/-! ## A052990.P7565417649706883215

`4*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=13`
-/

namespace A052990.P7565417649706883215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 13] fun n a =>
  4 * a (n - 1) + (a (n - 2) - 2 * a (n - 3))

end

end A052990.P7565417649706883215

namespace A052990

/-- `4*a(n-1)+a(n-2)-2*a(n-3)` -/
def P7565417649706883215.Spec : Prop :=
  ∀ n, P7565417649706883215.a n = A052990 n

/-- Found by the tactic `generating_function`. -/
theorem P7565417649706883215.correct : P7565417649706883215.Spec := by
  sequence_tactic Tactics.generating_function [A052990] [A052990.P7565417649706883215.a, A052990.P8746956581214034191.a] [] {numerator := [1, -1], denominator := [1, -4, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052990

/-! ## A052990.P7644850414674469073

`A005408(∑[A301951(∑[n+2]-1)])`
-/

namespace A052990.P7644850414674469073
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301951 (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A052990.P7644850414674469073

namespace A052990

/-- `A005408(∑[A301951(∑[n+2]-1)])` -/
def P7644850414674469073.Spec : Prop :=
  ∀ n, P7644850414674469073.a n = A052990 n

end A052990

/-!
# A052991: Expansion of (1-x-x^2)/(1-3x-x^2).

The programs for A052991, the canonical program `A052991.P5908690221082229812` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052991 has offset 0).

The definition of A052991 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-x^2)/(1-3x-x^2))` (program `A052991.P5908690221082229812`, by `A052991.P5908690221082229812.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052991.P5908690221082229812

`ogf((1-x-x^2)/(1-3x-x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052991

/-- `ogf((1-x-x^2)/(1-3x-x^2))` -/
def P5908690221082229812.Spec : Prop :=
  ∀ n, P5908690221082229812.a n = A052991 n

theorem P5908690221082229812.correct : P5908690221082229812.Spec := by
  intro n
  simp only [A052991]

end A052991

/-! ## A052991.P12516040657857651670

`∑{#}[n, A155161(C(n+1, 2)+#)*2^#]`
-/

namespace A052991.P12516040657857651670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A155161 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A052991.P12516040657857651670

namespace A052991

/-- `∑{#}[n, A155161(C(n+1, 2)+#)*2^#]` -/
def P12516040657857651670.Spec : Prop :=
  ∀ n, P12516040657857651670.a n = A052991 n

end A052991

/-! ## A052991.P13402974943539066456

`3*a(n-1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052991.P13402974943539066456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 * a (n - 1) + a (n - 2)

end

end A052991.P13402974943539066456

namespace A052991

/-- `3*a(n-1)+a(n-2)` -/
def P13402974943539066456.Spec : Prop :=
  ∀ n, (P13402974943539066456.a n : ℤ) = A052991 n

/-- Found by the tactic `generating_function`. -/
theorem P13402974943539066456.correct : P13402974943539066456.Spec := by
  sequence_tactic Tactics.generating_function [A052991] [A052991.P13402974943539066456.a, A052991.P5908690221082229812.a] [] {numerator := [1, -1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052991

/-! ## A052991.P11293914705077226279

`3*a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=2, a(2)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A052991.P11293914705077226279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 * a (n - 1) - (-a (n - 2))

end

end A052991.P11293914705077226279

namespace A052991

/-- `3*a(n-1)-floor(-a(n-2))` -/
def P11293914705077226279.Spec : Prop :=
  ∀ n, P11293914705077226279.a n = A052991 n

/-- Found by the tactic `generating_function`. -/
theorem P11293914705077226279.correct : P11293914705077226279.Spec := by
  sequence_tactic Tactics.generating_function [A052991] [A052991.P11293914705077226279.a, A052991.P5908690221082229812.a] [] {numerator := [1, -1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052991

/-! ## A052991.P8453451351582965680

`or(1, a(n-2))-(1-3*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A052991.P8453451351582965680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.lor 1 (a (n - 2)) - (1 - 3 * a (n - 1))

end

end A052991.P8453451351582965680

namespace A052991

/-- `or(1, a(n-2))-(1-3*a(n-1))` -/
def P8453451351582965680.Spec : Prop :=
  ∀ n, P8453451351582965680.a n = A052991 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P8453451351582965680.correct : P8453451351582965680.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052991] [A052991.P8453451351582965680.a, A052991.P5908690221082229812.a] []

end A052991

/-! ## A052991.P10408025600365300905

`3-(3*(1-a(n-1))-a(n-2))` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052991.P10408025600365300905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 - (3 * (1 - a (n - 1)) - a (n - 2))

end

end A052991.P10408025600365300905

namespace A052991

/-- `3-(3*(1-a(n-1))-a(n-2))` -/
def P10408025600365300905.Spec : Prop :=
  ∀ n, P10408025600365300905.a n = A052991 n

/-- Found by the tactic `generating_function`. -/
theorem P10408025600365300905.correct : P10408025600365300905.Spec := by
  sequence_tactic Tactics.generating_function [A052991] [A052991.P10408025600365300905.a, A052991.P5908690221082229812.a] [] {numerator := [1, -1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052991

/-! ## A052991.P5570117849555669286

`a(n-2)+a(n-1)/(1-2/3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052991.P5570117849555669286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 2) + a (n - 1) / (1 - (2 : ℚ) / 3)

end

end A052991.P5570117849555669286

namespace A052991

/-- `a(n-2)+a(n-1)/(1-2/3)` -/
def P5570117849555669286.Spec : Prop :=
  ∀ n, P5570117849555669286.a n = (A052991 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5570117849555669286.correct : P5570117849555669286.Spec := by
  sequence_tactic Tactics.generating_function [A052991] [A052991.P5570117849555669286.a, A052991.P5908690221082229812.a] [] {numerator := [1, -1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052991

/-! ## A052991.P9968486863008590040

`a(n-1)+a(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A052991.P9968486863008590040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + a (n - 2)))

end

end A052991.P9968486863008590040

namespace A052991

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-2)` -/
def P9968486863008590040.Spec : Prop :=
  ∀ n, (P9968486863008590040.a n : ℤ) = A052991 n

/-- Found by the tactic `generating_function`. -/
theorem P9968486863008590040.correct : P9968486863008590040.Spec := by
  sequence_tactic Tactics.generating_function [A052991] [A052991.P9968486863008590040.a, A052991.P5908690221082229812.a] [] {numerator := [1, -1, -1], denominator := [1, -3, -1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052991

/-! ## A052991.P17630787461735320206

`A305889(A004277(n)+1)`
-/

namespace A052991.P17630787461735320206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305889 (A004277 n + 1).toNat

end

end A052991.P17630787461735320206

namespace A052991

/-- `A305889(A004277(n)+1)` -/
def P17630787461735320206.Spec : Prop :=
  ∀ n, P17630787461735320206.a n = A052991 n

end A052991

/-! ## A052991.P137775467612257594

`A000007(n)+2*A006190(n)`
-/

namespace A052991.P137775467612257594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A006190 n

end

end A052991.P137775467612257594

namespace A052991

/-- `A000007(n)+2*A006190(n)` -/
def P137775467612257594.Spec : Prop :=
  ∀ n, P137775467612257594.a n = A052991 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P137775467612257594.correct : P137775467612257594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052991] [A052991.P137775467612257594.a, A052991.P5908690221082229812.a] [A000007, A000007.P6599383543502402472.a, A006190, A006190.P12879276129277905653.a]

end A052991

/-! ## A052991.P17817869156057768031

`gcd(C(2, A305889(2*n)), A305889(2*n+1))`
-/

namespace A052991.P17817869156057768031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose 2 (A305889 (2 * n)).toNat : ℤ) (A305889 (2 * n + 1))

end

end A052991.P17817869156057768031

namespace A052991

/-- `gcd(C(2, A305889(2*n)), A305889(2*n+1))` -/
def P17817869156057768031.Spec : Prop :=
  ∀ n, (P17817869156057768031.a n : ℤ) = A052991 n

end A052991

/-! ## A052991.P18128611906127574092

`A006190(n)+A006190(A028310(n))`
-/

namespace A052991.P18128611906127574092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 n + A006190 (A028310 n).toNat

end

end A052991.P18128611906127574092

namespace A052991

/-- `A006190(n)+A006190(A028310(n))` -/
def P18128611906127574092.Spec : Prop :=
  ∀ n, P18128611906127574092.a n = A052991 n

end A052991

/-! ## A052991.P10507438016782057425

`A006190(A000007(n)+n)+A006190(n)`
-/

namespace A052991.P10507438016782057425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 (A000007 n + (n : ℤ)).toNat + A006190 n

end

end A052991.P10507438016782057425

namespace A052991

/-- `A006190(A000007(n)+n)+A006190(n)` -/
def P10507438016782057425.Spec : Prop :=
  ∀ n, P10507438016782057425.a n = A052991 n

end A052991

/-! ## A052991.P17064920077565839108

`A006190(A004277(n)-n)+A006190(n)`
-/

namespace A052991.P17064920077565839108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006190 (A004277 n - (n : ℤ)).toNat + A006190 n

end

end A052991.P17064920077565839108

namespace A052991

/-- `A006190(A004277(n)-n)+A006190(n)` -/
def P17064920077565839108.Spec : Prop :=
  ∀ n, P17064920077565839108.a n = A052991 n

end A052991

/-! ## A052991.P4412720145633740524

`A305889(2*n+1)+C(A305889(n+1), A305889(2*n+1))`
-/

namespace A052991.P4412720145633740524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305889 (2 * n + 1) + (Nat.choose (A305889 (n + 1)).toNat (A305889 (2 * n + 1)).toNat : ℤ)

end

end A052991.P4412720145633740524

namespace A052991

/-- `A305889(2*n+1)+C(A305889(n+1), A305889(2*n+1))` -/
def P4412720145633740524.Spec : Prop :=
  ∀ n, P4412720145633740524.a n = A052991 n

end A052991

/-! ## A052991.P10655811925296177037

`A052906(n)-A006190(n)`
-/

namespace A052991.P10655811925296177037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052906 n - A006190 n

end

end A052991.P10655811925296177037

namespace A052991

/-- `A052906(n)-A006190(n)` -/
def P10655811925296177037.Spec : Prop :=
  ∀ n, P10655811925296177037.a n = A052991 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10655811925296177037.correct : P10655811925296177037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052991] [A052991.P10655811925296177037.a, A052991.P5908690221082229812.a] [A006190, A006190.P12879276129277905653.a, A052906, A052906.P6195429938666532701.a]

end A052991

/-! ## A052991.P14645817322682472640

`A052906(n)-A305889(2*n)`
-/

namespace A052991.P14645817322682472640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052906 n - A305889 (2 * n)

end

end A052991.P14645817322682472640

namespace A052991

/-- `A052906(n)-A305889(2*n)` -/
def P14645817322682472640.Spec : Prop :=
  ∀ n, P14645817322682472640.a n = A052991 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14645817322682472640.correct : P14645817322682472640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052991] [A052991.P14645817322682472640.a, A052991.P5908690221082229812.a] [A052906, A052906.P6195429938666532701.a, A305889, A305889.P11568633504903886497.a]

end A052991

/-!
# A052992: Expansion of 1/((1 - x)*(1 - 2*x)*(1 + 2*x)).

The programs for A052992, the canonical program `A052992.P16930724636165562146` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052992 has offset 0).

The definition of A052992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-4x^2+4x^3))` (program `A052992.P16930724636165562146`, by `A052992.P16930724636165562146.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052992.P16930724636165562146

`ogf(1/(1-x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052992

/-- `ogf(1/(1-x-4x^2+4x^3))` -/
def P16930724636165562146.Spec : Prop :=
  ∀ n, P16930724636165562146.a n = A052992 n

theorem P16930724636165562146.correct : P16930724636165562146.Spec := by
  intro n
  simp only [A052992]

end A052992

/-! ## A052992.P12541895773689884373

`(4^(1+floor(n/2))-1)/3`
-/

namespace A052992.P12541895773689884373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 : ℚ) ^ (1 + ⌊(n : ℚ) / 2⌋ : ℤ) - 1) / 3

end

end A052992.P12541895773689884373

namespace A052992

/-- `(4^(1+floor(n/2))-1)/3` -/
def P12541895773689884373.Spec : Prop :=
  ∀ n, P12541895773689884373.a n = (A052992 n : ℚ)

end A052992

/-! ## A052992.P15872767835294399398

`a(n-1)+4*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A052992.P15872767835294399398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)

end

end A052992.P15872767835294399398

namespace A052992

/-- `a(n-1)+4*a(n-2)-4*a(n-3)` -/
def P15872767835294399398.Spec : Prop :=
  ∀ n, P15872767835294399398.a n = A052992 n

/-- Found by the tactic `generating_function`. -/
theorem P15872767835294399398.correct : P15872767835294399398.Spec := by
  sequence_tactic Tactics.generating_function [A052992] [A052992.P15872767835294399398.a, A052992.P16930724636165562146.a] [] {numerator := [1], denominator := [1, -1, -4, 4], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052992

/-! ## A052992.P4708176763320105133

`∑[ogf(1/(1-4x^2))]`
-/

namespace A052992.P4708176763320105133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P4708176763320105133

namespace A052992

/-- `∑[ogf(1/(1-4x^2))]` -/
def P4708176763320105133.Spec : Prop :=
  ∀ n, P4708176763320105133.a n = A052992 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4708176763320105133.correct : P4708176763320105133.Spec := by
  sequence_tactic Tactics.common_recurrence [A052992] [A052992.P4708176763320105133.f1, A052992.P4708176763320105133.a, A052992.P16930724636165562146.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -1, -4, 4], common := [1, -1, -4, 4], part := [1, 0, -4], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, 0, -4], [1], 0, 0, []]]}

end A052992

/-! ## A052992.P3579027979744280485

`∑[and(2, gcd(2, n))^n]`
-/

namespace A052992.P3579027979744280485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Nat.gcd 2 n) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P3579027979744280485

namespace A052992

/-- `∑[and(2, gcd(2, n))^n]` -/
def P3579027979744280485.Spec : Prop :=
  ∀ n, (P3579027979744280485.a n : ℤ) = A052992 n

end A052992

/-! ## A052992.P9703994464271268686

`∑{#}[floor(n/2), 4^#]`
-/

namespace A052992.P9703994464271268686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 4 ^ k

end

end A052992.P9703994464271268686

namespace A052992

/-- `∑{#}[floor(n/2), 4^#]` -/
def P9703994464271268686.Spec : Prop :=
  ∀ n, (P9703994464271268686.a n : ℤ) = A052992 n

end A052992

/-! ## A052992.P17196492628288594828

`∑[4*a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A052992.P17196492628288594828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  4 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P17196492628288594828

namespace A052992

/-- `∑[4*a(n-2)]` -/
def P17196492628288594828.Spec : Prop :=
  ∀ n, (P17196492628288594828.a n : ℤ) = A052992 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17196492628288594828.correct : P17196492628288594828.Spec := by
  sequence_tactic Tactics.keepers_merged [A052992] [A052992.P17196492628288594828.f1, A052992.P17196492628288594828.a, A052992.P16930724636165562146.a] []

end A052992

/-! ## A052992.P5403850757067372042

`1+4*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052992.P5403850757067372042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + 4 * a (n - 2)

end

end A052992.P5403850757067372042

namespace A052992

/-- `1+4*a(n-2)` -/
def P5403850757067372042.Spec : Prop :=
  ∀ n, (P5403850757067372042.a n : ℤ) = A052992 n

/-- Found by the tactic `generating_function`. -/
theorem P5403850757067372042.correct : P5403850757067372042.Spec := by
  sequence_tactic Tactics.generating_function [A052992] [A052992.P5403850757067372042.a, A052992.P16930724636165562146.a] [] {numerator := [1], denominator := [1, -1, -4, 4], expansion := "canonical", seeds := 2, shifts := [2], features := []}

end A052992

/-! ## A052992.P5620291227128259815

`lcm(4, a(n-2))+1` with `a(0)=1, a(1)=1`
-/

namespace A052992.P5620291227128259815
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lcm 4 (a (n - 2)) + 1

end

end A052992.P5620291227128259815

namespace A052992

/-- `lcm(4, a(n-2))+1` -/
def P5620291227128259815.Spec : Prop :=
  ∀ n, (P5620291227128259815.a n : ℤ) = A052992 n

end A052992

/-! ## A052992.P16038482278137096946

`or(1, 4*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A052992.P16038482278137096946
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lor 1 (4 * a (n - 2))

end

end A052992.P16038482278137096946

namespace A052992

/-- `or(1, 4*a(n-2))` -/
def P16038482278137096946.Spec : Prop :=
  ∀ n, (P16038482278137096946.a n : ℤ) = A052992 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P16038482278137096946.correct : P16038482278137096946.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052992] [A052992.P16038482278137096946.a, A052992.P16930724636165562146.a] []

end A052992

/-! ## A052992.P7527288754065697282

`xor(1, 4*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A052992.P7527288754065697282
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.xor 1 (4 * a (n - 2))

end

end A052992.P7527288754065697282

namespace A052992

/-- `xor(1, 4*a(n-2))` -/
def P7527288754065697282.Spec : Prop :=
  ∀ n, (P7527288754065697282.a n : ℤ) = A052992 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P7527288754065697282.correct : P7527288754065697282.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052992] [A052992.P7527288754065697282.a, A052992.P16930724636165562146.a] []

end A052992

/-! ## A052992.P2896095905621401935

`∑[(2*and(1, n+1))^n]`
-/

namespace A052992.P2896095905621401935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land 1 (n + 1)) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P2896095905621401935

namespace A052992

/-- `∑[(2*and(1, n+1))^n]` -/
def P2896095905621401935.Spec : Prop :=
  ∀ n, (P2896095905621401935.a n : ℤ) = A052992 n

end A052992

/-! ## A052992.P10686686368864288199

`∑[(2-gcd(4, 2*n))^n]`
-/

namespace A052992.P10686686368864288199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.gcd 4 (2 * n) : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P10686686368864288199

namespace A052992

/-- `∑[(2-gcd(4, 2*n))^n]` -/
def P10686686368864288199.Spec : Prop :=
  ∀ n, P10686686368864288199.a n = A052992 n

end A052992

/-! ## A052992.P17349464790263179565

`∑[2^n*and(1, n-1)]`
-/

namespace A052992.P17349464790263179565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * Int.land 1 ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P17349464790263179565

namespace A052992

/-- `∑[2^n*and(1, n-1)]` -/
def P17349464790263179565.Spec : Prop :=
  ∀ n, P17349464790263179565.a n = A052992 n

end A052992

/-! ## A052992.P2501073084056845352

`∑[and(2, n-1+n)^n]`
-/

namespace A052992.P2501073084056845352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 ((n : ℤ) - 1 + (n : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P2501073084056845352

namespace A052992

/-- `∑[and(2, n-1+n)^n]` -/
def P2501073084056845352.Spec : Prop :=
  ∀ n, P2501073084056845352.a n = A052992 n

end A052992

/-! ## A052992.P13324026345079876700

`∑[(xor(1, n-1)-n)^n]`
-/

namespace A052992.P13324026345079876700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.xor 1 ((n : ℤ) - 1) - (n : ℤ)) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P13324026345079876700

namespace A052992

/-- `∑[(xor(1, n-1)-n)^n]` -/
def P13324026345079876700.Spec : Prop :=
  ∀ n, P13324026345079876700.a n = A052992 n

end A052992

/-! ## A052992.P1743793904928073968

`∑[∑[-a(n-1)]^n]` with `a(0)=2`
-/

namespace A052992.P1743793904928073968
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  -f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P1743793904928073968

namespace A052992

/-- `∑[∑[-a(n-1)]^n]` -/
def P1743793904928073968.Spec : Prop :=
  ∀ n, P1743793904928073968.a n = A052992 n

end A052992

/-! ## A052992.P6522789659324494814

`∑[∑[floor(a(n-2))]^n]` with `a(0)=2, a(1)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A052992.P6522789659324494814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, -2] fun n f2 =>
  f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P6522789659324494814

namespace A052992

/-- `∑[∑[floor(a(n-2))]^n]` -/
def P6522789659324494814.Spec : Prop :=
  ∀ n, P6522789659324494814.a n = A052992 n

end A052992

/-! ## A052992.P12435601530304219365

`5-4*(1-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A052992.P12435601530304219365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  5 - 4 * (1 - a (n - 2))

end

end A052992.P12435601530304219365

namespace A052992

/-- `5-4*(1-a(n-2))` -/
def P12435601530304219365.Spec : Prop :=
  ∀ n, P12435601530304219365.a n = A052992 n

/-- Found by the tactic `generating_function`. -/
theorem P12435601530304219365.correct : P12435601530304219365.Spec := by
  sequence_tactic Tactics.generating_function [A052992] [A052992.P12435601530304219365.a, A052992.P16930724636165562146.a] [] {numerator := [1], denominator := [1, -1, -4, 4], expansion := "canonical", seeds := 2, shifts := [2], features := []}

end A052992

/-! ## A052992.P13789067458932878746

`∑[a(n-2)/(1/2)²]` with `a(0)=1, a(1)=0`
-/

namespace A052992.P13789067458932878746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052992.P13789067458932878746

namespace A052992

/-- `∑[a(n-2)/(1/2)²]` -/
def P13789067458932878746.Spec : Prop :=
  ∀ n, P13789067458932878746.a n = (A052992 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13789067458932878746.correct : P13789067458932878746.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052992] [A052992.P13789067458932878746.f1, A052992.P13789067458932878746.a, A052992.P16930724636165562146.a] []

end A052992

/-!
# A052993: a(n) = a(n-1) + 3*a(n-2) - 3*a(n-3), with a(0)=a(1)=1, a(2)=4.

The programs for A052993, the canonical program `A052993.P1360707438407566205` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052993 has offset 0).

The definition of A052993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-3*a(n-3)` (program `A052993.P1360707438407566205`, by `A052993.P1360707438407566205.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052993.P3183977465763371545

`ogf(1/(1-x-3x^2+3x^3))`
-/

namespace A052993.P3183977465763371545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -3, 3] n

end

end A052993.P3183977465763371545

namespace A052993

/-- `ogf(1/(1-x-3x^2+3x^3))` -/
def P3183977465763371545.Spec : Prop :=
  ∀ n, P3183977465763371545.a n = A052993 n

/-- Found by the tactic `generating_function`. -/
theorem P3183977465763371545.correct : P3183977465763371545.Spec := by
  sequence_tactic Tactics.generating_function [A052993] [A052993.P3183977465763371545.a, A052993.P1360707438407566205.a] [] {numerator := [1], denominator := [1, -1, -3, 3], expansion := "program", seeds := 3, shifts := [1, 2, 3], features := []}

end A052993

/-! ## A052993.P14679933648616399537

`(3^(1+floor(n/2))-1)/2`
-/

namespace A052993.P14679933648616399537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 : ℚ) ^ (1 + ⌊(n : ℚ) / 2⌋ : ℤ) - 1) / 2

end

end A052993.P14679933648616399537

namespace A052993

/-- `(3^(1+floor(n/2))-1)/2` -/
def P14679933648616399537.Spec : Prop :=
  ∀ n, P14679933648616399537.a n = (A052993 n : ℚ)

end A052993

/-! ## A052993.P1360707438407566205

`a(n-1)+3*a(n-2)-3*a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052993

/-- `a(n-1)+3*a(n-2)-3*a(n-3)` -/
def P1360707438407566205.Spec : Prop :=
  ∀ n, P1360707438407566205.a n = A052993 n

theorem P1360707438407566205.correct : P1360707438407566205.Spec := by
  intro n
  simp only [A052993]

end A052993

/-! ## A052993.P1719068276806905337

`∑[ogf(1/(1-3x^2))]`
-/

namespace A052993.P1719068276806905337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052993.P1719068276806905337

namespace A052993

/-- `∑[ogf(1/(1-3x^2))]` -/
def P1719068276806905337.Spec : Prop :=
  ∀ n, P1719068276806905337.a n = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1719068276806905337.correct : P1719068276806905337.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P1719068276806905337.f1, A052993.P1719068276806905337.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P5701362109381065768

`∑{#}[floor(n/2), 3^#]`
-/

namespace A052993.P5701362109381065768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 3 ^ k

end

end A052993.P5701362109381065768

namespace A052993

/-- `∑{#}[floor(n/2), 3^#]` -/
def P5701362109381065768.Spec : Prop :=
  ∀ n, (P5701362109381065768.a n : ℤ) = A052993 n

end A052993

/-! ## A052993.P5060190656143189154

`∑[3*a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A052993.P5060190656143189154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  3 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052993.P5060190656143189154

namespace A052993

/-- `∑[3*a(n-2)]` -/
def P5060190656143189154.Spec : Prop :=
  ∀ n, (P5060190656143189154.a n : ℤ) = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5060190656143189154.correct : P5060190656143189154.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P5060190656143189154.f1, A052993.P5060190656143189154.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P91058537058283798

`3*a(n-2)+1` with `a(0)=1, a(1)=1`
-/

namespace A052993.P91058537058283798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * a (n - 2) + 1

end

end A052993.P91058537058283798

namespace A052993

/-- `3*a(n-2)+1` -/
def P91058537058283798.Spec : Prop :=
  ∀ n, (P91058537058283798.a n : ℤ) = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P91058537058283798.correct : P91058537058283798.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P91058537058283798.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P14164109954403152305

`lcm(3, a(n-2))+1` with `a(0)=1, a(1)=1`
-/

namespace A052993.P14164109954403152305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lcm 3 (a (n - 2)) + 1

end

end A052993.P14164109954403152305

namespace A052993

/-- `lcm(3, a(n-2))+1` -/
def P14164109954403152305.Spec : Prop :=
  ∀ n, (P14164109954403152305.a n : ℤ) = A052993 n

end A052993

/-! ## A052993.P10159712820881334081

`4-3*(1-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A052993.P10159712820881334081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 - 3 * (1 - a (n - 2))

end

end A052993.P10159712820881334081

namespace A052993

/-- `4-3*(1-a(n-2))` -/
def P10159712820881334081.Spec : Prop :=
  ∀ n, P10159712820881334081.a n = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10159712820881334081.correct : P10159712820881334081.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P10159712820881334081.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P12283781686142213335

`∑[a(n-2)/(1-2/3)]` with `a(0)=1, a(1)=0`
-/

namespace A052993.P12283781686142213335
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) / (1 - (2 : ℚ) / 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052993.P12283781686142213335

namespace A052993

/-- `∑[a(n-2)/(1-2/3)]` -/
def P12283781686142213335.Spec : Prop :=
  ∀ n, P12283781686142213335.a n = (A052993 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12283781686142213335.correct : P12283781686142213335.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052993] [A052993.P12283781686142213335.f1, A052993.P12283781686142213335.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P1283149901284373327

`a(n-2)/(1-2/3)+1` with `a(0)=1, a(1)=1`
-/

namespace A052993.P1283149901284373327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) / (1 - (2 : ℚ) / 3) + 1

end

end A052993.P1283149901284373327

namespace A052993

/-- `a(n-2)/(1-2/3)+1` -/
def P1283149901284373327.Spec : Prop :=
  ∀ n, P1283149901284373327.a n = (A052993 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1283149901284373327.correct : P1283149901284373327.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052993] [A052993.P1283149901284373327.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P9198294025040140874

`1-a(n-2)/(2/3-1)` with `a(0)=1, a(1)=1`
-/

namespace A052993.P9198294025040140874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - a (n - 2) / ((2 : ℚ) / 3 - 1)

end

end A052993.P9198294025040140874

namespace A052993

/-- `1-a(n-2)/(2/3-1)` -/
def P9198294025040140874.Spec : Prop :=
  ∀ n, P9198294025040140874.a n = (A052993 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9198294025040140874.correct : P9198294025040140874.Spec := by
  sequence_tactic Tactics.offset_window_closers [A052993] [A052993.P9198294025040140874.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P9538404198368784864

`∏[4-a(n-1)]+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052993.P9538404198368784864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A052993.P9538404198368784864

namespace A052993

/-- `∏[4-a(n-1)]+a(n-2)` -/
def P9538404198368784864.Spec : Prop :=
  ∀ n, P9538404198368784864.a n = A052993 n

end A052993

/-! ## A052993.P11681333595267836158

`∑[a(n-2)+a(n-2)+a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A052993.P11681333595267836158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052993.P11681333595267836158

namespace A052993

/-- `∑[a(n-2)+a(n-2)+a(n-2)]` -/
def P11681333595267836158.Spec : Prop :=
  ∀ n, (P11681333595267836158.a n : ℤ) = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11681333595267836158.correct : P11681333595267836158.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P11681333595267836158.f1, A052993.P11681333595267836158.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P17860885854923117103

`a(n-2)+1+a(n-2)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A052993.P17860885854923117103
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + 1 + (a (n - 2) + a (n - 2))

end

end A052993.P17860885854923117103

namespace A052993

/-- `a(n-2)+1+a(n-2)+a(n-2)` -/
def P17860885854923117103.Spec : Prop :=
  ∀ n, (P17860885854923117103.a n : ℤ) = A052993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17860885854923117103.correct : P17860885854923117103.Spec := by
  sequence_tactic Tactics.keepers_merged [A052993] [A052993.P17860885854923117103.a, A052993.P1360707438407566205.a] []

end A052993

/-! ## A052993.P1683096132725272541

`∑[A254006(n)]`
-/

namespace A052993.P1683096132725272541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052993.P1683096132725272541

namespace A052993

/-- `∑[A254006(n)]` -/
def P1683096132725272541.Spec : Prop :=
  ∀ n, P1683096132725272541.a n = A052993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1683096132725272541.correct : P1683096132725272541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052993] [A052993.P1683096132725272541.f1, A052993.P1683096132725272541.a, A052993.P1360707438407566205.a] [A254006, A254006.P8582869198979241148.a]

end A052993

/-! ## A052993.P6609504377127620044

`A048328(or(1, n))`
-/

namespace A052993.P6609504377127620044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048328 (Nat.lor 1 n)

end

end A052993.P6609504377127620044

namespace A052993

/-- `A048328(or(1, n))` -/
def P6609504377127620044.Spec : Prop :=
  ∀ n, P6609504377127620044.a n = A052993 n

end A052993

/-! ## A052993.P9467884788480731985

`A120463(or(1, n))`
-/

namespace A052993.P9467884788480731985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120463 (Nat.lor 1 n)

end

end A052993.P9467884788480731985

namespace A052993

/-- `A120463(or(1, n))` -/
def P9467884788480731985.Spec : Prop :=
  ∀ n, P9467884788480731985.a n = A052993 n

end A052993

/-! ## A052993.P14993739574610992366

`A232801(or(1, n)+1)`
-/

namespace A052993.P14993739574610992366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232801 (Nat.lor 1 n + 1)

end

end A052993.P14993739574610992366

namespace A052993

/-- `A232801(or(1, n)+1)` -/
def P14993739574610992366.Spec : Prop :=
  ∀ n, P14993739574610992366.a n = A052993 n

end A052993

/-! ## A052993.P16834472368911945135

`A003462(∑[char[2*n]])`
-/

namespace A052993.P16834472368911945135
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A052993.P16834472368911945135

namespace A052993

/-- `A003462(∑[char[2*n]])` -/
def P16834472368911945135.Spec : Prop :=
  ∀ n, P16834472368911945135.a n = A052993 n

end A052993

/-!
# A052994: Expansion of 2x(1-x)/(1-2x-x^2+x^3).

The programs for A052994, the canonical program `A052994.P13708226293346517540` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052994 has offset 0).

The definition of A052994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x-2x^2)/(1-2x-x^2+x^3))` (program `A052994.P13708226293346517540`, by `A052994.P13708226293346517540.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052994.P13708226293346517540

`ogf((2x-2x^2)/(1-2x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052994

/-- `ogf((2x-2x^2)/(1-2x-x^2+x^3))` -/
def P13708226293346517540.Spec : Prop :=
  ∀ n, P13708226293346517540.a n = A052994 n

theorem P13708226293346517540.correct : P13708226293346517540.Spec := by
  intro n
  simp only [A052994]

end A052994

/-! ## A052994.P3783075281098826443

`2*a(n-1)+a(n-2)-a(n-3)` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A052994.P3783075281098826443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n a =>
  2 * a (n - 1) + (a (n - 2) - a (n - 3))

end

end A052994.P3783075281098826443

namespace A052994

/-- `2*a(n-1)+a(n-2)-a(n-3)` -/
def P3783075281098826443.Spec : Prop :=
  ∀ n, P3783075281098826443.a n = A052994 n

/-- Found by the tactic `generating_function`. -/
theorem P3783075281098826443.correct : P3783075281098826443.Spec := by
  sequence_tactic Tactics.generating_function [A052994] [A052994.P3783075281098826443.a, A052994.P13708226293346517540.a] [] {numerator := [0, 2, -2], denominator := [1, -2, -1, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052994

/-! ## A052994.P13267734599494356457

`a(n-2)-(a(n-3)-2*a(n-1))` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A052994.P13267734599494356457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n a =>
  a (n - 2) - (a (n - 3) - 2 * a (n - 1))

end

end A052994.P13267734599494356457

namespace A052994

/-- `a(n-2)-(a(n-3)-2*a(n-1))` -/
def P13267734599494356457.Spec : Prop :=
  ∀ n, P13267734599494356457.a n = A052994 n

/-- Found by the tactic `generating_function`. -/
theorem P13267734599494356457.correct : P13267734599494356457.Spec := by
  sequence_tactic Tactics.generating_function [A052994] [A052994.P13267734599494356457.a, A052994.P13708226293346517540.a] [] {numerator := [0, 2, -2], denominator := [1, -2, -1, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052994

/-! ## A052994.P4451392341982685803

`a(n-1)+a(n-1)+a(n-2)-a(n-3)` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A052994.P4451392341982685803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 2) - a (n - 3)))

end

end A052994.P4451392341982685803

namespace A052994

/-- `a(n-1)+a(n-1)+a(n-2)-a(n-3)` -/
def P4451392341982685803.Spec : Prop :=
  ∀ n, P4451392341982685803.a n = A052994 n

/-- Found by the tactic `generating_function`. -/
theorem P4451392341982685803.correct : P4451392341982685803.Spec := by
  sequence_tactic Tactics.generating_function [A052994] [A052994.P4451392341982685803.a, A052994.P13708226293346517540.a] [] {numerator := [0, 2, -2], denominator := [1, -2, -1, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052994

/-! ## A052994.P16910030477377417109

`a(n-1)-(a(n-3)-a(n-1)-a(n-2))` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A052994.P16910030477377417109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1) - a (n - 2))

end

end A052994.P16910030477377417109

namespace A052994

/-- `a(n-1)-(a(n-3)-a(n-1)-a(n-2))` -/
def P16910030477377417109.Spec : Prop :=
  ∀ n, P16910030477377417109.a n = A052994 n

/-- Found by the tactic `generating_function`. -/
theorem P16910030477377417109.correct : P16910030477377417109.Spec := by
  sequence_tactic Tactics.generating_function [A052994] [A052994.P16910030477377417109.a, A052994.P13708226293346517540.a] [] {numerator := [0, 2, -2], denominator := [1, -2, -1, 1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A052994

/-! ## A052994.P16916427453746110620

`2*A106803(n)`
-/

namespace A052994.P16916427453746110620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A106803 n

end

end A052994.P16916427453746110620

namespace A052994

/-- `2*A106803(n)` -/
def P16916427453746110620.Spec : Prop :=
  ∀ n, P16916427453746110620.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16916427453746110620.correct : P16916427453746110620.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P16916427453746110620.a, A052994.P13708226293346517540.a] [A106803, A106803.P6931847788555504054.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 1, -1], [1, -2, -1, 1], [1], 0, 0, []]]}

end A052994

/-! ## A052994.P11956409236153605715

`2*Δ[A006054(n)]`
-/

namespace A052994.P11956409236153605715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A052994.P11956409236153605715

namespace A052994

/-- `2*Δ[A006054(n)]` -/
def P11956409236153605715.Spec : Prop :=
  ∀ n, P11956409236153605715.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11956409236153605715.correct : P11956409236153605715.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P11956409236153605715.f1, A052994.P11956409236153605715.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1], 1, 0, [3, 1, 2, 3]]]}

end A052994

/-! ## A052994.P4921700825759542967

`2*A187070(2*n)`
-/

namespace A052994.P4921700825759542967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187070 (2 * n)

end

end A052994.P4921700825759542967

namespace A052994

/-- `2*A187070(2*n)` -/
def P4921700825759542967.Spec : Prop :=
  ∀ n, P4921700825759542967.a n = A052994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4921700825759542967.correct : P4921700825759542967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052994] [A052994.P4921700825759542967.a, A052994.P13708226293346517540.a] [A187070, A187070.P4477383099436312150.a]

end A052994

/-! ## A052994.P11115844418363195942

`2*Δ[A187069(2*n)]`
-/

namespace A052994.P11115844418363195942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187069 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A052994.P11115844418363195942

namespace A052994

/-- `2*Δ[A187069(2*n)]` -/
def P11115844418363195942.Spec : Prop :=
  ∀ n, P11115844418363195942.a n = A052994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11115844418363195942.correct : P11115844418363195942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052994] [A052994.P11115844418363195942.f1, A052994.P11115844418363195942.a, A052994.P13708226293346517540.a] [A187069, A187069.P13047079450201232051.a]

end A052994

/-! ## A052994.P12962081965589714225

`2*A187068(2*(n+1))`
-/

namespace A052994.P12962081965589714225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187068 (2 * (n + 1))

end

end A052994.P12962081965589714225

namespace A052994

/-- `2*A187068(2*(n+1))` -/
def P12962081965589714225.Spec : Prop :=
  ∀ n, P12962081965589714225.a n = A052994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12962081965589714225.correct : P12962081965589714225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052994] [A052994.P12962081965589714225.a, A052994.P13708226293346517540.a] [A187068, A187068.P6219689814955623179.a]

end A052994

/-! ## A052994.P16061409990186249788

`2*A120771(3*n+2)`
-/

namespace A052994.P16061409990186249788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A120771 (3 * n + 2)

end

end A052994.P16061409990186249788

namespace A052994

/-- `2*A120771(3*n+2)` -/
def P16061409990186249788.Spec : Prop :=
  ∀ n, P16061409990186249788.a n = A052994 n

end A052994

/-! ## A052994.P10170138867760656506

`A106803(n)+Δ[A006054(n)]`
-/

namespace A052994.P10170138867760656506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106803 n + (f1 (n + 1) - f1 n)

end

end A052994.P10170138867760656506

namespace A052994

/-- `A106803(n)+Δ[A006054(n)]` -/
def P10170138867760656506.Spec : Prop :=
  ∀ n, P10170138867760656506.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10170138867760656506.correct : P10170138867760656506.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P10170138867760656506.f1, A052994.P10170138867760656506.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a, A106803, A106803.P6931847788555504054.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1], 1, 0, [3, 1, 2, 3]], [[0, 1, -1], [1, -2, -1, 1], [1], 0, 0, []]]}

end A052994

/-! ## A052994.P6090494132552195744

`2*(A006054(n+1)-A006054(n))`
-/

namespace A052994.P6090494132552195744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A006054 (n + 1) - A006054 n)

end

end A052994.P6090494132552195744

namespace A052994

/-- `2*(A006054(n+1)-A006054(n))` -/
def P6090494132552195744.Spec : Prop :=
  ∀ n, P6090494132552195744.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6090494132552195744.correct : P6090494132552195744.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P6090494132552195744.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1], 1, 0, [3, 1, 2, 3]]]}

end A052994

/-! ## A052994.P6928247200104071071

`A006054(n+1)+A106803(n)-A006054(n)`
-/

namespace A052994.P6928247200104071071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 (n + 1) + (A106803 n - A006054 n)

end

end A052994.P6928247200104071071

namespace A052994

/-- `A006054(n+1)+A106803(n)-A006054(n)` -/
def P6928247200104071071.Spec : Prop :=
  ∀ n, P6928247200104071071.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6928247200104071071.correct : P6928247200104071071.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P6928247200104071071.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a, A106803, A106803.P6931847788555504054.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1], 1, 0, [3, 1, 2, 3]], [[0, 1, -1], [1, -2, -1, 1], [1], 0, 0, []]]}

end A052994

/-! ## A052994.P10735862894176658682

`Δ[2*∑[A187068(2*n)]]`
-/

namespace A052994.P10735862894176658682
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187068 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052994.P10735862894176658682

namespace A052994

/-- `Δ[2*∑[A187068(2*n)]]` -/
def P10735862894176658682.Spec : Prop :=
  ∀ n, P10735862894176658682.a n = A052994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10735862894176658682.correct : P10735862894176658682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052994] [A052994.P10735862894176658682.f2, A052994.P10735862894176658682.f1, A052994.P10735862894176658682.a, A052994.P13708226293346517540.a] [A187068, A187068.P6219689814955623179.a]

end A052994

/-! ## A052994.P12335221813985462132

`abs(A199853(n))-A199853(n)`
-/

namespace A052994.P12335221813985462132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A199853 n| - A199853 n

end

end A052994.P12335221813985462132

namespace A052994

/-- `abs(A199853(n))-A199853(n)` -/
def P12335221813985462132.Spec : Prop :=
  ∀ n, P12335221813985462132.a n = A052994 n

end A052994

/-! ## A052994.P15071047786191455630

`Δ[A052949(n)]-A006054(n)`
-/

namespace A052994.P15071047786191455630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052949 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A006054 n

end

end A052994.P15071047786191455630

namespace A052994

/-- `Δ[A052949(n)]-A006054(n)` -/
def P15071047786191455630.Spec : Prop :=
  ∀ n, P15071047786191455630.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15071047786191455630.correct : P15071047786191455630.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P15071047786191455630.f1, A052994.P15071047786191455630.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a, A052949, A052949.P8385732411221850163.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -5, 6, 4, -9, 1, 3, -1], part := [1, -5, 6, 4, -9, 1, 3, -1], cofactor := [1, -3, 1, 2, -1], base := 7, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1, -3, 1, 2, -1], 0, 0, [3, 1, 2, 3]], [[2, -4, 0, 1], [1, -3, 1, 2, -1], [1, -2, -1, 1], 0, 0, []], [[2, -4, 0, 1], [1, -3, 1, 2, -1], [1, -2, -1, 1], 1, 0, []]]}

end A052994

/-! ## A052994.P9004130564735645217

`Δ[A077998(n)]-A006054(n)`
-/

namespace A052994.P9004130564735645217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A006054 n

end

end A052994.P9004130564735645217

namespace A052994

/-- `Δ[A077998(n)]-A006054(n)` -/
def P9004130564735645217.Spec : Prop :=
  ∀ n, P9004130564735645217.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9004130564735645217.correct : P9004130564735645217.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P9004130564735645217.f1, A052994.P9004130564735645217.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a, A077998, A077998.P10353918802167166776.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[1, -1], [1, -2, -1, 1], [1], 0, 0, []], [[1, -1], [1, -2, -1, 1], [1], 1, 0, []]]}

end A052994

/-! ## A052994.P931352950576120020

`A052534(n)-Δ[A106803(n)]`
-/

namespace A052994.P931352950576120020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052534 n - (f1 (n + 1) - f1 n)

end

end A052994.P931352950576120020

namespace A052994

/-- `A052534(n)-Δ[A106803(n)]` -/
def P931352950576120020.Spec : Prop :=
  ∀ n, P931352950576120020.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P931352950576120020.correct : P931352950576120020.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P931352950576120020.f1, A052994.P931352950576120020.a, A052994.P13708226293346517540.a] [A052534, A052534.P16324848332930477974.a, A106803, A106803.P6931847788555504054.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1, 0, -1], [1, -2, -1, 1], [1], 0, 0, []], [[0, 1, -1], [1, -2, -1, 1], [1], 0, 0, []], [[0, 1, -1], [1, -2, -1, 1], [1], 1, 0, []]]}

end A052994

/-! ## A052994.P9547840052959995621

`A006356(n)-(A077998(n)+A006054(n))`
-/

namespace A052994.P9547840052959995621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 n - (A077998 n + A006054 n)

end

end A052994.P9547840052959995621

namespace A052994

/-- `A006356(n)-(A077998(n)+A006054(n))` -/
def P9547840052959995621.Spec : Prop :=
  ∀ n, P9547840052959995621.a n = A052994 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9547840052959995621.correct : P9547840052959995621.Spec := by
  sequence_tactic Tactics.common_recurrence [A052994] [A052994.P9547840052959995621.a, A052994.P13708226293346517540.a] [A006054, A006054.P6995981439893481194.a, A006356, A006356.P9763101395776818287.a, A077998, A077998.P10353918802167166776.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -2, -1, 1], common := [1, -2, -1, 1], part := [1, -2, -1, 1], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -2, -1, 1], [1], 0, 0, [3, 1, 2, 3]], [[1, -1], [1, -2, -1, 1], [1], 0, 0, []]]}

end A052994

/-!
# A052995: Expansion of 2*x*(1 - x)/(1 - 3*x + x^2).

The programs for A052995, the canonical program `A052995.P10505697446290579928` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052995 has offset 0).

The definition of A052995 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x-2x^2)/(1-3x+x^2))` (program `A052995.P10505697446290579928`, by `A052995.P10505697446290579928.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052995.P10505697446290579928

`ogf((2x-2x^2)/(1-3x+x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052995

/-- `ogf((2x-2x^2)/(1-3x+x^2))` -/
def P10505697446290579928.Spec : Prop :=
  ∀ n, P10505697446290579928.a n = A052995 n

theorem P10505697446290579928.correct : P10505697446290579928.Spec := by
  intro n
  simp only [A052995]

end A052995

/-! ## A052995.P1041370519308825892

`floor(ϕ²*a(n-1))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P1041370519308825892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋

end

end A052995.P1041370519308825892

namespace A052995

/-- `floor(ϕ²*a(n-1))` -/
def P1041370519308825892.Spec : Prop :=
  ∀ n, P1041370519308825892.a n = A052995 n

end A052995

/-! ## A052995.P4033116212980617378

`round(ϕ²*a(n-1))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P4033116212980617378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A052995.P4033116212980617378

namespace A052995

/-- `round(ϕ²*a(n-1))` -/
def P4033116212980617378.Spec : Prop :=
  ∀ n, P4033116212980617378.a n = A052995 n

end A052995

/-! ## A052995.P6538311600598366198

`round(ϕ*ϕ*a(n-1))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P6538311600598366198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ)))

end

end A052995.P6538311600598366198

namespace A052995

/-- `round(ϕ*ϕ*a(n-1))` -/
def P6538311600598366198.Spec : Prop :=
  ∀ n, P6538311600598366198.a n = A052995 n

end A052995

/-! ## A052995.P16188256169874601198

`Δ[ceil(a(n-1)*ϕ²)]` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A052995.P16188256169874601198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  ⌈(f1 (n - 1) : ℝ) * Real.goldenRatio ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052995.P16188256169874601198

namespace A052995

/-- `Δ[ceil(a(n-1)*ϕ²)]` -/
def P16188256169874601198.Spec : Prop :=
  ∀ n, P16188256169874601198.a n = A052995 n

end A052995

/-! ## A052995.P1725586975333498415

`∑[ceil(ϕ²*a(n-1))]` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A052995.P1725586975333498415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n f1 =>
  ⌈Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052995.P1725586975333498415

namespace A052995

/-- `∑[ceil(ϕ²*a(n-1))]` -/
def P1725586975333498415.Spec : Prop :=
  ∀ n, P1725586975333498415.a n = A052995 n

end A052995

/-! ## A052995.P9061132486161654899

`record[a(n-2)-a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A052995.P9061132486161654899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052995.P9061132486161654899

namespace A052995

/-- `record[a(n-2)-a(n-1)]` -/
def P9061132486161654899.Spec : Prop :=
  ∀ n, P9061132486161654899.a n = A052995 n

end A052995

/-! ## A052995.P12500929720232770003

`3*a(n-1)-a(n-2)` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P12500929720232770003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  3 * a (n - 1) - a (n - 2)

end

end A052995.P12500929720232770003

namespace A052995

/-- `3*a(n-1)-a(n-2)` -/
def P12500929720232770003.Spec : Prop :=
  ∀ n, P12500929720232770003.a n = A052995 n

/-- Found by the tactic `generating_function`. -/
theorem P12500929720232770003.correct : P12500929720232770003.Spec := by
  sequence_tactic Tactics.generating_function [A052995] [A052995.P12500929720232770003.a, A052995.P10505697446290579928.a] [] {numerator := [0, 2, -2], denominator := [1, -3, 1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052995

/-! ## A052995.P8772723800295651808

`lcm(3, a(n-1))-a(n-2)` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P8772723800295651808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 2)

end

end A052995.P8772723800295651808

namespace A052995

/-- `lcm(3, a(n-1))-a(n-2)` -/
def P8772723800295651808.Spec : Prop :=
  ∀ n, P8772723800295651808.a n = A052995 n

end A052995

/-! ## A052995.P5767834107610517165

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P5767834107610517165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A052995.P5767834107610517165

namespace A052995

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P5767834107610517165.Spec : Prop :=
  ∀ n, P5767834107610517165.a n = A052995 n

/-- Found by the tactic `generating_function`. -/
theorem P5767834107610517165.correct : P5767834107610517165.Spec := by
  sequence_tactic Tactics.generating_function [A052995] [A052995.P5767834107610517165.a, A052995.P10505697446290579928.a] [] {numerator := [0, 2, -2], denominator := [1, -3, 1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052995

/-! ## A052995.P8619492948906229462

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=2, a(2)=4`
-/

namespace A052995.P8619492948906229462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A052995.P8619492948906229462

namespace A052995

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P8619492948906229462.Spec : Prop :=
  ∀ n, P8619492948906229462.a n = A052995 n

/-- Found by the tactic `generating_function`. -/
theorem P8619492948906229462.correct : P8619492948906229462.Spec := by
  sequence_tactic Tactics.generating_function [A052995] [A052995.P8619492948906229462.a, A052995.P10505697446290579928.a] [] {numerator := [0, 2, -2], denominator := [1, -3, 1], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052995

/-! ## A052995.P231697149486047589

`Δ[A192908(n)]`
-/

namespace A052995.P231697149486047589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052995.P231697149486047589

namespace A052995

/-- `Δ[A192908(n)]` -/
def P231697149486047589.Spec : Prop :=
  ∀ n, P231697149486047589.a n = A052995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P231697149486047589.correct : P231697149486047589.Spec := by
  sequence_tactic Tactics.common_recurrence [A052995] [A052995.P231697149486047589.f1, A052995.P231697149486047589.a, A052995.P10505697446290579928.a] [A192908, A192908.P4007311795250061469.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -3, 1], common := [1, -7, 17, -17, 7, -1], part := [1, -7, 17, -17, 7, -1], cofactor := [1, -4, 4, -1], base := 6, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -4, 4, -1], [1, -3, 1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -4, 4, -1], [1, -3, 1], 1, 0, [4, 1, 2, 3]]]}

end A052995

/-! ## A052995.P6064038536389455171

`A198834(Δ[n²])`
-/

namespace A052995.P6064038536389455171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198834 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A052995.P6064038536389455171

namespace A052995

/-- `A198834(Δ[n²])` -/
def P6064038536389455171.Spec : Prop :=
  ∀ n, P6064038536389455171.a n = A052995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6064038536389455171.correct : P6064038536389455171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052995] [A052995.P6064038536389455171.f1, A052995.P6064038536389455171.a, A052995.P10505697446290579928.a] [A198834, A198834.P293684814417992349.a]

end A052995

/-! ## A052995.P6891608705634460257

`record[Δ[A109794(n)]]`
-/

namespace A052995.P6891608705634460257
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109794 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052995.P6891608705634460257

namespace A052995

/-- `record[Δ[A109794(n)]]` -/
def P6891608705634460257.Spec : Prop :=
  ∀ n, P6891608705634460257.a n = A052995 n

end A052995

/-! ## A052995.P9001004753824773443

`2*(1-A186025(n))`
-/

namespace A052995.P9001004753824773443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 - A186025 n)

end

end A052995.P9001004753824773443

namespace A052995

/-- `2*(1-A186025(n))` -/
def P9001004753824773443.Spec : Prop :=
  ∀ n, P9001004753824773443.a n = A052995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9001004753824773443.correct : P9001004753824773443.Spec := by
  sequence_tactic Tactics.common_recurrence [A052995] [A052995.P9001004753824773443.a, A052995.P10505697446290579928.a] [A186025, A186025.P1203905936418890557.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -3, 1], common := [1, -7, 17, -17, 7, -1], part := [1, -7, 17, -17, 7, -1], cofactor := [1, -4, 4, -1], base := 6, partial_sum := 0, terms := [[[1, -4, 3, -1], [1, -4, 4, -1], [1, -3, 1], 0, 0, []]]}

end A052995

/-! ## A052995.P3905068186908505654

`Δ[2*Δ[A293064(n)]]`
-/

namespace A052995.P3905068186908505654
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293064 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A052995.P3905068186908505654

namespace A052995

/-- `Δ[2*Δ[A293064(n)]]` -/
def P3905068186908505654.Spec : Prop :=
  ∀ n, P3905068186908505654.a n = A052995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3905068186908505654.correct : P3905068186908505654.Spec := by
  sequence_tactic Tactics.common_recurrence [A052995] [A052995.P3905068186908505654.f2, A052995.P3905068186908505654.f1, A052995.P3905068186908505654.a, A052995.P10505697446290579928.a] [A293064, A293064.P2457053488063224355.a] {expansion := "canonical", numerator := [0, 2, -2], denominator := [1, -3, 1], common := [1, -7, 17, -17, 7, -1], part := [1, -7, 17, -17, 7, -1], cofactor := [1, -4, 4, -1], base := 6, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -4, 4, -1], [1, -3, 1], 0, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -4, 4, -1], [1, -3, 1], 1, 0, [4, 1, 2, 3]], [[0, 0, 0, 0], [1, -4, 4, -1], [1, -3, 1], 2, 0, [4, 1, 2, 3]]]}

end A052995

/-! ## A052995.P8302971963892659330

`2*(A093467(n+1)-1)`
-/

namespace A052995.P8302971963892659330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A093467 (n + 1) - 1)

end

end A052995.P8302971963892659330

namespace A052995

/-- `2*(A093467(n+1)-1)` -/
def P8302971963892659330.Spec : Prop :=
  ∀ n, P8302971963892659330.a n = A052995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8302971963892659330.correct : P8302971963892659330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052995] [A052995.P8302971963892659330.a, A052995.P10505697446290579928.a] [A093467, A093467.P12839904867116062790.a]

end A052995

/-! ## A052995.P14153964516525051718

`A214927(3*n+n+1)`
-/

namespace A052995.P14153964516525051718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (3 * n + (n + 1))

end

end A052995.P14153964516525051718

namespace A052995

/-- `A214927(3*n+n+1)` -/
def P14153964516525051718.Spec : Prop :=
  ∀ n, P14153964516525051718.a n = A052995 n

end A052995

/-! ## A052995.P2461798139470682915

`record[Δ[A098054(2*n+1)]]`
-/

namespace A052995.P2461798139470682915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098054 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A052995.P2461798139470682915

namespace A052995

/-- `record[Δ[A098054(2*n+1)]]` -/
def P2461798139470682915.Spec : Prop :=
  ∀ n, P2461798139470682915.a n = A052995 n

end A052995

/-!
# A052996: Expansion of (1+x^2-x^3)/((1-x)*(1-2*x)).

The programs for A052996, the canonical program `A052996.P4414164472271338417` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052996 has offset 0).

The definition of A052996 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2-x^3)/(1-3x+2x^2))` (program `A052996.P4414164472271338417`, by `A052996.P4414164472271338417.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052996.P4414164472271338417

`ogf((1+x^2-x^3)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052996

/-- `ogf((1+x^2-x^3)/(1-3x+2x^2))` -/
def P4414164472271338417.Spec : Prop :=
  ∀ n, P4414164472271338417.a n = A052996 n

theorem P4414164472271338417.correct : P4414164472271338417.Spec := by
  intro n
  simp only [A052996]

end A052996

/-! ## A052996.P17359938709934451248

`2*a(n-1)+1` with `a(0)=1, a(1)=3, a(2)=8`
-/

namespace A052996.P17359938709934451248
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 8] fun n a =>
  2 * a (n - 1) + 1

end

end A052996.P17359938709934451248

namespace A052996

/-- `2*a(n-1)+1` -/
def P17359938709934451248.Spec : Prop :=
  ∀ n, (P17359938709934451248.a n : ℤ) = A052996 n

/-- Found by the tactic `generating_function`. -/
theorem P17359938709934451248.correct : P17359938709934451248.Spec := by
  sequence_tactic Tactics.generating_function [A052996] [A052996.P17359938709934451248.a, A052996.P4414164472271338417.a] [] {numerator := [1, 0, 1, -1], denominator := [1, -3, 2], expansion := "canonical", seeds := 3, shifts := [1], features := []}

end A052996

/-! ## A052996.P7894256522233278419

`∑[round(9*2^(n-3))]`
-/

namespace A052996.P7894256522233278419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (9 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052996.P7894256522233278419

namespace A052996

/-- `∑[round(9*2^(n-3))]` -/
def P7894256522233278419.Spec : Prop :=
  ∀ n, P7894256522233278419.a n = A052996 n

end A052996

/-! ## A052996.P9424977246898308228

`or(1, 2*a(n-1))` with `a(0)=1, a(1)=3, a(2)=8`
-/

namespace A052996.P9424977246898308228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 8] fun n a =>
  Nat.lor 1 (2 * a (n - 1))

end

end A052996.P9424977246898308228

namespace A052996

/-- `or(1, 2*a(n-1))` -/
def P9424977246898308228.Spec : Prop :=
  ∀ n, (P9424977246898308228.a n : ℤ) = A052996 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P9424977246898308228.correct : P9424977246898308228.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052996] [A052996.P9424977246898308228.a, A052996.P4414164472271338417.a] []

end A052996

/-! ## A052996.P12439060926337818768

`xor(1, 2*a(n-1))` with `a(0)=1, a(1)=3, a(2)=8`
-/

namespace A052996.P12439060926337818768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 8] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A052996.P12439060926337818768

namespace A052996

/-- `xor(1, 2*a(n-1))` -/
def P12439060926337818768.Spec : Prop :=
  ∀ n, (P12439060926337818768.a n : ℤ) = A052996 n

/-- Found by the tactic `bitwise_constants_window`. -/
theorem P12439060926337818768.correct : P12439060926337818768.Spec := by
  sequence_tactic Tactics.bitwise_constants_window [A052996] [A052996.P12439060926337818768.a, A052996.P4414164472271338417.a] []

end A052996

/-! ## A052996.P3875606150848370410

`∑[2*a(n-1)]` with `a(0)=1, a(1)=2, a(2)=5, a(3)=9`
-/

namespace A052996.P3875606150848370410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5, 9] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A052996.P3875606150848370410

namespace A052996

/-- `∑[2*a(n-1)]` -/
def P3875606150848370410.Spec : Prop :=
  ∀ n, (P3875606150848370410.a n : ℤ) = A052996 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3875606150848370410.correct : P3875606150848370410.Spec := by
  sequence_tactic Tactics.keepers_merged [A052996] [A052996.P3875606150848370410.f1, A052996.P3875606150848370410.a, A052996.P4414164472271338417.a] []

end A052996

/-! ## A052996.P15205895342725076173

`a(n-1)+a(n-1)+1` with `a(0)=1, a(1)=3, a(2)=8`
-/

namespace A052996.P15205895342725076173
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 8] fun n a =>
  a (n - 1) + (a (n - 1) + 1)

end

end A052996.P15205895342725076173

namespace A052996

/-- `a(n-1)+a(n-1)+1` -/
def P15205895342725076173.Spec : Prop :=
  ∀ n, (P15205895342725076173.a n : ℤ) = A052996 n

/-- Found by the tactic `generating_function`. -/
theorem P15205895342725076173.correct : P15205895342725076173.Spec := by
  sequence_tactic Tactics.generating_function [A052996] [A052996.P15205895342725076173.a, A052996.P4414164472271338417.a] [] {numerator := [1, 0, 1, -1], denominator := [1, -3, 2], expansion := "canonical", seeds := 3, shifts := [1], features := []}

end A052996

/-! ## A052996.P14053621746529602567

`1-((1-n)*floor(2/n)-2*a(n-1))` with `a(0)=1`
-/

namespace A052996.P14053621746529602567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ((1 - (n : ℤ)) * ⌊2 / (n : ℚ)⌋ - 2 * a (n - 1))

end

end A052996.P14053621746529602567

namespace A052996

/-- `1-((1-n)*floor(2/n)-2*a(n-1))` -/
def P14053621746529602567.Spec : Prop :=
  ∀ n, P14053621746529602567.a n = A052996 n

end A052996

/-! ## A052996.P18168947045871385853

`a(n-1)-((1-a(n-1))%3-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A052996.P18168947045871385853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - (Int.tmod (1 - a (n - 1)) 3 - a (n - 1))

end

end A052996.P18168947045871385853

namespace A052996

/-- `a(n-1)-((1-a(n-1))%3-a(n-1))` -/
def P18168947045871385853.Spec : Prop :=
  ∀ n, P18168947045871385853.a n = A052996 n

end A052996

/-! ## A052996.P17129854737525988791

`∑[A000079(n)]+floor(2^(n-2))`
-/

namespace A052996.P17129854737525988791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊(2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋

end

end A052996.P17129854737525988791

namespace A052996

/-- `∑[A000079(n)]+floor(2^(n-2))` -/
def P17129854737525988791.Spec : Prop :=
  ∀ n, P17129854737525988791.a n = A052996 n

end A052996

/-! ## A052996.P8667444580381015239

`A084215(n)+A000225(n)`
-/

namespace A052996.P8667444580381015239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n + A000225 n

end

end A052996.P8667444580381015239

namespace A052996

/-- `A084215(n)+A000225(n)` -/
def P8667444580381015239.Spec : Prop :=
  ∀ n, P8667444580381015239.a n = A052996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8667444580381015239.correct : P8667444580381015239.Spec := by
  sequence_tactic Tactics.common_recurrence [A052996] [A052996.P8667444580381015239.a, A052996.P4414164472271338417.a] [A000225, A000225.P6535533121115206393.a, A084215, A084215.P17935689327445096835.a] {expansion := "canonical", numerator := [1, 0, 1, -1], denominator := [1, -3, 2], common := [1, -3, 2], part := [1, -3, 2], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, 0, 1], [1, -2], [1, -1], 0, 0, []]]}

end A052996

/-! ## A052996.P4365443823831096346

`A127904(n)+A026622(n)`
-/

namespace A052996.P4365443823831096346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 n + A026622 n

end

end A052996.P4365443823831096346

namespace A052996

/-- `A127904(n)+A026622(n)` -/
def P4365443823831096346.Spec : Prop :=
  ∀ n, P4365443823831096346.a n = A052996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4365443823831096346.correct : P4365443823831096346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052996] [A052996.P4365443823831096346.a, A052996.P4414164472271338417.a] [A026622, A026622.P7535639641386584913.a, A127904, A127904.P13798271488026204075.a]

end A052996

/-! ## A052996.P4397840083821151849

`A397439(n)+A057428(n)`
-/

namespace A052996.P4397840083821151849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397439 n + A057428 n

end

end A052996.P4397840083821151849

namespace A052996

/-- `A397439(n)+A057428(n)` -/
def P4397840083821151849.Spec : Prop :=
  ∀ n, P4397840083821151849.a n = A052996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4397840083821151849.correct : P4397840083821151849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052996] [A052996.P4397840083821151849.a, A052996.P4414164472271338417.a] [A057428, A057428.P8574537373872850588.a, A397439, A397439.P2030397398083014680.a]

end A052996

/-! ## A052996.P4474701025334706633

`A397439(n)-A057427(n)`
-/

namespace A052996.P4474701025334706633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397439 n - A057427 n

end

end A052996.P4474701025334706633

namespace A052996

/-- `A397439(n)-A057427(n)` -/
def P4474701025334706633.Spec : Prop :=
  ∀ n, P4474701025334706633.a n = A052996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4474701025334706633.correct : P4474701025334706633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052996] [A052996.P4474701025334706633.a, A052996.P4414164472271338417.a] [A057427, A057427.P17645173493419391152.a, A397439, A397439.P2030397398083014680.a]

end A052996

/-! ## A052996.P15696994012389713800

`A122391(n+1)+A055010(n)`
-/

namespace A052996.P15696994012389713800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122391 (n + 1) + A055010 n

end

end A052996.P15696994012389713800

namespace A052996

/-- `A122391(n+1)+A055010(n)` -/
def P15696994012389713800.Spec : Prop :=
  ∀ n, P15696994012389713800.a n = A052996 n

end A052996

/-! ## A052996.P12784972319608424631

`A323227(n)+A000295(n+1)`
-/

namespace A052996.P12784972319608424631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323227 n + A000295 (n + 1)

end

end A052996.P12784972319608424631

namespace A052996

/-- `A323227(n)+A000295(n+1)` -/
def P12784972319608424631.Spec : Prop :=
  ∀ n, P12784972319608424631.a n = A052996 n

end A052996

/-! ## A052996.P10149694834305029782

`A000079(n)+A084215(n)-1`
-/

namespace A052996.P10149694834305029782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A084215 n - 1)

end

end A052996.P10149694834305029782

namespace A052996

/-- `A000079(n)+A084215(n)-1` -/
def P10149694834305029782.Spec : Prop :=
  ∀ n, P10149694834305029782.a n = A052996 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10149694834305029782.correct : P10149694834305029782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052996] [A052996.P10149694834305029782.a, A052996.P4414164472271338417.a] [A000079, A000079.P10855139691139572931.a, A084215, A084215.P17935689327445096835.a]

end A052996

/-! ## A052996.P14774994577282471805

`A000295(n)+A084215(n)+n`
-/

namespace A052996.P14774994577282471805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000295 n + (A084215 n + (n : ℤ))

end

end A052996.P14774994577282471805

namespace A052996

/-- `A000295(n)+A084215(n)+n` -/
def P14774994577282471805.Spec : Prop :=
  ∀ n, P14774994577282471805.a n = A052996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14774994577282471805.correct : P14774994577282471805.Spec := by
  sequence_tactic Tactics.common_recurrence [A052996] [A052996.P14774994577282471805.a, A052996.P4414164472271338417.a] [A000295, A000295.P9955939544913215267.a, A084215, A084215.P17935689327445096835.a] {expansion := "canonical", numerator := [1, 0, 1, -1], denominator := [1, -3, 2], common := [1, -3, 2], part := [1, -3, 2], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, 0, 1], [1, -2], [1, -1], 0, 0, []]]}

end A052996

/-! ## A052996.P4419388845162689626

`A042950(n)+∑[A098011(n+1)]-2`
-/

namespace A052996.P4419388845162689626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098011 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n + ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A052996.P4419388845162689626

namespace A052996

/-- `A042950(n)+∑[A098011(n+1)]-2` -/
def P4419388845162689626.Spec : Prop :=
  ∀ n, P4419388845162689626.a n = A052996 n

end A052996

/-! ## A052996.P14506598767840251481

`A266550(n+2)+Δ[A266550(n+1)]`
-/

namespace A052996.P14506598767840251481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 2) + (f1 (n + 1) - f1 n)

end

end A052996.P14506598767840251481

namespace A052996

/-- `A266550(n+2)+Δ[A266550(n+1)]` -/
def P14506598767840251481.Spec : Prop :=
  ∀ n, P14506598767840251481.a n = A052996 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14506598767840251481.correct : P14506598767840251481.Spec := by
  sequence_tactic Tactics.common_recurrence [A052996] [A052996.P14506598767840251481.f1, A052996.P14506598767840251481.a, A052996.P4414164472271338417.a] [A266550, A266550.P14581450661997540046.a] {expansion := "canonical", numerator := [1, 0, 1, -1], denominator := [1, -3, 2], common := [1, -3, 2], part := [1, -3, 2], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0, 0, 0], [1, -3, 2], [1], 1, 1, [4, 1, 2]], [[0, 0, 0, 0], [1, -3, 2], [1], 2, 1, [4, 1, 2]]]}

end A052996

/-!
# A052997: Expansion of (1+x-x^3)/((1-2*x)*(1-x^2)).

The programs for A052997, the canonical program `A052997.P7242323432822003008` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A052997 has offset 0).

The definition of A052997 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^3)/(1-2x-x^2+2x^3))` (program `A052997.P7242323432822003008`, by `A052997.P7242323432822003008.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A052997.P7242323432822003008

`ogf((1+x-x^3)/(1-2x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A052997

/-- `ogf((1+x-x^3)/(1-2x-x^2+2x^3))` -/
def P7242323432822003008.Spec : Prop :=
  ∀ n, P7242323432822003008.a n = A052997 n

theorem P7242323432822003008.correct : P7242323432822003008.Spec := by
  intro n
  simp only [A052997]

end A052997

/-! ## A052997.P10617668001290112928

`∑{#}[2, floor(2^n/(#+1))]`
-/

namespace A052997.P10617668001290112928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ⌊(2 ^ n : ℚ) / (k + 1 : ℚ)⌋

end

end A052997.P10617668001290112928

namespace A052997

/-- `∑{#}[2, floor(2^n/(#+1))]` -/
def P10617668001290112928.Spec : Prop :=
  ∀ n, P10617668001290112928.a n = A052997 n

end A052997

/-! ## A052997.P15391572895554824518

`char[2*n]+2*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A052997.P15391572895554824518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + 2 * a (n - 1)

end

end A052997.P15391572895554824518

namespace A052997

/-- `char[2*n]+2*a(n-1)` -/
def P15391572895554824518.Spec : Prop :=
  ∀ n, (P15391572895554824518.a n : ℤ) = A052997 n

end A052997

/-! ## A052997.P17932779698198650642

`2*a(n-1)+(n+1)%2` with `a(0)=1, a(1)=3`
-/

namespace A052997.P17932779698198650642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 1) + (n + 1) % 2

end

end A052997.P17932779698198650642

namespace A052997

/-- `2*a(n-1)+(n+1)%2` -/
def P17932779698198650642.Spec : Prop :=
  ∀ n, (P17932779698198650642.a n : ℤ) = A052997 n

/-- Found by the tactic `generating_function`. -/
theorem P17932779698198650642.correct : P17932779698198650642.Spec := by
  sequence_tactic Tactics.generating_function [A052997] [A052997.P17932779698198650642.a, A052997.P7242323432822003008.a] [] {numerator := [1, 1, 0, -1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052997

/-! ## A052997.P13940259533186953866

`2*a(n-1)+gcd(2, n)-1` with `a(0)=1, a(1)=3`
-/

namespace A052997.P13940259533186953866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 1) + ((Nat.gcd 2 n : ℤ) - 1)

end

end A052997.P13940259533186953866

namespace A052997

/-- `2*a(n-1)+gcd(2, n)-1` -/
def P13940259533186953866.Spec : Prop :=
  ∀ n, P13940259533186953866.a n = A052997 n

end A052997

/-! ## A052997.P15801064752057798086

`a(n-1)+∑[(-1)^n]+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A052997.P15801064752057798086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A052997.P15801064752057798086

namespace A052997

/-- `a(n-1)+∑[(-1)^n]+a(n-1)` -/
def P15801064752057798086.Spec : Prop :=
  ∀ n, P15801064752057798086.a n = A052997 n

/-- Found by the tactic `generating_function`. -/
theorem P15801064752057798086.correct : P15801064752057798086.Spec := by
  sequence_tactic Tactics.generating_function [A052997] [A052997.P15801064752057798086.f1, A052997.P15801064752057798086.a, A052997.P7242323432822003008.a] [] {numerator := [1, 1, 0, -1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1], features := ["sum"]}

end A052997

/-! ## A052997.P10237261561378743673

`2*a(n-1)+(1+(-1)^n)/2` with `a(0)=1, a(1)=3`
-/

namespace A052997.P10237261561378743673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 1) + (1 + (-1) ^ n : ℚ) / 2

end

end A052997.P10237261561378743673

namespace A052997

/-- `2*a(n-1)+(1+(-1)^n)/2` -/
def P10237261561378743673.Spec : Prop :=
  ∀ n, P10237261561378743673.a n = (A052997 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10237261561378743673.correct : P10237261561378743673.Spec := by
  sequence_tactic Tactics.generating_function [A052997] [A052997.P10237261561378743673.a, A052997.P7242323432822003008.a] [] {numerator := [1, 1, 0, -1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A052997

/-! ## A052997.P4110964276798965515

`2*floor(a(n-1)+n/2)+1-n` with `a(0)=1, a(1)=3`
-/

namespace A052997.P4110964276798965515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * ⌊(a (n - 1) : ℚ) + (n : ℚ) / 2⌋ + (1 - (n : ℤ))

end

end A052997.P4110964276798965515

namespace A052997

/-- `2*floor(a(n-1)+n/2)+1-n` -/
def P4110964276798965515.Spec : Prop :=
  ∀ n, P4110964276798965515.a n = A052997 n

end A052997

/-! ## A052997.P7550928643486193639

`a(n-1)+a(n-1)+(n-1)%2` with `a(0)=1, a(1)=3`
-/

namespace A052997.P7550928643486193639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (a (n - 1) + Int.tmod ((n : ℤ) - 1) 2)

end

end A052997.P7550928643486193639

namespace A052997

/-- `a(n-1)+a(n-1)+(n-1)%2` -/
def P7550928643486193639.Spec : Prop :=
  ∀ n, P7550928643486193639.a n = A052997 n

end A052997

/-! ## A052997.P5612878323634548379

`a(n-1)+2*(a(n-2)+3)-5` with `a(0)=1, a(1)=3, a(2)=7`
-/

namespace A052997.P5612878323634548379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7] fun n a =>
  a (n - 1) + 2 * (a (n - 2) + 3) - 5

end

end A052997.P5612878323634548379

namespace A052997

/-- `a(n-1)+2*(a(n-2)+3)-5` -/
def P5612878323634548379.Spec : Prop :=
  ∀ n, P5612878323634548379.a n = A052997 n

/-- Found by the tactic `generating_function`. -/
theorem P5612878323634548379.correct : P5612878323634548379.Spec := by
  sequence_tactic Tactics.generating_function [A052997] [A052997.P5612878323634548379.a, A052997.P7242323432822003008.a] [] {numerator := [1, 1, 0, -1], denominator := [1, -2, -1, 2], expansion := "canonical", seeds := 3, shifts := [1, 2], features := []}

end A052997

/-! ## A052997.P15752636653706943249

`1-(a(n-1)%a(n-2)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A052997.P15752636653706943249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 - (Int.tmod (a (n - 1)) (a (n - 2)) - a (n - 1) - a (n - 1))

end

end A052997.P15752636653706943249

namespace A052997

/-- `1-(a(n-1)%a(n-2)-a(n-1)-a(n-1))` -/
def P15752636653706943249.Spec : Prop :=
  ∀ n, P15752636653706943249.a n = A052997 n

end A052997

/-! ## A052997.P14376913727376116821

`∑[A001045(n+1)]+floor(2^(n-1))`
-/

namespace A052997.P14376913727376116821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A052997.P14376913727376116821

namespace A052997

/-- `∑[A001045(n+1)]+floor(2^(n-1))` -/
def P14376913727376116821.Spec : Prop :=
  ∀ n, P14376913727376116821.a n = A052997 n

end A052997

/-! ## A052997.P8608805257349260050

`A055010(n)+A005578(n)`
-/

namespace A052997.P8608805257349260050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n + A005578 n

end

end A052997.P8608805257349260050

namespace A052997

/-- `A055010(n)+A005578(n)` -/
def P8608805257349260050.Spec : Prop :=
  ∀ n, P8608805257349260050.a n = A052997 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8608805257349260050.correct : P8608805257349260050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052997] [A052997.P8608805257349260050.a, A052997.P7242323432822003008.a] [A005578, A005578.P2291364383458398663.a, A055010, A055010.P5809687151668349460.a]

end A052997

/-! ## A052997.P7773968803552868359

`A084640(n)+A023105(n)`
-/

namespace A052997.P7773968803552868359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084640 n + A023105 n

end

end A052997.P7773968803552868359

namespace A052997

/-- `A084640(n)+A023105(n)` -/
def P7773968803552868359.Spec : Prop :=
  ∀ n, P7773968803552868359.a n = A052997 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7773968803552868359.correct : P7773968803552868359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A052997] [A052997.P7773968803552868359.a, A052997.P7242323432822003008.a] [A023105, A023105.P12963983014904113391.a, A084640, A084640.P10377429662176258933.a]

end A052997

/-! ## A052997.P16040130853056095624

`A094373(n)+A084639(n)`
-/

namespace A052997.P16040130853056095624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n + A084639 n

end

end A052997.P16040130853056095624

namespace A052997

/-- `A094373(n)+A084639(n)` -/
def P16040130853056095624.Spec : Prop :=
  ∀ n, P16040130853056095624.a n = A052997 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16040130853056095624.correct : P16040130853056095624.Spec := by
  sequence_tactic Tactics.common_recurrence [A052997] [A052997.P16040130853056095624.a, A052997.P7242323432822003008.a] [A084639, A084639.P1953741775173059332.a, A094373, A094373.P16878444854315470639.a] {expansion := "canonical", numerator := [1, 1, 0, -1], denominator := [1, -2, -1, 2], common := [1, -2, -1, 2], part := [1, -2, -1, 2], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 1, 2], [1, -2, -1, 2], [1], 0, 0, []], [[1, -1, -1], [1, -3, 2], [1, 1], 0, 0, []]]}

end A052997

/-! ## A052997.P14608191633998796397

`A166920(n)+A084214(n)`
-/

namespace A052997.P14608191633998796397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166920 n + A084214 n

end

end A052997.P14608191633998796397

namespace A052997

/-- `A166920(n)+A084214(n)` -/
def P14608191633998796397.Spec : Prop :=
  ∀ n, P14608191633998796397.a n = A052997 n

end A052997

/-! ## A052997.P3848830458031245173

`A340849(n)+A179744(n)`
-/

namespace A052997.P3848830458031245173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340849 n + A179744 n

end

end A052997.P3848830458031245173

namespace A052997

/-- `A340849(n)+A179744(n)` -/
def P3848830458031245173.Spec : Prop :=
  ∀ n, P3848830458031245173.a n = A052997 n

end A052997

/-! ## A052997.P6712440998773827207

`xor(A000975(n), A083329(n))`
-/

namespace A052997.P6712440998773827207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000975 n) (A083329 n)

end

end A052997.P6712440998773827207

namespace A052997

/-- `xor(A000975(n), A083329(n))` -/
def P6712440998773827207.Spec : Prop :=
  ∀ n, P6712440998773827207.a n = A052997 n

end A052997

/-! ## A052997.P14767084752907737908

`xor(A135351(n), A284353(n))`
-/

namespace A052997.P14767084752907737908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A135351 n) (A284353 n)

end

end A052997.P14767084752907737908

namespace A052997

/-- `xor(A135351(n), A284353(n))` -/
def P14767084752907737908.Spec : Prop :=
  ∀ n, P14767084752907737908.a n = A052997 n

end A052997

/-! ## A052997.P5378158789004930597

`A131577(n)+A000975(n+1)`
-/

namespace A052997.P5378158789004930597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A000975 (n + 1)

end

end A052997.P5378158789004930597

namespace A052997

/-- `A131577(n)+A000975(n+1)` -/
def P5378158789004930597.Spec : Prop :=
  ∀ n, P5378158789004930597.a n = A052997 n

end A052997

/-!
# A052998: A052902 / 18.

The programs for A052998, there is no canonical definition to state claims against.
-/

/-! ## A052998.P744979211284015585

`A052902(n+1)/18`
-/

namespace A052998.P744979211284015585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052902 (n + 1) : ℚ) / 18

end

end A052998.P744979211284015585

/-! ## A052998.P7551760923272915036

`A106619(A052902(1+n))`
-/

namespace A052998.P7551760923272915036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106619 (A052902 (1 + n)).toNat

end

end A052998.P7551760923272915036

/-! ## A052998.P9376080328092937285

`A052500(45*A052902(n+1))`
-/

namespace A052998.P9376080328092937285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052500 (45 * A052902 (n + 1)).toNat

end

end A052998.P9376080328092937285

/-! ## A052998.P11379080155903407901

`A007376(A052902(n+1)%A114931(n+1))`
-/

namespace A052998.P11379080155903407901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (Int.tmod (A052902 (n + 1)) (A114931 (n + 1))).toNat

end

end A052998.P11379080155903407901

/-!
# A052999: Take n-th prime p, let P(p) = all primes that can be obtained by permuting the digits of p and possibly adding or omitting zeros; a(n) = |p-q| where q in P(p) is the closest to p but different from p (a(n)=0 if no such q exists).

The programs for A052999, there is no canonical definition to state claims against.
-/

/-! ## A052999.P6748983455946346203

`18*A053544(n+1)`
-/

namespace A052999.P6748983455946346203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A053544 (n + 1)

end

end A052999.P6748983455946346203

/-! ## A052999.P15953610054543786082

`A008600(A053544(n+1))`
-/

namespace A052999.P15953610054543786082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008600 (A053544 (n + 1)).toNat

end

end A052999.P15953610054543786082

