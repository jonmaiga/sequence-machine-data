import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C001
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A402314: Class numbers associated with terms of A045535.

The programs for A402314, there is no canonical definition to state claims against.
-/

/-! ## A402314.P5996075930726978981

`A402320(A049872(n))`
-/

namespace A402314.P5996075930726978981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402320 (A049872 n).toNat

end

end A402314.P5996075930726978981

/-! ## A402314.P3089194564851544794

`A399983(A001987(n+1))*A402320(n)`
-/

namespace A402314.P3089194564851544794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399983 (A001987 (n + 1)).toNat * A402320 n

end

end A402314.P3089194564851544794

/-!
# A402315: Records in A045535.

The programs for A402315, there is no canonical definition to state claims against.
-/

/-! ## A402315.P18009504352153760836

`record[A062241(abs(n-1))]`
-/

namespace A402315.P18009504352153760836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062241 |(n : ℤ) - 1|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A402315.P18009504352153760836

/-!
# A402325: Number of ways to write n = x*y with 1 <= x <= n, 1 <= y <= n, where neither x nor y is squarefree.

The programs for A402325, the canonical program `A402325.P1348422923174333742` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402325 has offset 1).

The definition of A402325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402325.P1348422923174333742

`∑{d}[n+1, (1-A008683(#)²)*(1-A008683((n+1)/#)²)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402325

/-- `∑{d}[n+1, (1-A008683(#)²)*(1-A008683((n+1)/#)²)]` -/
def P1348422923174333742.Spec : Prop :=
  ∀ n, P1348422923174333742.a n = A402325 (n + 1)

theorem P1348422923174333742.correct : P1348422923174333742.Spec := by
  intro n
  simp only [A402325, Nat.add_sub_cancel]

end A402325

/-! ## A402325.P1773032949706242679

`A048105(n+1)+A048105(n+1)-A402882(n+1)`
-/

namespace A402325.P1773032949706242679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (n + 1) + A048105 (n + 1) - A402882 (n + 1)

end

end A402325.P1773032949706242679

namespace A402325

/-- `A048105(n+1)+A048105(n+1)-A402882(n+1)` -/
def P1773032949706242679.Spec : Prop :=
  ∀ n, P1773032949706242679.a n = A402325 (n + 1)

end A402325

/-! ## A402325.P10195676950719469460

`and(A204842(n), A347709(n+1))`
-/

namespace A402325.P10195676950719469460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A204842 n) (A347709 (n + 1))

end

end A402325.P10195676950719469460

namespace A402325

/-- `and(A204842(n), A347709(n+1))` -/
def P10195676950719469460.Spec : Prop :=
  ∀ n, P10195676950719469460.a n = A402325 (n + 1)

end A402325

/-! ## A402325.P9710033287128936943

`A235665(n+1)%A046951(n+1)`
-/

namespace A402325.P9710033287128936943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235665 (n + 1)) (A046951 (n + 1))

end

end A402325.P9710033287128936943

namespace A402325

/-- `A235665(n+1)%A046951(n+1)` -/
def P9710033287128936943.Spec : Prop :=
  ∀ n, P9710033287128936943.a n = A402325 (n + 1)

end A402325

/-! ## A402325.P6436752000486110984

`A349496(n+1)%A046951(n+1)`
-/

namespace A402325.P6436752000486110984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349496 (n + 1)) (A046951 (n + 1))

end

end A402325.P6436752000486110984

namespace A402325

/-- `A349496(n+1)%A046951(n+1)` -/
def P6436752000486110984.Spec : Prop :=
  ∀ n, P6436752000486110984.a n = A402325 (n + 1)

end A402325

/-!
# A402330: Product of the first n primes p for which p mod 8 equals 1 or 7 (A001132).

The programs for A402330, there is no canonical definition to state claims against.
-/

/-! ## A402330.P10695470817155616604

`∏[p?[fp[or(4, n+2)]]]`
-/

namespace A402330.P10695470817155616604
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 4 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402330.P10695470817155616604

/-! ## A402330.P17015691069189438435

`∏[p?[A069909(n)]]`
-/

namespace A402330.P17015691069189438435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069909 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402330.P17015691069189438435

/-! ## A402330.P13218431447290858018

`∏[A001132(n+1)]`
-/

namespace A402330.P13218431447290858018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402330.P13218431447290858018

/-! ## A402330.P7865699409183651494

`∏[A038873(n+2)]`
-/

namespace A402330.P7865699409183651494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038873 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402330.P7865699409183651494

/-! ## A402330.P14577905832498844864

`∏[A097958(n+2)]`
-/

namespace A402330.P14577905832498844864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097958 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402330.P14577905832498844864

/-!
# A402332: Triangle read by rows: T(n,k) = number of standard shifted Young tableaux with k rows containing n, n-1, ..., n-k+1 entries.

The programs for A402332, there is no canonical definition to state claims against.
-/

/-! ## A402332.P16872909162190873999

`A004065(A023758(n+2))`
-/

namespace A402332.P16872909162190873999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004065 (A023758 (n + 2)).toNat

end

end A402332.P16872909162190873999

/-!
# A402333: a(n) = 1 + Sum_{k=1..n} binomial(n+3,k) * a(n-k).

The programs for A402333, the canonical program `A402333.P16742404134170930567` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402333 has offset 0).

The definition of A402333 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402333.P16742404134170930567

`A000670(n+3)-(n+3)*A000670(n+2)-C(n+3, 2)*A000670(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402333

/-- `A000670(n+3)-(n+3)*A000670(n+2)-C(n+3, 2)*A000670(n+1)` -/
def P16742404134170930567.Spec : Prop :=
  ∀ n, P16742404134170930567.a n = A402333 n

theorem P16742404134170930567.correct : P16742404134170930567.Spec := by
  intro n
  simp only [A402333]

end A402333

/-!
# A402336: G.f.: Sum_{k>=1} x^k / Product_{j=k..4*k} (1 - x^j).

The programs for A402336, there is no canonical definition to state claims against.
-/

/-! ## A402336.P3164868907369534401

`A273190(A202027(n+1))`
-/

namespace A402336.P3164868907369534401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (A202027 (n + 1)).toNat

end

end A402336.P3164868907369534401

/-!
# A402337: Number of labeled loopless digraphs on n vertices having exactly one simple directed cycle.

The programs for A402337, there is no canonical definition to state claims against.
-/

/-! ## A402337.P10092675077919864823

`A051061(2^(n+1)+3)`
-/

namespace A402337.P10092675077919864823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051061 (2 ^ (n + 1) + 3)

end

end A402337.P10092675077919864823

/-!
# A402344: Numbers k such that 10*k+6 or 10*k+4 is the square of a number ending in 4 or 8, respectively.

The programs for A402344, the canonical program `A402344.P208590835977652740` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402344 has offset 1).

The definition of A402344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402344.P208590835977652740

`ogf((1+5x+11x^2+3x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402344

/-- `ogf((1+5x+11x^2+3x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P208590835977652740.Spec : Prop :=
  ∀ n, P208590835977652740.a n = A402344 (n + 1)

theorem P208590835977652740.correct : P208590835977652740.Spec := by
  intro n
  simp only [A402344, Nat.add_sub_cancel]

end A402344

/-! ## A402344.P8200076900582779225

`floor((10*(n+1)-3-(-1)^(n+1))²/40)`
-/

namespace A402344.P8200076900582779225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((10 * (n + 1) : ℤ) - 3 - (-1) ^ (n + 1)) ^ 2 : ℚ) / 40⌋

end

end A402344.P8200076900582779225

namespace A402344

/-- `floor((10*(n+1)-3-(-1)^(n+1))²/40)` -/
def P8200076900582779225.Spec : Prop :=
  ∀ n, P8200076900582779225.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P16162852380862965932

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=6, a(2)=19, a(3)=32, a(4)=57`
-/

namespace A402344.P16162852380862965932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 19, 32, 57] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A402344.P16162852380862965932

namespace A402344

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P16162852380862965932.Spec : Prop :=
  ∀ n, P16162852380862965932.a n = A402344 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16162852380862965932.correct : P16162852380862965932.Spec := by
  sequence_tactic Tactics.generating_function [A402344] [A402344.P16162852380862965932.a, A402344.P208590835977652740.a] [] {numerator := [1, 5, 11, 3], denominator := [1, -1, -2, 2, 1, -1], expansion := "canonical", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A402344

/-! ## A402344.P15122215068848959052

`A273368(n)+n+1`
-/

namespace A402344.P15122215068848959052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273368 n + (n + 1 : ℤ)

end

end A402344.P15122215068848959052

namespace A402344

/-- `A273368(n)+n+1` -/
def P15122215068848959052.Spec : Prop :=
  ∀ n, P15122215068848959052.a n = A402344 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15122215068848959052.correct : P15122215068848959052.Spec := by
  sequence_tactic Tactics.common_recurrence [A402344] [A402344.P15122215068848959052.a, A402344.P208590835977652740.a] [A273368, A273368.P9948727436950837733.a] {expansion := "canonical", numerator := [1, 5, 11, 3], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -1, -2, 2, 1, -1], [1], 0, 0, [5, 1, 2, 3, 4, 5]]]}

end A402344

/-! ## A402344.P15042943778580715066

`∑[2*n*gcd(2, n)]+(n+1)²`
-/

namespace A402344.P15042943778580715066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) ^ 2

end

end A402344.P15042943778580715066

namespace A402344

/-- `∑[2*n*gcd(2, n)]+(n+1)²` -/
def P15042943778580715066.Spec : Prop :=
  ∀ n, (P15042943778580715066.a n : ℤ) = A402344 (n + 1)

end A402344

/-! ## A402344.P13403534062852453567

`∑[2*n*gcd(n+2, ∑[2*n])+2*n+1]`
-/

namespace A402344.P13403534062852453567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.gcd (n + 2) (∑ j ∈ Finset.range (n + 1), f2 j) + (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402344.P13403534062852453567

namespace A402344

/-- `∑[2*n*gcd(n+2, ∑[2*n])+2*n+1]` -/
def P13403534062852453567.Spec : Prop :=
  ∀ n, (P13403534062852453567.a n : ℤ) = A402344 (n + 1)

end A402344

/-! ## A402344.P12286893878510351800

`A220082(n+1)+n`
-/

namespace A402344.P12286893878510351800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1) + (n : ℤ)

end

end A402344.P12286893878510351800

namespace A402344

/-- `A220082(n+1)+n` -/
def P12286893878510351800.Spec : Prop :=
  ∀ n, P12286893878510351800.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P5695346707888723640

`A375352(n+1)-n²`
-/

namespace A402344.P5695346707888723640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375352 (n + 1) - (n ^ 2 : ℤ)

end

end A402344.P5695346707888723640

namespace A402344

/-- `A375352(n+1)-n²` -/
def P5695346707888723640.Spec : Prop :=
  ∀ n, P5695346707888723640.a n = A402344 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5695346707888723640.correct : P5695346707888723640.Spec := by
  sequence_tactic Tactics.common_recurrence [A402344] [A402344.P5695346707888723640.a, A402344.P208590835977652740.a] [A375352, A375352.P7430129675206332176.a] {expansion := "canonical", numerator := [1, 5, 11, 3], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -1, -2, 2, 1, -1], [1], 1, 1, [5, 1, 2, 3, 4, 5]]]}

end A402344

/-! ## A402344.P13895800963134844483

`A299645(n+1)+∑[n+1]`
-/

namespace A402344.P13895800963134844483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299645 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A402344.P13895800963134844483

namespace A402344

/-- `A299645(n+1)+∑[n+1]` -/
def P13895800963134844483.Spec : Prop :=
  ∀ n, P13895800963134844483.a n = A402344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13895800963134844483.correct : P13895800963134844483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402344] [A402344.P13895800963134844483.f1, A402344.P13895800963134844483.a, A402344.P208590835977652740.a] [A299645, A299645.P15618354668102227947.a]

end A402344

/-! ## A402344.P360902701312894977

`A071045(n)+A005891(n)`
-/

namespace A402344.P360902701312894977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071045 n + A005891 n

end

end A402344.P360902701312894977

namespace A402344

/-- `A071045(n)+A005891(n)` -/
def P360902701312894977.Spec : Prop :=
  ∀ n, P360902701312894977.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P17486890355178242992

`A186424(n)+A005563(n)`
-/

namespace A402344.P17486890355178242992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186424 n + A005563 n

end

end A402344.P17486890355178242992

namespace A402344

/-- `A186424(n)+A005563(n)` -/
def P17486890355178242992.Spec : Prop :=
  ∀ n, P17486890355178242992.a n = A402344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17486890355178242992.correct : P17486890355178242992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402344] [A402344.P17486890355178242992.a, A402344.P208590835977652740.a] [A005563, A005563.P13300161655551567421.a, A186424, A186424.P2436616549515763155.a]

end A402344

/-! ## A402344.P3511738171573594865

`A213399(n)+A000096(n)`
-/

namespace A402344.P3511738171573594865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213399 n + A000096 n

end

end A402344.P3511738171573594865

namespace A402344

/-- `A213399(n)+A000096(n)` -/
def P3511738171573594865.Spec : Prop :=
  ∀ n, P3511738171573594865.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P6869677051712072448

`max(A273365(n), A273367(n))`
-/

namespace A402344.P6869677051712072448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A273365 n) (A273367 n)

end

end A402344.P6869677051712072448

namespace A402344

/-- `max(A273365(n), A273367(n))` -/
def P6869677051712072448.Spec : Prop :=
  ∀ n, P6869677051712072448.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P6159037400220289891

`A074377(n)+A000326(n+1)`
-/

namespace A402344.P6159037400220289891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074377 n + A000326 (n + 1)

end

end A402344.P6159037400220289891

namespace A402344

/-- `A074377(n)+A000326(n+1)` -/
def P6159037400220289891.Spec : Prop :=
  ∀ n, P6159037400220289891.a n = A402344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6159037400220289891.correct : P6159037400220289891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402344] [A402344.P6159037400220289891.a, A402344.P208590835977652740.a] [A000326, A000326.P15785277619453972366.a, A074377, A074377.P7456188805974773570.a]

end A402344

/-! ## A402344.P9391647322462225194

`A123684(n+1)+A028895(n)`
-/

namespace A402344.P9391647322462225194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123684 (n + 1) + A028895 n

end

end A402344.P9391647322462225194

namespace A402344

/-- `A123684(n+1)+A028895(n)` -/
def P9391647322462225194.Spec : Prop :=
  ∀ n, P9391647322462225194.a n = A402344 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9391647322462225194.correct : P9391647322462225194.Spec := by
  sequence_tactic Tactics.common_recurrence [A402344] [A402344.P9391647322462225194.a, A402344.P208590835977652740.a] [A028895, A028895.P13551597639118349483.a, A123684, A123684.P10917051134979273385.a] {expansion := "canonical", numerator := [1, 5, 11, 3], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0], [1, -3, 3, -1], [1, 2, 1], 0, 0, [3, 1, 2, 3]], [[0, 0, 0, 0], [1, 0, -2, 0, 1], [1, -1], 1, 1, [4, 2, 4]]]}

end A402344

/-! ## A402344.P6602081621085086042

`A245524(n+1)+A045943(n)`
-/

namespace A402344.P6602081621085086042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245524 (n + 1) + A045943 n

end

end A402344.P6602081621085086042

namespace A402344

/-- `A245524(n+1)+A045943(n)` -/
def P6602081621085086042.Spec : Prop :=
  ∀ n, P6602081621085086042.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P16646941004605042258

`A001082(n+1)+A001082(n+1)+(n+1)²`
-/

namespace A402344.P16646941004605042258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001082 (n + 1) + A001082 (n + 1) + ((n + 1) ^ 2 : ℤ)

end

end A402344.P16646941004605042258

namespace A402344

/-- `A001082(n+1)+A001082(n+1)+(n+1)²` -/
def P16646941004605042258.Spec : Prop :=
  ∀ n, P16646941004605042258.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P6440046328191569449

`A210981(n)+A085787(n)+A006578(n+1)`
-/

namespace A402344.P6440046328191569449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210981 n + A085787 n + A006578 (n + 1)

end

end A402344.P6440046328191569449

namespace A402344

/-- `A210981(n)+A085787(n)+A006578(n+1)` -/
def P6440046328191569449.Spec : Prop :=
  ∀ n, P6440046328191569449.a n = A402344 (n + 1)

end A402344

/-! ## A402344.P17803268128992801434

`A085787(n)+A000566(n+1)-A057569(n+1)`
-/

namespace A402344.P17803268128992801434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 n + A000566 (n + 1) - A057569 (n + 1)

end

end A402344.P17803268128992801434

namespace A402344

/-- `A085787(n)+A000566(n+1)-A057569(n+1)` -/
def P17803268128992801434.Spec : Prop :=
  ∀ n, P17803268128992801434.a n = A402344 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17803268128992801434.correct : P17803268128992801434.Spec := by
  sequence_tactic Tactics.window7_closers_references [A402344] [A402344.P17803268128992801434.a, A402344.P208590835977652740.a] [A000566, A000566.P16729495925051193587.a, A057569, A057569.P1025385079202376543.a, A085787, A085787.P15793213974452487297.a]

end A402344

/-! ## A402344.P3516231843578074989

`A375352(n+1)+A028872(n+2)-A056220(n+1)`
-/

namespace A402344.P3516231843578074989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375352 (n + 1) + A028872 (n + 2) - A056220 (n + 1)

end

end A402344.P3516231843578074989

namespace A402344

/-- `A375352(n+1)+A028872(n+2)-A056220(n+1)` -/
def P3516231843578074989.Spec : Prop :=
  ∀ n, P3516231843578074989.a n = A402344 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3516231843578074989.correct : P3516231843578074989.Spec := by
  sequence_tactic Tactics.common_recurrence [A402344] [A402344.P3516231843578074989.a, A402344.P208590835977652740.a] [A028872, A028872.P167608689240179094.a, A056220, A056220.P5045014962229294692.a, A375352, A375352.P7430129675206332176.a] {expansion := "canonical", numerator := [1, 5, 11, 3], denominator := [1, -1, -2, 2, 1, -1], common := [1, -1, -2, 2, 1, -1], part := [1, -1, -2, 2, 1, -1], cofactor := [1], base := 5, partial_sum := 0, terms := [[[0, 0, 0, 0, 0], [1, -1, -2, 2, 1, -1], [1], 1, 1, [5, 1, 2, 3, 4, 5]]]}

end A402344

/-!
# A402349: Numbers that are neither squarefree, prime powers, nor highly composite.

The programs for A402349, there is no canonical definition to state claims against.
-/

/-! ## A402349.P14985664077452676381

`∩[A177425(n+1), A336426(n+1)]`
-/

namespace A402349.P14985664077452676381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402349.P14985664077452676381

/-! ## A402349.P3697500770830695148

`∩[A182854(n+1), A336426(n+1)]`
-/

namespace A402349.P3697500770830695148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402349.P3697500770830695148

/-! ## A402349.P10219042759751125726

`∩[A336426(n+1), A367589(n+1)]`
-/

namespace A402349.P10219042759751125726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402349.P10219042759751125726

/-! ## A402349.P13133962080228165358

`∩[A336426(n+1), A383113(n+1)]`
-/

namespace A402349.P13133962080228165358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383113 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402349.P13133962080228165358

/-! ## A402349.P15610375613778071180

`∩[A336426(n+1), A393914(n+1)]`
-/

namespace A402349.P15610375613778071180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402349.P15610375613778071180

/-!
# A402350: The minimum number of trapezoids into which a regular n-gon can be divided.

The programs for A402350, the canonical program `A402350.P6841844373520430924` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402350 has offset 3).

The definition of A402350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402350.P6841844373520430924

`a(n-4)+2` with `a(0)=3, a(1)=2, a(2)=4, a(3)=2`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402350

/-- `a(n-4)+2` -/
def P6841844373520430924.Spec : Prop :=
  ∀ n, (P6841844373520430924.a n : ℤ) = A402350 (n + 3)

theorem P6841844373520430924.correct : P6841844373520430924.Spec := by
  intro n
  simp only [A402350, Nat.add_sub_cancel]

end A402350

/-! ## A402350.P6233053386444099687

`∑[floor(a(n-4))]` with `a(0)=3, a(1)=-1, a(2)=2, a(3)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A402350.P6233053386444099687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, -1, 2, -2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402350.P6233053386444099687

namespace A402350

/-- `∑[floor(a(n-4))]` -/
def P6233053386444099687.Spec : Prop :=
  ∀ n, P6233053386444099687.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P6233053386444099687.correct : P6233053386444099687.Spec := by
  sequence_tactic Tactics.keepers_merged [A402350] [A402350.P6233053386444099687.f1, A402350.P6233053386444099687.a, A402350.P6841844373520430924.a] []

end A402350

/-! ## A402350.P2817897715717918061

`∑[(2-a(n-2))^a(n-1)]-a(n-1)` with `a(0)=3, a(1)=2`
-/

namespace A402350.P2817897715717918061
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  (2 - f1 (n - 2)) ^ (f1 (n - 1))

def a : ℕ → ℝ := SequenceMachineLib.rec [3, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A402350.P2817897715717918061

namespace A402350

/-- `∑[(2-a(n-2))^a(n-1)]-a(n-1)` -/
def P2817897715717918061.Spec : Prop :=
  ∀ n, P2817897715717918061.a n = (A402350 (n + 3) : ℝ)

end A402350

/-! ## A402350.P8736401774901542275

`A060806(A292576(n+1))`
-/

namespace A402350.P8736401774901542275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060806 (A292576 (n + 1)).toNat

end

end A402350.P8736401774901542275

namespace A402350

/-- `A060806(A292576(n+1))` -/
def P8736401774901542275.Spec : Prop :=
  ∀ n, P8736401774901542275.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P8253099457083628416

`A176040(n)+A004525(n)`
-/

namespace A402350.P8253099457083628416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176040 n + A004525 n

end

end A402350.P8253099457083628416

namespace A402350

/-- `A176040(n)+A004525(n)` -/
def P8253099457083628416.Spec : Prop :=
  ∀ n, P8253099457083628416.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P7311990255110505687

`A138191(n+1)+A084964(n)`
-/

namespace A402350.P7311990255110505687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138191 (n + 1) + A084964 n

end

end A402350.P7311990255110505687

namespace A402350

/-- `A138191(n+1)+A084964(n)` -/
def P7311990255110505687.Spec : Prop :=
  ∀ n, P7311990255110505687.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7311990255110505687.correct : P7311990255110505687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P7311990255110505687.a, A402350.P6841844373520430924.a] [A084964, A084964.P9276515896362852554.a, A138191, A138191.P8735980800387629035.a]

end A402350

/-! ## A402350.P1905133355050914826

`A047280(n+1)-A180713(n)`
-/

namespace A402350.P1905133355050914826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047280 (n + 1) - A180713 n

end

end A402350.P1905133355050914826

namespace A402350

/-- `A047280(n+1)-A180713(n)` -/
def P1905133355050914826.Spec : Prop :=
  ∀ n, P1905133355050914826.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1905133355050914826.correct : P1905133355050914826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P1905133355050914826.a, A402350.P6841844373520430924.a] [A047280, A047280.P12146941231578351570.a, A180713, A180713.P7632895049826476937.a, A131743, A131743.P15251528054321007648.a]

end A402350

/-! ## A402350.P15280809393556380841

`A102302(n+7)-A000035(n)`
-/

namespace A402350.P15280809393556380841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102302 (n + 7) - A000035 n

end

end A402350.P15280809393556380841

namespace A402350

/-- `A102302(n+7)-A000035(n)` -/
def P15280809393556380841.Spec : Prop :=
  ∀ n, P15280809393556380841.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15280809393556380841.correct : P15280809393556380841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P15280809393556380841.a, A402350.P6841844373520430924.a] [A000035, A000035.P2023072528413494694.a, A102302, A102302.P8735497514283435530.a]

end A402350

/-! ## A402350.P7647461144238115045

`A230074(n+1)+A060806(n+1)`
-/

namespace A402350.P7647461144238115045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230074 (n + 1) + A060806 (n + 1)

end

end A402350.P7647461144238115045

namespace A402350

/-- `A230074(n+1)+A060806(n+1)` -/
def P7647461144238115045.Spec : Prop :=
  ∀ n, P7647461144238115045.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P3395044556674941077

`A047204(n+1)-A047540(n+1)`
-/

namespace A402350.P3395044556674941077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047204 (n + 1) - A047540 (n + 1)

end

end A402350.P3395044556674941077

namespace A402350

/-- `A047204(n+1)-A047540(n+1)` -/
def P3395044556674941077.Spec : Prop :=
  ∀ n, P3395044556674941077.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3395044556674941077.correct : P3395044556674941077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P3395044556674941077.a, A402350.P6841844373520430924.a] [A047204, A047204.P10850442423767892952.a, A047540, A047540.P9861750736372216938.a]

end A402350

/-! ## A402350.P11613574017848460959

`A168269(n+1)-A047273(n+1)`
-/

namespace A402350.P11613574017848460959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168269 (n + 1) - A047273 (n + 1)

end

end A402350.P11613574017848460959

namespace A402350

/-- `A168269(n+1)-A047273(n+1)` -/
def P11613574017848460959.Spec : Prop :=
  ∀ n, P11613574017848460959.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11613574017848460959.correct : P11613574017848460959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P11613574017848460959.a, A402350.P6841844373520430924.a] [A047273, A047273.P5050912492785340480.a, A168269, A168269.P17258309218056554498.a]

end A402350

/-! ## A402350.P15935594416210191833

`A168283(n+1)-A047409(n+1)`
-/

namespace A402350.P15935594416210191833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168283 (n + 1) - A047409 (n + 1)

end

end A402350.P15935594416210191833

namespace A402350

/-- `A168283(n+1)-A047409(n+1)` -/
def P15935594416210191833.Spec : Prop :=
  ∀ n, P15935594416210191833.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P13838733056210794490

`A168280(n+1)-A047482(n+1)`
-/

namespace A402350.P13838733056210794490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168280 (n + 1) - A047482 (n + 1)

end

end A402350.P13838733056210794490

namespace A402350

/-- `A168280(n+1)-A047482(n+1)` -/
def P13838733056210794490.Spec : Prop :=
  ∀ n, P13838733056210794490.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13838733056210794490.correct : P13838733056210794490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P13838733056210794490.a, A402350.P6841844373520430924.a] [A047482, A047482.P6832726429430952481.a, A168280, A168280.P16599915534966423728.a]

end A402350

/-! ## A402350.P12797977271834721470

`A047389(n+1)-A319452(n+1)`
-/

namespace A402350.P12797977271834721470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047389 (n + 1) - A319452 (n + 1)

end

end A402350.P12797977271834721470

namespace A402350

/-- `A047389(n+1)-A319452(n+1)` -/
def P12797977271834721470.Spec : Prop :=
  ∀ n, P12797977271834721470.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12797977271834721470.correct : P12797977271834721470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P12797977271834721470.a, A402350.P6841844373520430924.a] [A047389, A047389.P16483093251833599779.a, A319452, A319452.P8370900397958976137.a]

end A402350

/-! ## A402350.P11217439735436623857

`A168200(n+1)-A392590(n+1)`
-/

namespace A402350.P11217439735436623857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168200 (n + 1) - A392590 (n + 1)

end

end A402350.P11217439735436623857

namespace A402350

/-- `A168200(n+1)-A392590(n+1)` -/
def P11217439735436623857.Spec : Prop :=
  ∀ n, P11217439735436623857.a n = A402350 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11217439735436623857.correct : P11217439735436623857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A402350] [A402350.P11217439735436623857.a, A402350.P6841844373520430924.a] [A168200, A168200.P11422653226212586757.a, A392590, A392590.P11969927368070026159.a]

end A402350

/-! ## A402350.P4402810790391456951

`A092038(A090964(n+1))`
-/

namespace A402350.P4402810790391456951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092038 (A090964 (n + 1)).toNat

end

end A402350.P4402810790391456951

namespace A402350

/-- `A092038(A090964(n+1))` -/
def P4402810790391456951.Spec : Prop :=
  ∀ n, P4402810790391456951.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P17416348817947792471

`A008619(A126091(n+2))`
-/

namespace A402350.P17416348817947792471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A126091 (n + 2)).toNat

end

end A402350.P17416348817947792471

namespace A402350

/-- `A008619(A126091(n+2))` -/
def P17416348817947792471.Spec : Prop :=
  ∀ n, P17416348817947792471.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P7424359267039654453

`A004524(A124356(n+2)-(n+1))`
-/

namespace A402350.P7424359267039654453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A124356 (n + 2) - (n + 1 : ℤ)).toNat

end

end A402350.P7424359267039654453

namespace A402350

/-- `A004524(A124356(n+2)-(n+1))` -/
def P7424359267039654453.Spec : Prop :=
  ∀ n, P7424359267039654453.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P9094174822689129088

`A123920(A147677(n+1))`
-/

namespace A402350.P9094174822689129088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123920 (A147677 (n + 1)).toNat

end

end A402350.P9094174822689129088

namespace A402350

/-- `A123920(A147677(n+1))` -/
def P9094174822689129088.Spec : Prop :=
  ∀ n, P9094174822689129088.a n = A402350 (n + 3)

end A402350

/-! ## A402350.P14324647800312785544

`A262672(A047538(n+1))`
-/

namespace A402350.P14324647800312785544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262672 (A047538 (n + 1)).toNat

end

end A402350.P14324647800312785544

namespace A402350

/-- `A262672(A047538(n+1))` -/
def P14324647800312785544.Spec : Prop :=
  ∀ n, P14324647800312785544.a n = A402350 (n + 3)

end A402350

/-!
# A402352: Numbers that are neither squarefree, powerful, nor highly composite.

The programs for A402352, there is no canonical definition to state claims against.
-/

/-! ## A402352.P612260870110523680

`filter[A402349(n+1), A389905(#)]`
-/

namespace A402352.P612260870110523680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A402352.P612260870110523680

/-! ## A402352.P1362915921196570804

`∩[A332785(n+1), A402349(n+1)]`
-/

namespace A402352.P1362915921196570804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402352.P1362915921196570804

/-! ## A402352.P14973872216142288162

`∩[A389065(n+1), A402349(n+1)]`
-/

namespace A402352.P14973872216142288162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402352.P14973872216142288162

/-! ## A402352.P17629872681078494635

`∩[A052485(n+1), A402349(n+1)]`
-/

namespace A402352.P17629872681078494635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402352.P17629872681078494635

/-!
# A402356: a(n) = Index of A077569(n) in A025487.

The programs for A402356, there is no canonical definition to state claims against.
-/

/-! ## A402356.P2540609995668040951

`A085089(A077569(n+1))`
-/

namespace A402356.P2540609995668040951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085089 (A077569 (n + 1)).toNat

end

end A402356.P2540609995668040951

/-!
# A402357: Number of strongly connected digraphs on n unlabeled nodes such that for every node h, every strongly connected component of D - h receives exactly one edge from outside.

The programs for A402357, there is no canonical definition to state claims against.
-/

/-! ## A402357.P15370408298327366003

`A194417(A249563(n))`
-/

namespace A402357.P15370408298327366003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194417 (A249563 n).toNat

end

end A402357.P15370408298327366003

/-!
# A402358: Irregular triangle read by rows: T(n, k) is the number of k-element subsets of the proper divisors of m(n) whose sum is divisible by m(n), for 0 <= k < tau(m(n)), where m = A005101 and tau = A000005.

The programs for A402358, there is no canonical definition to state claims against.
-/

/-! ## A402358.P9692330372574146590

`A008966(A027961(n+1))`
-/

namespace A402358.P9692330372574146590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A027961 (n + 1)).toNat

end

end A402358.P9692330372574146590

/-! ## A402358.P7365724954209962059

`A359550(A022312(n+1))`
-/

namespace A402358.P7365724954209962059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (A022312 (n + 1)).toNat

end

end A402358.P7365724954209962059

/-! ## A402358.P17189141490846587822

`A354868(A030439(n+1))`
-/

namespace A402358.P17189141490846587822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354868 (A030439 (n + 1)).toNat

end

end A402358.P17189141490846587822

/-! ## A402358.P4570956784260133666

`A267053(A189731(n))`
-/

namespace A402358.P4570956784260133666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267053 (A189731 n).toNat

end

end A402358.P4570956784260133666

/-! ## A402358.P1235856473199585052

`A341625(A022312(n+1))`
-/

namespace A402358.P1235856473199585052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341625 (A022312 (n + 1)).toNat

end

end A402358.P1235856473199585052

/-!
# A402359: a(n) is the number of subsets of the proper divisors of m(n) whose sum is divisible by m(n), where m = A005101.

The programs for A402359, there is no canonical definition to state claims against.
-/

/-! ## A402359.P1433500697550682425

`A359196(A359197(A033630(A005101(n+1))))`
-/

namespace A402359.P1433500697550682425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359196 (A359197 (A033630 (A005101 (n + 1)).toNat).toNat).toNat

end

end A402359.P1433500697550682425

/-!
# A402365: Numbers that are the sum of five distinct positive 5th powers.

The programs for A402365, there is no canonical definition to state claims against.
-/

/-! ## A402365.P12069837742114842918

`A194768(A014313(n+1))`
-/

namespace A402365.P12069837742114842918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194768 (A014313 (n + 1)).toNat

end

end A402365.P12069837742114842918

/-! ## A402365.P6861672952326818453

`∩[A003350(n+1), A194768(n+1)]`
-/

namespace A402365.P6861672952326818453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402365.P6861672952326818453

/-! ## A402365.P13393074798418152877

`∩[A194768(n+1), A344643(n+1)]`
-/

namespace A402365.P13393074798418152877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344643 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402365.P13393074798418152877

/-!
# A402374: Number of Frobenius pseudoprimes with respect to the Fibonacci polynomial x^2 - x - 1 (A212424) less than 10^n.

The programs for A402374, there is no canonical definition to state claims against.
-/

/-! ## A402374.P2115091663473231705

`A081399(A128726(n+1))`
-/

namespace A402374.P2115091663473231705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (A128726 (n + 1)).toNat

end

end A402374.P2115091663473231705

/-!
# A402375: Zeckendorf emirps: primes p such that the reversal of the Zeckendorf representation of p, A349238(p), is a prime different from p.

The programs for A402375, there is no canonical definition to state claims against.
-/

/-! ## A402375.P7380127101405934521

`A092792(A194593(n+1))`
-/

namespace A402375.P7380127101405934521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092792 (A194593 (n + 1)).toNat

end

end A402375.P7380127101405934521

/-!
# A402376: Least number k such that the first n primes have Kronecker symbol (p|k) = 1.

The programs for A402376, there is no canonical definition to state claims against.
-/

/-! ## A402376.P13838408247489027313

`min(A002189(n), A045535(n))`
-/

namespace A402376.P13838408247489027313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A002189 n) (A045535 n)

end

end A402376.P13838408247489027313

/-!
# A402378: Number of permutations of {1..n} such that all primes are in nonprime positions.

The programs for A402378, there is no canonical definition to state claims against.
-/

/-! ## A402378.P10856555495429600231

`A178116(A242342(n+1))`
-/

namespace A402378.P10856555495429600231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178116 (A242342 (n + 1)).toNat

end

end A402378.P10856555495429600231

/-!
# A402379: a(n) = Sum_{d|n} d^(1 - mu(n/d)^2).

The programs for A402379, the canonical program `A402379.P8254713151259973140` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402379 has offset 1).

The definition of A402379 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402379.P3024630422826499421

`∑{d}[n+1, #^(1-A008683((n+1)/#)²)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402379.P3024630422826499421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) ^ (1 - A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat ^ 2 : ℤ)

end

end A402379.P3024630422826499421

namespace A402379

/-- `∑{d}[n+1, #^(1-A008683((n+1)/#)²)]` -/
def P3024630422826499421.Spec : Prop :=
  ∀ n, P3024630422826499421.a n = (A402379 (n + 1) : ℚ)

end A402379

/-! ## A402379.P8254713151259973140

`A244963(n+1)+A034444(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402379

/-- `A244963(n+1)+A034444(n+1)` -/
def P8254713151259973140.Spec : Prop :=
  ∀ n, P8254713151259973140.a n = A402379 (n + 1)

theorem P8254713151259973140.correct : P8254713151259973140.Spec := by
  intro n
  simp only [A402379, Nat.add_sub_cancel]

end A402379

/-! ## A402379.P13744170706837685012

`A000203(n+1)-A001615(n+1)+2^A001221(n+1)`
-/

namespace A402379.P13744170706837685012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - A001615 (n + 1) : ℚ) + (2 : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A402379.P13744170706837685012

namespace A402379

/-- `A000203(n+1)-A001615(n+1)+2^A001221(n+1)` -/
def P13744170706837685012.Spec : Prop :=
  ∀ n, P13744170706837685012.a n = (A402379 (n + 1) : ℚ)

end A402379

/-! ## A402379.P3839157563657478830

`A007503(n+1)-A344575(n+1)`
-/

namespace A402379.P3839157563657478830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) - A344575 (n + 1)

end

end A402379.P3839157563657478830

namespace A402379

/-- `A007503(n+1)-A344575(n+1)` -/
def P3839157563657478830.Spec : Prop :=
  ∀ n, P3839157563657478830.a n = A402379 (n + 1)

end A402379

/-! ## A402379.P6679662805641265929

`A072644(A343511(n+1))`
-/

namespace A402379.P6679662805641265929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072644 (A343511 (n + 1)).toNat

end

end A402379.P6679662805641265929

namespace A402379

/-- `A072644(A343511(n+1))` -/
def P6679662805641265929.Spec : Prop :=
  ∀ n, P6679662805641265929.a n = A402379 (n + 1)

end A402379

/-!
# A402380: a(n) = 1 + Sum_{k=1..n} binomial(k+2,k) * a(n-k).

The programs for A402380, the canonical program `A402380.P10968575607552383000` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402380 has offset 0).

The definition of A402380 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402380.P10968575607552383000

`ogf((1-2x+x^2)/(1-6x+6x^2-2x^3))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402380

/-- `ogf((1-2x+x^2)/(1-6x+6x^2-2x^3))` -/
def P10968575607552383000.Spec : Prop :=
  ∀ n, P10968575607552383000.a n = A402380 n

theorem P10968575607552383000.correct : P10968575607552383000.Spec := by
  intro n
  simp only [A402380]

end A402380

/-! ## A402380.P6181136430648798397

`2*(3*a(n-1)-3*a(n-2)+a(n-3))` with `a(0)=1, a(1)=4, a(2)=19`
-/

namespace A402380.P6181136430648798397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 19] fun n a =>
  2 * (3 * a (n - 1) - 3 * a (n - 2) + a (n - 3))

end

end A402380.P6181136430648798397

namespace A402380

/-- `2*(3*a(n-1)-3*a(n-2)+a(n-3))` -/
def P6181136430648798397.Spec : Prop :=
  ∀ n, P6181136430648798397.a n = A402380 n

/-- Found by the tactic `generating_function`. -/
theorem P6181136430648798397.correct : P6181136430648798397.Spec := by
  sequence_tactic Tactics.generating_function [A402380] [A402380.P6181136430648798397.a, A402380.P10968575607552383000.a] [] {numerator := [1, -2, 1], denominator := [1, -6, 6, -2], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A402380

/-! ## A402380.P10160235812889063064

`∑[A145839(n)]`
-/

namespace A402380.P10160235812889063064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145839 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402380.P10160235812889063064

namespace A402380

/-- `∑[A145839(n)]` -/
def P10160235812889063064.Spec : Prop :=
  ∀ n, P10160235812889063064.a n = A402380 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10160235812889063064.correct : P10160235812889063064.Spec := by
  sequence_tactic Tactics.common_recurrence [A402380] [A402380.P10160235812889063064.f1, A402380.P10160235812889063064.a, A402380.P10968575607552383000.a] [A145839, A145839.P9486898592263434854.a] {expansion := "canonical", numerator := [1, -2, 1], denominator := [1, -6, 6, -2], common := [1, -7, 12, -8, 2], part := [1, -6, 6, -2], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1, -3, 3, -1], [1, -6, 6, -2], [1], 0, 0, []]]}

end A402380

/-!
# A402381: a(n) = 1 + Sum_{k=1..n} binomial(k+3,k) * a(n-k).

The programs for A402381, the canonical program `A402381.P17987411779444983411` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402381 has offset 0).

The definition of A402381 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402381.P17987411779444983411

`ogf((1-3x+3x^2-x^3)/(1-8x+12x^2-8x^3+2x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402381

/-- `ogf((1-3x+3x^2-x^3)/(1-8x+12x^2-8x^3+2x^4))` -/
def P17987411779444983411.Spec : Prop :=
  ∀ n, P17987411779444983411.a n = A402381 n

theorem P17987411779444983411.correct : P17987411779444983411.Spec := by
  intro n
  simp only [A402381]

end A402381

/-! ## A402381.P17015440554800748394

`2*(4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4))` with `a(0)=1, a(1)=5, a(2)=31, a(3)=195`
-/

namespace A402381.P17015440554800748394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 31, 195] fun n a =>
  2 * (4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4))

end

end A402381.P17015440554800748394

namespace A402381

/-- `2*(4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4))` -/
def P17015440554800748394.Spec : Prop :=
  ∀ n, P17015440554800748394.a n = A402381 n

/-- Found by the tactic `generating_function`. -/
theorem P17015440554800748394.correct : P17015440554800748394.Spec := by
  sequence_tactic Tactics.generating_function [A402381] [A402381.P17015440554800748394.a, A402381.P17987411779444983411.a] [] {numerator := [1, -3, 3, -1], denominator := [1, -8, 12, -8, 2], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A402381

/-! ## A402381.P4881451796937242722

`∑[A145840(n)]`
-/

namespace A402381.P4881451796937242722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402381.P4881451796937242722

namespace A402381

/-- `∑[A145840(n)]` -/
def P4881451796937242722.Spec : Prop :=
  ∀ n, P4881451796937242722.a n = A402381 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4881451796937242722.correct : P4881451796937242722.Spec := by
  sequence_tactic Tactics.common_recurrence [A402381] [A402381.P4881451796937242722.f1, A402381.P4881451796937242722.a, A402381.P17987411779444983411.a] [A145840, A145840.P14780598692542130616.a] {expansion := "canonical", numerator := [1, -3, 3, -1], denominator := [1, -8, 12, -8, 2], common := [1, -9, 20, -20, 10, -2], part := [1, -8, 12, -8, 2], cofactor := [1, -1], base := 5, partial_sum := 1, terms := [[[1, -4, 6, -4, 1], [1, -8, 12, -8, 2], [1], 0, 0, []]]}

end A402381

/-! ## A402381.P5430145529985031206

`∑{#}[n, C(n, #)*A374454(#)]`
-/

namespace A402381.P5430145529985031206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A374454 k

end

end A402381.P5430145529985031206

namespace A402381

/-- `∑{#}[n, C(n, #)*A374454(#)]` -/
def P5430145529985031206.Spec : Prop :=
  ∀ n, P5430145529985031206.a n = A402381 n

end A402381

/-!
# A402382: a(n) = 1 + Sum_{k=1..n} binomial(k+4,k) * a(n-k).

The programs for A402382, the canonical program `A402382.P14542025862079204209` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402382 has offset 0).

The definition of A402382 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402382.P14542025862079204209

`ogf((1-4x+6x^2-4x^3+x^4)/(1-10x+20x^2-20x^3+10x^4-2x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402382

/-- `ogf((1-4x+6x^2-4x^3+x^4)/(1-10x+20x^2-20x^3+10x^4-2x^5))` -/
def P14542025862079204209.Spec : Prop :=
  ∀ n, P14542025862079204209.a n = A402382 n

theorem P14542025862079204209.correct : P14542025862079204209.Spec := by
  intro n
  simp only [A402382]

end A402382

/-! ## A402382.P12041548670086592333

`∑[A145841(n)]`
-/

namespace A402382.P12041548670086592333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402382.P12041548670086592333

namespace A402382

/-- `∑[A145841(n)]` -/
def P12041548670086592333.Spec : Prop :=
  ∀ n, P12041548670086592333.a n = A402382 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12041548670086592333.correct : P12041548670086592333.Spec := by
  sequence_tactic Tactics.common_recurrence [A402382] [A402382.P12041548670086592333.f1, A402382.P12041548670086592333.a, A402382.P14542025862079204209.a] [A145841, A145841.P15776418691273214295.a] {expansion := "canonical", numerator := [1, -4, 6, -4, 1], denominator := [1, -10, 20, -20, 10, -2], common := [1, -11, 30, -40, 30, -12, 2], part := [1, -10, 20, -20, 10, -2], cofactor := [1, -1], base := 6, partial_sum := 1, terms := [[[1, -5, 10, -10, 5, -1], [1, -10, 20, -20, 10, -2], [1], 0, 0, []]]}

end A402382

/-! ## A402382.P4475317251774725700

`∑{#}[n, C(n, #)*A374455(#)]`
-/

namespace A402382.P4475317251774725700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A374455 k

end

end A402382.P4475317251774725700

namespace A402382

/-- `∑{#}[n, C(n, #)*A374455(#)]` -/
def P4475317251774725700.Spec : Prop :=
  ∀ n, P4475317251774725700.a n = A402382 n

end A402382

/-!
# A402388: Number of distinct values of x AND y AND z over all nonnegative integers x, y, z with x + y + z = n, where AND is the bitwise AND operator.

The programs for A402388, there is no canonical definition to state claims against.
-/

/-! ## A402388.P15368334608328145010

`A154402(A284434(n+1))`
-/

namespace A402388.P15368334608328145010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154402 (A284434 (n + 1)).toNat

end

end A402388.P15368334608328145010

/-! ## A402388.P9808126733489985316

`A126305(A114312(n))`
-/

namespace A402388.P9808126733489985316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126305 (A114312 n).toNat

end

end A402388.P9808126733489985316

/-! ## A402388.P6959833528248153732

`A043540(A296555(n))`
-/

namespace A402388.P6959833528248153732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043540 (A296555 n).toNat

end

end A402388.P6959833528248153732

/-! ## A402388.P13273882394071856900

`A399607(A119336(n))`
-/

namespace A402388.P13273882394071856900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399607 (A119336 n).toNat

end

end A402388.P13273882394071856900

/-! ## A402388.P12499955314827227982

`A023575(A143926(n+1))`
-/

namespace A402388.P12499955314827227982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023575 (A143926 (n + 1)).toNat

end

end A402388.P12499955314827227982

/-!
# A402389: a(n) = 1 + Sum_{k=1..n} k^k * a(n-k).

The programs for A402389, there is no canonical definition to state claims against.
-/

/-! ## A402389.P4731051105423681261

`∑[A277610(n)]`
-/

namespace A402389.P4731051105423681261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402389.P4731051105423681261

/-!
# A402391: Odd numbers k such that the first even number reached by iterating x -> (3*x+1)/2 from k is a power of 2.

The programs for A402391, there is no canonical definition to state claims against.
-/

/-! ## A402391.P10221585222357750655

`∩[2*n+1, A320020(n+1)]`
-/

namespace A402391.P10221585222357750655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402391.P10221585222357750655

/-! ## A402391.P18085678845436039002

`filter[A320020(n+1), A323239(#)]`
-/

namespace A402391.P18085678845436039002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A402391.P18085678845436039002

/-! ## A402391.P10199371810519186750

`∩[A095381(n+1), A214214(n)]`
-/

namespace A402391.P10199371810519186750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214214 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402391.P10199371810519186750

/-! ## A402391.P8620232769708797407

`filter[2*n+1, A363270(#)]`
-/

namespace A402391.P8620232769708797407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A363270 (f1 j) = 1) n)

end

end A402391.P8620232769708797407

/-! ## A402391.P18227612680348289202

`filter[A320020(n+1), A000035(#)]`
-/

namespace A402391.P18227612680348289202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A402391.P18227612680348289202

/-!
# A402392: Triangle read by rows: T(n,k) is the number of positive integers that reach 1 in exactly n steps of the '3x+1' problem, k of them being tripling steps.

The programs for A402392, there is no canonical definition to state claims against.
-/

/-! ## A402392.P12523166114993173081

`A147954(A147665(A147880(A000009(A147665(n+1)))))`
-/

namespace A402392.P12523166114993173081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147954 (A147665 (A147880 (A000009 (A147665 (n + 1)).toNat).toNat).toNat).toNat

end

end A402392.P12523166114993173081

/-!
# A402394: a(n) = minimum exponent in the prime factorization of A025487(n).

The programs for A402394, there is no canonical definition to state claims against.
-/

/-! ## A402394.P472039576629608398

`A051904(A025487(n+1))`
-/

namespace A402394.P472039576629608398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (A025487 (n + 1)).toNat

end

end A402394.P472039576629608398

/-! ## A402394.P10563506616984955642

`A055396(A181820(n+1))`
-/

namespace A402394.P10563506616984955642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A181820 (n + 1)).toNat

end

end A402394.P10563506616984955642

/-! ## A402394.P11592417550963889080

`A065120(A329905(n+1))`
-/

namespace A402394.P11592417550963889080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065120 (A329905 (n + 1)).toNat

end

end A402394.P11592417550963889080

/-! ## A402394.P17126736753778769490

`A071178(A181815(n+1))`
-/

namespace A402394.P17126736753778769490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071178 (A181815 (n + 1)).toNat

end

end A402394.P17126736753778769490

/-! ## A402394.P12708068281989669108

`A329313(A037015(n+1))`
-/

namespace A402394.P12708068281989669108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329313 (A037015 (n + 1)).toNat

end

end A402394.P12708068281989669108

/-!
# A402397: a(n) = 1 + Sum_{k=1..n} k^2 * a(n-k).

The programs for A402397, the canonical program `A402397.P1678479917354929505` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402397 has offset 0).

The definition of A402397 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402397.P1678479917354929505

`ogf((1-2x+x^2)/(1-4x+2x^2-x^3))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402397

/-- `ogf((1-2x+x^2)/(1-4x+2x^2-x^3))` -/
def P1678479917354929505.Spec : Prop :=
  ∀ n, P1678479917354929505.a n = A402397 n

theorem P1678479917354929505.correct : P1678479917354929505.Spec := by
  intro n
  simp only [A402397]

end A402397

/-! ## A402397.P10222361725415542352

`4*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A402397.P10222361725415542352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  4 * a (n - 1) - 2 * a (n - 2) + a (n - 3)

end

end A402397.P10222361725415542352

namespace A402397

/-- `4*a(n-1)-2*a(n-2)+a(n-3)` -/
def P10222361725415542352.Spec : Prop :=
  ∀ n, P10222361725415542352.a n = A402397 n

/-- Found by the tactic `generating_function`. -/
theorem P10222361725415542352.correct : P10222361725415542352.Spec := by
  sequence_tactic Tactics.generating_function [A402397] [A402397.P10222361725415542352.a, A402397.P1678479917354929505.a] [] {numerator := [1, -2, 1], denominator := [1, -4, 2, -1], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A402397

/-! ## A402397.P1384110107148631230

`∑[A143864(∑[n+1])]`
-/

namespace A402397.P1384110107148631230
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143864 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402397.P1384110107148631230

namespace A402397

/-- `∑[A143864(∑[n+1])]` -/
def P1384110107148631230.Spec : Prop :=
  ∀ n, P1384110107148631230.a n = A402397 n

end A402397

/-! ## A402397.P15854303296128813759

`∑[A320251(∑[n+3])]`
-/

namespace A402397.P15854303296128813759
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320251 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402397.P15854303296128813759

namespace A402397

/-- `∑[A320251(∑[n+3])]` -/
def P15854303296128813759.Spec : Prop :=
  ∀ n, P15854303296128813759.a n = A402397 n

end A402397

/-!
# A402398: a(n) = 1 + Sum_{k=1..n} k^3 * a(n-k).

The programs for A402398, the canonical program `A402398.P1342544052929108606` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402398 has offset 0).

The definition of A402398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402398.P1342544052929108606

`ogf((1-3x+3x^2-x^3)/(1-5x+2x^2-5x^3+x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402398

/-- `ogf((1-3x+3x^2-x^3)/(1-5x+2x^2-5x^3+x^4))` -/
def P1342544052929108606.Spec : Prop :=
  ∀ n, P1342544052929108606.a n = A402398 n

theorem P1342544052929108606.correct : P1342544052929108606.Spec := by
  intro n
  simp only [A402398]

end A402398

/-! ## A402398.P2986681437493692083

`5*a(n-1)-2*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=11, a(3)=55`
-/

namespace A402398.P2986681437493692083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 11, 55] fun n a =>
  5 * a (n - 1) - 2 * a (n - 2) + 5 * a (n - 3) - a (n - 4)

end

end A402398.P2986681437493692083

namespace A402398

/-- `5*a(n-1)-2*a(n-2)+5*a(n-3)-a(n-4)` -/
def P2986681437493692083.Spec : Prop :=
  ∀ n, P2986681437493692083.a n = A402398 n

/-- Found by the tactic `generating_function`. -/
theorem P2986681437493692083.correct : P2986681437493692083.Spec := by
  sequence_tactic Tactics.generating_function [A402398] [A402398.P2986681437493692083.a, A402398.P1342544052929108606.a] [] {numerator := [1, -3, 3, -1], denominator := [1, -5, 2, -5, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A402398

/-!
# A402399: a(n) = 1 + Sum_{k=1..n} k^4 * a(n-k).

The programs for A402399, the canonical program `A402399.P879438839120521346` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402399 has offset 0).

The definition of A402399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402399.P879438839120521346

`ogf((1-4x+6x^2-4x^3+x^4)/(1-6x-x^2-21x^3+4x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402399

/-- `ogf((1-4x+6x^2-4x^3+x^4)/(1-6x-x^2-21x^3+4x^4-x^5))` -/
def P879438839120521346.Spec : Prop :=
  ∀ n, P879438839120521346.a n = A402399 n

theorem P879438839120521346.correct : P879438839120521346.Spec := by
  intro n
  simp only [A402399]

end A402399

/-! ## A402399.P3327062641550318726

`6*a(n-1)+a(n-2)+21*a(n-3)-4*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=19, a(3)=133, a(4)=856`
-/

namespace A402399.P3327062641550318726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 19, 133, 856] fun n a =>
  6 * a (n - 1) + a (n - 2) + 21 * a (n - 3) - 4 * a (n - 4) + a (n - 5)

end

end A402399.P3327062641550318726

namespace A402399

/-- `6*a(n-1)+a(n-2)+21*a(n-3)-4*a(n-4)+a(n-5)` -/
def P3327062641550318726.Spec : Prop :=
  ∀ n, P3327062641550318726.a n = A402399 n

/-- Found by the tactic `generating_function`. -/
theorem P3327062641550318726.correct : P3327062641550318726.Spec := by
  sequence_tactic Tactics.generating_function [A402399] [A402399.P3327062641550318726.a, A402399.P879438839120521346.a] [] {numerator := [1, -4, 6, -4, 1], denominator := [1, -6, -1, -21, 4, -1], expansion := "canonical", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A402399

/-! ## A402399.P16047837830152773975

`∑[A401322(n)]`
-/

namespace A402399.P16047837830152773975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401322 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A402399.P16047837830152773975

namespace A402399

/-- `∑[A401322(n)]` -/
def P16047837830152773975.Spec : Prop :=
  ∀ n, P16047837830152773975.a n = A402399 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16047837830152773975.correct : P16047837830152773975.Spec := by
  sequence_tactic Tactics.common_recurrence [A402399] [A402399.P16047837830152773975.f1, A402399.P16047837830152773975.a, A402399.P879438839120521346.a] [A401322, A401322.P4604723258233653957.a] {expansion := "canonical", numerator := [1, -4, 6, -4, 1], denominator := [1, -6, -1, -21, 4, -1], common := [1, -7, 5, -20, 25, -5, 1], part := [1, -6, -1, -21, 4, -1], cofactor := [1, -1], base := 6, partial_sum := 1, terms := [[[1, -5, 10, -10, 5, -1], [1, -6, -1, -21, 4, -1], [1], 0, 0, []]]}

end A402399

